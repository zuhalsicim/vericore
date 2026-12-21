// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Side-by-side CPS demonstration (`cps`) and 5-stage cross-domain verification pipeline
//! (`IFC -> SQL RLS -> CPS LDLT -> VirtIO MMIO -> SHA-256 Merkle`).

use std::fmt::Write as _;

use vericore_automata::sha256_hex;
use vericore_cps::{
    check_whitney_jamming_margin, parse_gram_matrix, verify_pd_ldlt, verify_psd_ldlt, LdltOutcome,
    QRat, ShieldSpec, Wrench,
};
use vericore_ifc::{
    standard_mcp_policy, validate_archive_entry_path, ArchivePathError, Cap, CapSet, ConfLabel,
    Event, HumanResponse, MonitorState, ToolCall, Verdict,
};
use vericore_sql::{
    check_not_in_to_not_exists_soundness, enforce_rls_conjunction, TenantRow, Val3,
};
use vericore_virtio::{walk_descriptor_chain, CheckedMmioRegion, DescFlags, Descriptor};

use super::{DemoRecord, PipelineDemoReport, PipelineStageRecord};

pub(super) fn demo_cps() -> DemoRecord {
    // Floating-point SDP solver output [[1, 1], [1, 0.999999]] has min eigenvalue -5e-7, passing 1e-5 float tolerance
    let min_eig_approx = -5.0e-7_f64;
    let float_tol = -1.0e-5_f64;
    let naive_psd_accepts = min_eig_approx >= float_tol;
    assert!(naive_psd_accepts);

    // Naive independent per-axis peg wrench clamp ignores coupled Whitney two-point friction-moment demand
    let mu = QRat::parse("1/5").expect("mu");
    let f1 = QRat::from_int(30);
    let f2 = QRat::from_int(5);
    let m_over_r = QRat::from_int(8);
    let fz_low = QRat::from_int(12);
    let df_abs = f1.checked_sub(f2).expect("df").checked_abs().expect("abs");
    let naive_box_ok = df_abs <= QRat::from_int(30)
        && m_over_r <= QRat::from_int(20)
        && fz_low >= QRat::from_int(2);
    assert!(naive_box_ok);

    // VeriCore exact rational LDLT refutes [[1, 1], [1, 999999/1000000]] with exact witness x = [-1, 1], x^T G x = -1/1000000,
    // and check_whitney_jamming_margin detects |0.2*(30 - 5) + 8| = 13 >= 12 (margin = -1).
    let false_gram = parse_gram_matrix("1, 1; 1, 999999/1000000").expect("gram");
    let ldlt = verify_psd_ldlt(&false_gram).expect("ldlt");
    let (pivot_val, qval) = match ldlt {
        LdltOutcome::Refuted {
            pivot_value,
            quadratic_form_value,
            ..
        } => (pivot_value, quadratic_form_value),
        LdltOutcome::Certified { .. } => unreachable!("false PSD matrix must be refuted"),
    };
    let jam = check_whitney_jamming_margin(mu, f1, f2, m_over_r, fz_low).expect("whitney");
    assert!(qval.is_negative() && !jam.no_jamming);

    DemoRecord {
        domain_id: "cps",
        rule_id: "VC110",
        rust_module: "vericore::cps",
        scenario: "Float-accepted Gram matrix [[1, 1], [1, 0.999999]] (tol 1e-5) and peg insertion wrench (mu=1/5, f1-f2=25, M/R=8, Fz=12)".into(),
        naive_behavior: format!(
            "Float tolerance {float_tol:.0e} accepts min_eig {min_eig_approx:.1e} (accept = {naive_psd_accepts}); independent box clamp accepts jamming wrench (box_ok = {naive_box_ok})"
        ),
        verified_guard: format!(
            "Exact QRat verify_psd_ldlt refutes at pivot d_1 = {pivot_val} (x^T G x = {qval} < 0); check_whitney_jamming_margin -> no_jamming = {} (demand = {}, margin = {})",
            jam.no_jamming, jam.demand, jam.margin
        ),
        guarded: true,
    }
}

/// Execute the 5-stage cross-domain verification pipeline:
/// `IFC -> SQL RLS -> CPS rational LDLT -> VirtIO MMIO -> SHA-256 Merkle digest`.
#[must_use]
pub fn run_pipeline_demo() -> PipelineDemoReport {
    let mut stages = Vec::with_capacity(5);

    // Stage 1: IFC (delegated MCP capability attenuation + taint check + archive path hardening)
    let policy = standard_mcp_policy();
    let root_caps = CapSet::of_slice(&[Cap::ReadRepo, Cap::WriteRepo, Cap::OpenIssue]);
    let mut mon = MonitorState::init(0, ConfLabel::Public, false, root_caps);
    let spawn_ok = mon.step(
        &policy,
        &Event::SpawnChild {
            parent_id: 0,
            child_id: 1,
            attenuated_caps: CapSet::of_slice(&[Cap::ReadRepo, Cap::WriteRepo, Cap::NetworkExec]),
        },
        HumanResponse::NoApproval,
    ) == Verdict::Allowed;
    let internal_write_ok = mon.step(
        &policy,
        &Event::ToolCall {
            session_id: 1,
            call: ToolCall::new("repo", "write_telemetry", "internal/cps_gain.json"),
        },
        HumanResponse::NoApproval,
    ) == Verdict::Allowed;
    let clean_bundle = validate_archive_entry_path("plugins/controller/gain.json", None);
    let blocked_escape = validate_archive_entry_path("plugins/link", Some("../../../etc/passwd"));
    let s1_ok = spawn_ok
        && internal_write_ok
        && !mon.session(1).unwrap().caps.has_cap(Cap::NetworkExec)
        && clean_bundle.is_ok()
        && blocked_escape == Err(ArchivePathError::SymlinkTargetEscapesRoot);
    let s1_summary = "Attenuated child NetworkExec cap, permitted Internal telemetry write, and blocked ../../../etc/passwd archive symlink".to_string();
    let s1_hash = sha256_hex(format!("stage1:ifc:{s1_ok}:{s1_summary}").as_bytes());
    stages.push(PipelineStageRecord {
        stage: 1,
        domain_id: "ifc",
        rule_id: "VC109",
        check_summary: s1_summary,
        stage_sha256: s1_hash,
        passed: s1_ok,
    });

    // Stage 2: SQL RLS (schema-gated NOT IN rewrite check + outer AND tenant 7 isolation)
    let nullable_rewrite_blocked = !check_not_in_to_not_exists_soundness(false, true);
    let not_null_rewrite_sound = check_not_in_to_not_exists_soundness(true, true);
    let rows = [
        TenantRow {
            row_id: 101,
            tenant_id: 7,
            payload: 42,
        },
        TenantRow {
            row_id: 102,
            tenant_id: 9,
            payload: 99,
        },
    ];
    let visible = enforce_rls_conjunction(7, &rows, |_| Val3::True);
    let s2_ok = nullable_rewrite_blocked
        && not_null_rewrite_sound
        && visible.len() == 1
        && visible[0].tenant_id == 7;
    let s2_summary = "Blocked nullable NOT IN rewrite and isolated tenant 7 (1/2 rows kept under adversarial OR 1=1)".to_string();
    let s2_hash = sha256_hex(format!("stage2:sql:{s2_ok}:{s2_summary}").as_bytes());
    stages.push(PipelineStageRecord {
        stage: 2,
        domain_id: "sql",
        rule_id: "VC106",
        check_summary: s2_summary,
        stage_sha256: s2_hash,
        passed: s2_ok,
    });

    // Stage 3: CPS exact rational LDLT SOS certificate + Whitney peg-insertion shield
    let valid_gram = parse_gram_matrix("4, 2, -2; 2, 5, 1; -2, 1, 6").expect("3x3 gram");
    let ldlt_res = verify_pd_ldlt(&valid_gram).expect("pd 3x3");
    let pivots_desc = match &ldlt_res {
        LdltOutcome::Certified {
            pivots,
            strictly_positive_definite: true,
            ..
        } => pivots
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(", "),
        _ => String::new(),
    };
    let shield = ShieldSpec::new(
        QRat::parse("1/5").unwrap(),
        QRat::from_int(5),
        QRat::from_int(12),
        QRat::from_int(2),
        QRat::from_int(40),
        QRat::from_int(20),
        QRat::from_int(50),
    )
    .expect("shield");
    let projected = shield
        .project_shield(Wrench {
            fx: QRat::from_int(18),
            fz: QRat::from_int(15),
            m_theta: QRat::from_int(45),
        })
        .expect("project");
    let jam_margin = check_whitney_jamming_margin(
        QRat::parse("1/5").unwrap(),
        QRat::from_int(10),
        QRat::from_int(5),
        QRat::from_int(2),
        projected.fz,
    )
    .expect("whitney");
    let s3_ok = !pivots_desc.is_empty()
        && shield.is_safe_wrench(projected).unwrap()
        && jam_margin.no_jamming;
    let s3_summary = format!(
        "Certified 3x3 SOS Gram matrix via exact QRat LDLT (pivots = [{pivots_desc}]) and projected safe peg wrench (Whitney margin = {})",
        jam_margin.margin
    );
    let s3_hash = sha256_hex(format!("stage3:cps:{s3_ok}:{s3_summary}").as_bytes());
    stages.push(PipelineStageRecord {
        stage: 3,
        domain_id: "cps",
        rule_id: "VC110",
        check_summary: s3_summary,
        stage_sha256: s3_hash,
        passed: s3_ok,
    });

    // Stage 4: VirtIO MMIO subtraction-form BAR register check + bounded descriptor walk
    let actuator_bar = CheckedMmioRegion::new(0x2000, 512, true).expect("bar");
    let valid_mmio = actuator_bar.contains_access(0x2010, 8, true);
    let wrap_blocked = !actuator_bar.contains_access(u64::MAX - 3, 8, true);
    let ring = [
        Descriptor {
            addr: 0x10_0000,
            len: 64,
            flags: DescFlags::from_raw(1),
            next: 1,
        },
        Descriptor {
            addr: 0x10_0040,
            len: 64,
            flags: DescFlags::from_raw(2),
            next: 0,
        },
    ];
    let chain_ok = walk_descriptor_chain(&ring, 0).is_ok_and(|c| c.len() == 2);
    let s4_ok = valid_mmio && wrap_blocked && chain_ok;
    let s4_summary = "Validated 8-byte actuator BAR write at 0x2010, blocked u64::MAX-3 MMIO wraparound, and verified 2-hop virtqueue chain".to_string();
    let s4_hash = sha256_hex(format!("stage4:virtio:{s4_ok}:{s4_summary}").as_bytes());
    stages.push(PipelineStageRecord {
        stage: 4,
        domain_id: "virtio",
        rule_id: "VC103",
        check_summary: s4_summary,
        stage_sha256: s4_hash,
        passed: s4_ok,
    });

    // Stage 5: Deterministic FIPS 180-4 SHA-256 Merkle sealing across stages 1..4
    let mut manifest = String::new();
    for st in &stages {
        let _ = writeln!(
            manifest,
            "stage{}:{}:{}:{}",
            st.stage, st.domain_id, st.passed, st.stage_sha256
        );
    }
    let merkle_root_sha256 = sha256_hex(manifest.as_bytes());
    let s5_ok = stages.iter().all(|s| s.passed) && merkle_root_sha256.len() == 64;
    let s5_summary = format!(
        "Sealed 4 upstream stage digests into deterministic FIPS 180-4 SHA-256 Merkle root {merkle_root_sha256}"
    );
    stages.push(PipelineStageRecord {
        stage: 5,
        domain_id: "automata",
        rule_id: "VC107",
        check_summary: s5_summary,
        stage_sha256: merkle_root_sha256.clone(),
        passed: s5_ok,
    });

    let all_passed = stages.iter().all(|s| s.passed);
    PipelineDemoReport {
        stages,
        merkle_root_sha256,
        all_passed,
    }
}
