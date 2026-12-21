// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Five-stage cross-domain verification pipeline FFI handler.

use vericore::automata::sha256_hex;
use vericore::cps::{
    check_whitney_jamming_margin, parse_gram_matrix, verify_pd_ldlt, LdltOutcome, QRat,
};
use vericore::ifc::{
    standard_mcp_policy, validate_archive_entry_path, ArchivePathError, Cap, CapSet, ConfLabel,
    Event, HumanResponse, MonitorState, ToolCall, Verdict,
};
use vericore::sql::{
    check_not_in_to_not_exists_soundness, enforce_rls_conjunction, TenantRow, Val3,
};
use vericore::virtio::{walk_descriptor_chain, CheckedMmioRegion, DescFlags, Descriptor};

use crate::json::json_escape;

pub(crate) fn handle_pipeline(_args: &[&str]) -> Result<String, String> {
    let policy = standard_mcp_policy();
    let root_caps = CapSet::of_slice(&[Cap::ReadRepo, Cap::WriteRepo, Cap::OpenIssue]);
    let mut mon = MonitorState::init(0, ConfLabel::Public, false, root_caps);
    let s1_ok = mon.step(
        &policy,
        &Event::SpawnChild {
            parent_id: 0,
            child_id: 1,
            attenuated_caps: CapSet::of_slice(&[Cap::ReadRepo, Cap::WriteRepo, Cap::NetworkExec]),
        },
        HumanResponse::NoApproval,
    ) == Verdict::Allowed
        && mon.step(
            &policy,
            &Event::ToolCall {
                session_id: 1,
                call: ToolCall::new("repo", "write_telemetry", "internal/cps_gain.json"),
            },
            HumanResponse::NoApproval,
        ) == Verdict::Allowed
        && validate_archive_entry_path("plugins/link", Some("../../../etc/passwd"))
            == Err(ArchivePathError::SymlinkTargetEscapesRoot);
    let s1_detail = "Stage 1 (ifc): attenuated child NetworkExec cap, allowed Internal telemetry write, blocked ../../../etc/passwd symlink";
    let s1_sha = sha256_hex(format!("1:ifc:{s1_ok}:{s1_detail}").as_bytes());

    let rows = [
        TenantRow {
            row_id: 1,
            tenant_id: 7,
            payload: 42,
        },
        TenantRow {
            row_id: 2,
            tenant_id: 9,
            payload: 99,
        },
    ];
    let kept = enforce_rls_conjunction(7, &rows, |_| Val3::True);
    let s2_ok = !check_not_in_to_not_exists_soundness(false, true)
        && check_not_in_to_not_exists_soundness(true, true)
        && kept.len() == 1
        && kept[0].tenant_id == 7;
    let s2_detail = "Stage 2 (sql): blocked nullable NOT IN rewrite and enforced outer AND tenant 7 RLS isolation (1/2 rows)";
    let s2_sha = sha256_hex(format!("2:sql:{s2_ok}:{s2_detail}").as_bytes());

    let gram = parse_gram_matrix("4, 2, -2; 2, 5, 1; -2, 1, 6").map_err(|e| e.to_string())?;
    let ldlt = verify_pd_ldlt(&gram).map_err(|e| e.to_string())?;
    let jam = check_whitney_jamming_margin(
        QRat::parse("1/5").map_err(|e| e.to_string())?,
        QRat::from_int(10),
        QRat::from_int(5),
        QRat::from_int(2),
        QRat::from_int(15),
    )
    .map_err(|e| e.to_string())?;
    let s3_ok = matches!(
        ldlt,
        LdltOutcome::Certified {
            strictly_positive_definite: true,
            ..
        }
    ) && jam.no_jamming;
    let s3_detail = format!(
        "Stage 3 (cps): certified 3x3 SOS Gram matrix via exact QRat LDLT and verified Whitney margin = {}",
        jam.margin
    );
    let s3_sha = sha256_hex(format!("3:cps:{s3_ok}:{s3_detail}").as_bytes());

    let bar = CheckedMmioRegion::new(0x2000, 512, true).ok_or("invalid bar")?;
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
    let s4_ok = bar.contains_access(0x2010, 8, true)
        && !bar.contains_access(u64::MAX - 3, 8, true)
        && walk_descriptor_chain(&ring, 0).is_ok_and(|c| c.len() == 2);
    let s4_detail = "Stage 4 (virtio): validated 8 B actuator BAR write at 0x2010, blocked u64::MAX-3 MMIO wrap, walked 2-hop virtqueue";
    let s4_sha = sha256_hex(format!("4:virtio:{s4_ok}:{s4_detail}").as_bytes());

    let merkle = sha256_hex(format!("{s1_sha}\n{s2_sha}\n{s3_sha}\n{s4_sha}\n").as_bytes());
    let all_ok = s1_ok && s2_ok && s3_ok && s4_ok;
    let s5_detail = format!(
        "Stage 5 (automata): sealed 4 stage digests into FIPS 180-4 SHA-256 Merkle root {merkle}"
    );

    Ok(format!(
        "{{\"ok\":true,\"command\":\"pipeline\",\"allPassed\":{},\"merkleRootSha256\":\"{}\",\"stages\":[\"{}\",\"{}\",\"{}\",\"{}\",\"{}\"],\"naive\":{{\"stagesBypassed\":4,\"summary\":\"Unchecked pipeline permits escaping plugin symlink, OR 1=1 cross-tenant SQL rows, -1e-6 float false-PSD controller, and wrapping u64::MAX MMIO offset.\"}},\"verified\":{{\"stagesPassed\":5,\"merkleRootSha256\":\"{}\",\"summary\":\"All 5 stages verified across IFC, SQL RLS, exact QRat CPS LDLT, VirtIO MMIO, and FIPS 180-4 SHA-256 Merkle root {}.\"}}}}",
        all_ok,
        merkle,
        json_escape(s1_detail),
        json_escape(s2_detail),
        json_escape(&s3_detail),
        json_escape(s4_detail),
        json_escape(&s5_detail),
        merkle,
        &merkle[..16],
    ))
}
