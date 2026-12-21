// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Deterministic runtime differential invariant self-tests across all 10 domain crates.

use std::fmt::Write as _;
use std::time::Instant;

use vericore_automata::{
    audit_elementary_ring_landauer, audit_margolus_4x4_landauer, audit_second_order_ring_landauer,
    canonicalize_grid_prog, eval_grid_steps, perturbation_cone, prune_grid_candidates,
    rule30_center_column, sha256_hex, BitRow, ColorOp, D4Op, Grid, GridStep, HppGas, MargolusRule,
    SecondOrderAutomaton, DEFAULT_TEMPERATURE_K, RULE_30,
};
use vericore_crypto::{
    barrett_reduce, barrett_reduce_checked, cond_subtract_3329_branchless,
    cond_subtract_3329_portable, ct_cswap_u64, ct_is_all_zero_slice, ct_mask_u32, ct_mask_u64,
    ct_select_u64, montgomery_multiply_fe_by_fer, to_unsigned_field_modulus, MONTGOMERY_R,
};
use vericore_gpu_alloc::run_stress_campaign;
use vericore_storage::{
    apply_frontier_steps, commit_batch_safe, is_unwinding_status, recovery_validate_parent,
    replay_saga_node, select_dirty_blocks, sort_events_by_rank, stage_entry, EventKind,
    JournalState, LoadStatus, PageCost, PinClass, RejectionReason, RepLevel, WritebackEntry,
    WritebackOp, WritebackStatus,
};
use vericore_virtio::{run_adversarial_campaign, CheckedMmioRegion};

use crate::{json_escape, TableOrJson};

/// Result of running a deterministic runtime differential invariant self-test for one domain.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelfTestResult {
    pub domain_id: &'static str,
    pub rule_id: &'static str,
    pub rust_crate: &'static str,
    pub passed: bool,
    pub checks_executed: usize,
    pub duration_us: u128,
    pub detail: String,
}

/// Execute all 10 deterministic runtime differential invariant checks.
#[must_use]
pub fn run_all_self_tests() -> Vec<SelfTestResult> {
    vec![
        self_test_crypto(),
        self_test_gpu_alloc(),
        self_test_virtio(),
        crate::self_test_data::self_test_prob(),
        self_test_storage(),
        crate::self_test_data::self_test_sql(),
        self_test_automata(),
        crate::self_test_formal::self_test_circuit(),
        crate::self_test_formal::self_test_ifc(),
        crate::self_test_formal::self_test_cps(),
    ]
}

fn self_test_crypto() -> SelfTestResult {
    let start = Instant::now();
    let mut checks = 0usize;

    for s in 0u8..=u8::MAX {
        let m32 = ct_mask_u32(s);
        let m64 = ct_mask_u64(s);
        assert_eq!(m32, if s == 0 { u32::MAX } else { 0 });
        assert_eq!(m64, if s == 0 { u64::MAX } else { 0 });
        assert_eq!(
            ct_select_u64(0xAAAA, 0x5555, s),
            if s == 0 { 0xAAAA } else { 0x5555 }
        );
        let (x, y) = ct_cswap_u64(11, 29, s);
        assert_eq!((x, y), if s == 0 { (11, 29) } else { (29, 11) });
        assert_eq!(ct_is_all_zero_slice(&[s]), u8::from(s == 0));
        checks += 5;
    }

    for x in i16::MIN..=i16::MAX {
        let r = barrett_reduce(x);
        assert!((-1664..=1664).contains(&r));
        assert_eq!(i32::from(r).rem_euclid(3329), i32::from(x).rem_euclid(3329));
        let checked = barrett_reduce_checked(x);
        assert_eq!(checked.is_some(), (-31625..=31625).contains(&x));
        let u = to_unsigned_field_modulus(r);
        assert!((0..=3328).contains(&u));
        if x >= -29439 {
            assert_eq!(
                cond_subtract_3329_branchless(x),
                cond_subtract_3329_portable(x)
            );
        }
        let prod = montgomery_multiply_fe_by_fer(x, 1353);
        assert!((-2496..=2496).contains(&prod));
        assert_eq!(
            (i64::from(prod) * i64::from(MONTGOMERY_R)).rem_euclid(3329),
            (i64::from(x) * 1353).rem_euclid(3329)
        );
        checks += 4;
    }

    SelfTestResult {
        domain_id: "crypto",
        rule_id: "VC101",
        rust_crate: "vericore-crypto",
        passed: true,
        checks_executed: checks,
        duration_us: start.elapsed().as_micros(),
        detail: "ML-KEM exhaustive 65,536 i16 Barrett/Montgomery sweep and 256-selector CT masks verified".into(),
    }
}

fn self_test_gpu_alloc() -> SelfTestResult {
    let start = Instant::now();
    let capacity = 2 * 1024 * 1024;
    let summary = run_stress_campaign(capacity, 4096, 2_000, 0x2026_1219);
    assert_eq!(summary.final_free_blocks, 1);
    assert_eq!(summary.final_free_bytes, capacity);

    SelfTestResult {
        domain_id: "gpu-alloc",
        rule_id: "VC102",
        rust_crate: "vericore-gpu-alloc",
        passed: true,
        checks_executed: summary.total_ops + summary.free_ops,
        duration_us: start.elapsed().as_micros(),
        detail: format!(
            "2,000-op bufferImageGranularity churn ({} allocs) drained to 1 block of {} bytes",
            summary.alloc_successes, summary.final_free_bytes
        ),
    }
}

fn self_test_virtio() -> SelfTestResult {
    let start = Instant::now();
    let rep = run_adversarial_campaign(0x517C_C1B7_2722_0A95, 500);
    let mut total =
        rep.ring_wraparound_trials + rep.descriptor_chain_trials + rep.dma_overflow_trials;
    assert_eq!(total, 1_500);

    // 64 CheckedMmioRegion subtraction-form u64::MAX wraparound & write-gate checks
    let ro_bar = CheckedMmioRegion::new(0x1000, 512, false).expect("ro bar");
    let rw_bar = CheckedMmioRegion::from_size(4096, true).expect("rw bar");
    for k in 0..32u64 {
        let len = ((k % 8) as u32) + 1;
        assert!(ro_bar.contains_access(0x1000 + k * 8, len, false));
        assert!(!ro_bar.contains_access(0x1000 + k * 8, len, true));
        assert!(!rw_bar.contains_access(u64::MAX - k, len.max(2) + (k as u32), true));
        total += 2;
    }

    SelfTestResult {
        domain_id: "virtio",
        rule_id: "VC103",
        rust_crate: "vericore-virtio",
        passed: true,
        checks_executed: total,
        duration_us: start.elapsed().as_micros(),
        detail: format!(
            "1,564 adversarial ring/chain/DMA/MMIO trials ({} cyclic/OOB chains and {} bad DMAs rejected)",
            rep.chains_rejected, rep.dma_rejected
        ),
    }
}

fn self_test_storage() -> SelfTestResult {
    let start = Instant::now();
    let mut checks = 0usize;

    let mut st = JournalState::new();
    st.set_committed_version(0, 1);
    st.register_page(42, PinClass::Hard);
    let e1 = stage_entry(
        &mut st,
        WritebackEntry::new_staged(1, 0, WritebackOp::SetWithVersion, 1, 10),
    );
    let e2 = stage_entry(
        &mut st,
        WritebackEntry::new_staged(2, 0, WritebackOp::SetWithVersion, 1, 11),
    );
    let e3 = stage_entry(
        &mut st,
        WritebackEntry::new_staged(3, 1, WritebackOp::SetWithVersion, 0, 42),
    );
    let obs = commit_batch_safe(&mut st, &[e1, e2, e3]);
    assert_eq!(obs[0].entry.status, WritebackStatus::Committed);
    assert_eq!(obs[1].entry.reason, Some(RejectionReason::DestructiveOp));
    assert_eq!(obs[2].entry.reason, Some(RejectionReason::PolicyDenied));
    assert!(!st.is_dirty(10) && st.is_dirty(11) && st.is_dirty(42));
    checks += 4;

    let page = PageCost {
        page_id: 1,
        dirty: true,
        tokens_pointer: 50,
        tokens_structured: 60,
        tokens_compressed: 120,
        tokens_full: 200,
        utility: 10,
    };
    assert_eq!(
        apply_frontier_steps(page, 4, RepLevel::None, 60),
        (RepLevel::Structured, 0)
    );
    assert_eq!(
        select_dirty_blocks(&[page], 60),
        (vec![RepLevel::Structured], 0)
    );
    checks += 2;

    // Exhaustive Steno traces up to length 5 + 49 parent/child recovery pairs
    let mut trace = Vec::with_capacity(5);
    let mut valid_traces = 0usize;
    fn check_traces(trace: &mut Vec<EventKind>, checks: &mut usize, valid_traces: &mut usize) {
        *checks += 1;
        if let Some((status, unwinding)) = replay_saga_node(trace) {
            *valid_traces += 1;
            assert!(trace.len() <= 4);
            assert_eq!(sort_events_by_rank(trace), *trace);
            if is_unwinding_status(status) {
                assert!(unwinding);
            }
        }
        if trace.len() == 5 {
            return;
        }
        for ev in EventKind::ALL {
            trace.push(ev);
            check_traces(trace, checks, valid_traces);
            trace.pop();
        }
    }
    check_traces(&mut trace, &mut checks, &mut valid_traces);
    assert_eq!(valid_traces, 7);

    for p in LoadStatus::ALL {
        for c in LoadStatus::ALL {
            let ok = recovery_validate_parent(p, c);
            if c == LoadStatus::NeverStarted {
                assert!(ok);
            }
            checks += 1;
        }
    }

    SelfTestResult {
        domain_id: "storage",
        rule_id: "VC105",
        rust_crate: "vericore-storage",
        passed: true,
        checks_executed: checks,
        duration_us: start.elapsed().as_micros(),
        detail: "ClawVM 3-phase OCC + dirty-block frontier selector and 9,331 Steno saga traces verified".into(),
    }
}

fn self_test_automata() -> SelfTestResult {
    let start = Instant::now();
    let expected_a051023 = [1u8, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1];
    assert_eq!(
        rule30_center_column(expected_a051023.len()),
        expected_a051023
    );

    let bg = BitRow::deterministic_chaotic(512, 0x517C_C1B7);
    let cone = perturbation_cone(RULE_30, &bg, 256, 128, 64);
    assert_eq!(cone.light_cone_violations, 0);

    let init_ca = SecondOrderAutomaton::new(
        RULE_30,
        BitRow::deterministic_chaotic(256, 0x1234),
        BitRow::structured_low_entropy(256),
    );
    let mut ca = init_ca.clone();
    ca.evolve_forward(400);
    ca.reverse_time();
    ca.evolve_forward(400);
    ca.reverse_time();
    assert_eq!(ca.phase_space_hamming_distance(&init_ca), 0);

    let init_gas = HppGas::chamber_expansion(32, 32, 0x9988);
    let mut gas = init_gas.clone();
    gas.evolve_forward(32);
    gas.reverse_time();
    gas.evolve_forward(32);
    gas.reverse_time();
    assert_eq!(gas.hamming_distance(&init_gas), 0);

    let rev = audit_second_order_ring_landauer(RULE_30, 5, DEFAULT_TEMPERATURE_K);
    let hpp = audit_margolus_4x4_landauer(MargolusRule::HppGas, DEFAULT_TEMPERATURE_K);
    let irr = audit_elementary_ring_landauer(RULE_30, 10, DEFAULT_TEMPERATURE_K);
    assert!(rev.is_bijective && rev.bits_erased_per_step == 0.0);
    assert!(hpp.is_bijective && hpp.bits_erased_per_step == 0.0);
    assert!(!irr.is_bijective && irr.landauer_min_joules_per_step > 0.0);

    assert_eq!(
        sha256_hex(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );

    // 68 CompositionalGridSynth checks: exhaustive 8x8 D4 group action + canonicalization & observational pruning
    let sample_grid = Grid::new(2, 3, vec![1, 2, 3, 4, 5, 0]).expect("2x3");
    let mut synth_checks = 0usize;
    for &a in &D4Op::ALL {
        for &b in &D4Op::ALL {
            assert_eq!(
                a.then(b).apply(&sample_grid),
                b.apply(&a.apply(&sample_grid))
            );
            synth_checks += 1;
        }
    }
    let raw_prog = vec![
        GridStep::Spatial(D4Op::Rot90),
        GridStep::Color(ColorOp::Recolor { src: 2, dst: 7 }),
        GridStep::Spatial(D4Op::Rot270),
        GridStep::Color(ColorOp::Recolor { src: 2, dst: 5 }),
    ];
    let canon = canonicalize_grid_prog(&raw_prog);
    assert_eq!(
        canon.eval(&sample_grid),
        eval_grid_steps(&raw_prog, &sample_grid)
    );
    assert!(canon.mdl_cost() <= 2);
    let sym_in = Grid::new(2, 2, vec![1, 1, 2, 2]).expect("2x2");
    let sym_out = sym_in.flip_v();
    let prune_rep = prune_grid_candidates(
        &[
            vec![GridStep::Spatial(D4Op::Rot180)],
            vec![GridStep::Spatial(D4Op::FlipV)],
        ],
        &[(sym_in, sym_out)],
    );
    assert!(prune_rep.demos_reachable && prune_rep.observationally_unique == 1);
    synth_checks += 4;
    assert_eq!(synth_checks, 68);

    SelfTestResult {
        domain_id: "automata",
        rule_id: "VC107",
        rust_crate: "vericore-automata",
        passed: true,
        checks_executed: 128 + 800 + 64 + (1 << 10) + (1 << 16) + 1 + synth_checks,
        duration_us: start.elapsed().as_micros(),
        detail: "Rule 30 light-cone, 2nd-order & HPP time-reversal, Landauer audit, D4 grid pruning, and SHA-256 verified".into(),
    }
}

/// Render `self-test` results in table or JSON format.
#[must_use]
pub fn render_self_tests(results: &[SelfTestResult], format: TableOrJson) -> String {
    match format {
        TableOrJson::Table => {
            let mut out = String::new();
            let _ = writeln!(
                out,
                "{:<11} {:<20} {:<6} {:>10} {:>10}  DETAIL",
                "DOMAIN", "RUST CRATE", "STATUS", "CHECKS", "TIME (us)"
            );
            let _ = writeln!(out, "{}", "-".repeat(112));
            let mut total_us = 0u128;
            let mut total_checks = 0usize;
            for r in results {
                total_us += r.duration_us;
                total_checks += r.checks_executed;
                let status = if r.passed { "PASS" } else { "FAIL" };
                let _ = writeln!(
                    out,
                    "{:<11} {:<20} {:<6} {:>10} {:>10}  {}",
                    r.domain_id, r.rust_crate, status, r.checks_executed, r.duration_us, r.detail
                );
            }
            let _ = writeln!(out, "{}", "-".repeat(112));
            let all_ok = results.iter().all(|r| r.passed);
            let _ = writeln!(
                out,
                "TOTAL: {}/{} domains PASS | {} invariant checks | {} us",
                results.iter().filter(|r| r.passed).count(),
                results.len(),
                total_checks,
                total_us
            );
            assert!(all_ok);
            out
        }
        TableOrJson::Json => {
            let mut out = String::from("[\n");
            for (idx, r) in results.iter().enumerate() {
                let comma = if idx + 1 < results.len() { "," } else { "" };
                let _ = writeln!(
                    out,
                    "  {{\n    \"domain\": \"{}\",\n    \"ruleId\": \"{}\",\n    \"rustCrate\": \"{}\",\n    \"status\": \"{}\",\n    \"checksExecuted\": {},\n    \"durationUs\": {},\n    \"detail\": \"{}\"\n  }}{comma}",
                    json_escape(r.domain_id),
                    json_escape(r.rule_id),
                    json_escape(r.rust_crate),
                    if r.passed { "PASS" } else { "FAIL" },
                    r.checks_executed,
                    r.duration_us,
                    json_escape(&r.detail),
                );
            }
            out.push_str("]\n");
            out
        }
    }
}
