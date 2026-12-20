//! Live side-by-side "Naive / Unverified Behavior vs. VeriCore Verified Guard"
//! demonstrations across all 8 proof-carrying domains (`vericore demo`).

use std::fmt::Write as _;

use vericore_automata::{
    audit_elementary_ring_landauer, audit_margolus_4x4_landauer, gas_coarse_entropy, HppGas,
    MargolusRule, DEFAULT_TEMPERATURE_K, RULE_30,
};
use vericore_circuit::{cancel_self_inverse_pass, circuits_truth_table_equivalent, Gate};
use vericore_crypto::{barrett_reduce, barrett_reduce_checked, ct_is_all_zero_slice};
use vericore_gpu_alloc::{checked_align_up, is_on_same_page, ResourceKind, SubAllocator};
use vericore_prob::{
    check_joint_consistency, frechet_conjunction, Constraint, Interval, Model, ProbInterval,
    PropagationOutcome, Rational,
};
use vericore_sql::{
    check_not_in_to_not_exists_soundness, enforce_rls_conjunction, sql_not_exists, sql_not_in,
    TenantRow, Val3,
};
use vericore_storage::{
    batch_commit_unchecked, clear_all_dirty, commit_batch_safe, replay_saga_node, stage_entry,
    EventKind, JournalState, RejectionReason, WritebackEntry, WritebackOp, WritebackStatus,
};
use vericore_virtio::{walk_descriptor_chain, ChainError, DescFlags, Descriptor, DmaRegion};

use crate::{json_escape, TableOrJson};

/// Live side-by-side outcome comparing a naive unverified implementation against VeriCore.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DemoRecord {
    pub domain_id: &'static str,
    pub rule_id: &'static str,
    pub rust_module: &'static str,
    pub scenario: String,
    pub naive_behavior: String,
    pub verified_guard: String,
    pub guarded: bool,
}

fn demo_crypto() -> DemoRecord {
    let mut secret_nonzero = [0u8; 32];
    secret_nonzero[0] = 0x80;
    let secret_zeros = [0u8; 32];

    // Naive early-return secret comparison leaks prefix length via step count
    let mut naive_steps_nonzero = 0usize;
    let mut naive_zero_a = true;
    for &b in &secret_nonzero {
        naive_steps_nonzero += 1;
        if b != 0 {
            naive_zero_a = false;
            break;
        }
    }
    let mut naive_steps_zeros = 0usize;
    for &b in &secret_zeros {
        naive_steps_zeros += 1;
        if b != 0 {
            break;
        }
    }
    assert!(!naive_zero_a && naive_steps_nonzero == 1 && naive_steps_zeros == 32);

    // Naive i16 multiplication at x = 29,000 overflows i16, and checked q * 3329 at x = 32,000 overflows i16
    let x_29k: i16 = 29_000;
    let naive_i16_mul = x_29k.checked_mul(20_159);
    assert!(naive_i16_mul.is_none());
    let checked_32k = barrett_reduce_checked(32_000);
    assert!(checked_32k.is_none());

    // VeriCore constant-time slice check and wrapping Barrett reduction across all 65,536 i16
    let ct_nonzero = ct_is_all_zero_slice(&secret_nonzero);
    let ct_zeros = ct_is_all_zero_slice(&secret_zeros);
    let r_29k = barrett_reduce(x_29k);
    let r_32k = barrett_reduce(32_000);
    assert_eq!((ct_nonzero, ct_zeros), (0, 1));
    assert_eq!(
        i32::from(r_29k).rem_euclid(3329),
        i32::from(x_29k).rem_euclid(3329)
    );
    assert_eq!(
        i32::from(r_32k).rem_euclid(3329),
        32_000i32.rem_euclid(3329)
    );

    DemoRecord {
        domain_id: "crypto",
        rule_id: "VC101",
        rust_module: "vericore::crypto",
        scenario: "32-byte secret zero check ([0x80, 0, ..] vs [0; 32]) and ML-KEM (q = 3329) i16 Barrett reduction at x = 29000 and 32000".into(),
        naive_behavior: format!(
            "Early-return stops at byte {naive_steps_nonzero}/32 vs {naive_steps_zeros}/32 (timing leak); i16 mul at 29000 = {naive_i16_mul:?} and checked Barrett at 32000 = {checked_32k:?} (overflow)"
        ),
        verified_guard: format!(
            "ct_is_all_zero_slice folds all 32/32 bytes -> ({ct_nonzero}, {ct_zeros}); barrett_reduce(29000) = {r_29k}, barrett_reduce(32000) = {r_32k} (valid across all 65,536 i16)"
        ),
        guarded: true,
    }
}

fn demo_gpu_alloc() -> DemoRecord {
    let arena_bytes = 65_536u64;
    let granularity = 4096u64;

    // Naive 256-byte alignment places Linear buffer [0..100) and Optimal image [256..384) on page 0
    let naive_lin_off = 0u64;
    let naive_opt_off = checked_align_up(100, 256).expect("align 256");
    let naive_same_page =
        is_on_same_page(naive_lin_off, 100, naive_opt_off, granularity).expect("page check");
    assert_eq!(naive_opt_off, 256);
    assert!(naive_same_page);

    // VeriCore SubAllocator separates conflicting tiling kinds across 4096-byte pages and coalesces on drain
    let mut sub = SubAllocator::new(arena_bytes, granularity).expect("valid arena");
    let lin = sub
        .alloc(100, 16, ResourceKind::Linear)
        .expect("linear alloc");
    let opt = sub
        .alloc(128, 256, ResourceKind::Optimal)
        .expect("optimal alloc");
    let guarded_same_page =
        is_on_same_page(lin.offset, lin.size, opt.offset, granularity).expect("page check");
    assert_eq!(
        (lin.offset, opt.offset, guarded_same_page),
        (0, 4096, false)
    );

    sub.free(lin.handle).expect("free linear");
    sub.free(opt.handle).expect("free optimal");
    assert_eq!(sub.free_block_count(), 1);
    assert_eq!(sub.free_bytes(), arena_bytes);

    DemoRecord {
        domain_id: "gpu-alloc",
        rule_id: "VC102",
        rust_module: "vericore::gpu_alloc",
        scenario: "100 B Linear buffer + 128 B Optimal image (256 B align) in a 64 KiB arena with 4096 B Vulkan bufferImageGranularity".into(),
        naive_behavior: format!(
            "256 B alignment places Linear@{naive_lin_off} and Optimal@{naive_opt_off} on Vulkan page 0 (same_page = {naive_same_page}, aliasing hazard)"
        ),
        verified_guard: format!(
            "SubAllocator places Linear@{} (page 0) and Optimal@{} (page 1, same_page = {guarded_same_page}), then coalesces to {} free block ({} B) on drain",
            lin.offset,
            opt.offset,
            sub.free_block_count(),
            sub.free_bytes()
        ),
        guarded: true,
    }
}

fn demo_virtio() -> DemoRecord {
    let region_base = 0x10_0000u64;
    let region_size = 4096u64;
    let region_end = region_base + region_size;
    let attack_addr = u64::MAX - 15;
    let attack_len = 64u32;

    // Naive wrapping addition `addr + len <= region_end` wraps around u64::MAX to 48 <= 0x101000
    let naive_wrapped_end = attack_addr.wrapping_add(u64::from(attack_len));
    let naive_dma_ok = naive_wrapped_end <= region_end;
    assert!(naive_dma_ok);

    // Cyclic 2-descriptor loop inside a 4-slot virtqueue: 0 -> 1 -> 0
    let idle_desc = Descriptor {
        addr: region_base,
        len: 64,
        flags: DescFlags::from_raw(0),
        next: 0,
    };
    let cyclic_ring = [
        Descriptor {
            addr: region_base,
            len: 64,
            flags: DescFlags::from_raw(1),
            next: 1,
        },
        Descriptor {
            addr: region_base + 64,
            len: 64,
            flags: DescFlags::from_raw(1),
            next: 0,
        },
        idle_desc,
        idle_desc,
    ];
    let mut naive_hops = 0usize;
    let mut cur = 0usize;
    while naive_hops < 32 {
        naive_hops += 1;
        cur = usize::from(cyclic_ring[cur].next);
    }
    assert_eq!(naive_hops, 32);

    // VeriCore overflow-safe DMA containment and fuel-bounded cycle detector
    let region = DmaRegion::new(region_base, 0x80_0000, region_size, false).expect("dma");
    let guarded_dma_ok = region.contains_slice(attack_addr, attack_len);
    let guarded_walk = walk_descriptor_chain(&cyclic_ring, 0);
    assert!(!guarded_dma_ok);
    assert_eq!(guarded_walk, Err(ChainError::CycleDetected));

    DemoRecord {
        domain_id: "virtio",
        rule_id: "VC103",
        rust_module: "vericore::virtio",
        scenario: "Guest DMA request (addr = u64::MAX - 15, len = 64) against [0x100000, 0x101000) and cyclic descriptor ring (0 -> 1 -> 0)".into(),
        naive_behavior: format!(
            "Wrapping addr + len = {naive_wrapped_end} <= 0x{region_end:x} accepts OOB DMA (accept = {naive_dma_ok}); unguarded walker spins {naive_hops}+ hops without halting"
        ),
        verified_guard: format!(
            "DmaRegion::contains_slice = {guarded_dma_ok} (wraparound blocked); walk_descriptor_chain = {guarded_walk:?}"
        ),
        guarded: true,
    }
}

fn demo_prob() -> DemoRecord {
    // 1. Naive independence P(A)*P(B) on P(A) = 0.10, P(B) = 0.10 vs Frechet upper bound 0.10
    let p_tail = Rational::parse("0.10").expect("0.10");
    let iv_tail = ProbInterval::point(p_tail).expect("point 0.10");
    let frechet_tail = frechet_conjunction(iv_tail, iv_tail).expect("frechet tail");
    let naive_indep_tail = 0.10_f64 * 0.10_f64;

    // 2. Conflicting cross-module priors: P(A) in [0.85, 1], P(B) in [0.85, 1], P(A and B) in [0, 0.60]
    let mut model = Model::new("service_slo_conflict");
    let a = model.add_node("AuthUp", "auth_team");
    let b = model.add_node("DbUp", "db_team");
    let ab = model.add_node("BothUp", "gateway_team");
    model.add_constraint(Constraint::Prior {
        module: "auth_team".into(),
        node: a,
        bounds: Interval::new(Rational::parse("0.85").expect("0.85"), Rational::ONE),
    });
    model.add_constraint(Constraint::Prior {
        module: "db_team".into(),
        node: b,
        bounds: Interval::new(Rational::parse("0.85").expect("0.85"), Rational::ONE),
    });
    model.add_constraint(Constraint::Prior {
        module: "gateway_team".into(),
        node: ab,
        bounds: Interval::new(Rational::ZERO, Rational::parse("0.60").expect("0.60")),
    });
    model.add_constraint(Constraint::And {
        module: "gateway_team".into(),
        a,
        b,
        ab,
    });

    let outcome = check_joint_consistency(&model).expect("propagate");
    let witness_summary = match outcome {
        PropagationOutcome::Inconsistent { witness, .. } => format!(
            "Inconsistent on {} (derived empty interval {})",
            witness.conflicting_node_name, witness.empty_interval
        ),
        PropagationOutcome::Consistent { .. } => unreachable!("contradictory priors must refute"),
    };

    DemoRecord {
        domain_id: "prob",
        rule_id: "VC104",
        rust_module: "vericore::prob",
        scenario: "Tail-risk conjunction P(A)=P(B)=1/10 and conflicting module priors P(A), P(B) in [0.85, 1] with P(A and B) in [0, 0.60]".into(),
        naive_behavior: format!(
            "Assumes independent P(A)*P(B) = {naive_indep_tail:.2} (10x below 0.10 correlated ceiling) and accepts separate [0.85, 1] + [0, 0.60] priors unchecked"
        ),
        verified_guard: format!(
            "Exact i128 Rational Frechet bound = {frechet_tail} (no independence assumed); check_joint_consistency -> {witness_summary}"
        ),
        guarded: true,
    }
}

fn demo_storage() -> DemoRecord {
    let raw_e1 = WritebackEntry::new_staged(1, 0, WritebackOp::SetWithVersion, 1, 10);
    let raw_e2 = WritebackEntry::new_staged(2, 0, WritebackOp::SetWithVersion, 1, 11);

    // Naive validate-all + commit_unchecked + clear_all_dirty clobbers version and loses rejected dirty bit
    let mut naive_st = JournalState::new();
    naive_st.set_committed_version(0, 1);
    let n1 = stage_entry(&mut naive_st, raw_e1.clone());
    let n2 = stage_entry(&mut naive_st, raw_e2.clone());
    let naive_out = batch_commit_unchecked(&mut naive_st, &[n1, n2]);
    // Even if entry 2 had failed downstream, indiscriminate clear_all_dirty wipes page 11's dirty flag
    clear_all_dirty(&mut naive_st, &[10, 11]);
    assert_eq!(naive_st.committed_version(0), 3);
    assert!(!naive_st.is_dirty(11));
    assert!(naive_out
        .iter()
        .all(|e| e.status == WritebackStatus::Committed));

    // VeriCore 3-phase commit_batch_safe + Steno monotonic saga unwinding
    let mut safe_st = JournalState::new();
    safe_st.set_committed_version(0, 1);
    let s1 = stage_entry(&mut safe_st, raw_e1);
    let s2 = stage_entry(&mut safe_st, raw_e2);
    let safe_out = commit_batch_safe(&mut safe_st, &[s1, s2]);
    assert_eq!(safe_out[0].entry.status, WritebackStatus::Committed);
    assert_eq!(
        safe_out[1].entry.reason,
        Some(RejectionReason::DestructiveOp)
    );
    assert!(!safe_st.is_dirty(10) && safe_st.is_dirty(11));

    let saga = replay_saga_node(&[
        EventKind::Started,
        EventKind::Succeeded,
        EventKind::UndoStarted,
        EventKind::UndoFailed,
    ])
    .expect("valid steno trace");
    assert!(saga.1);

    DemoRecord {
        domain_id: "storage",
        rule_id: "VC105",
        rust_module: "vericore::storage",
        scenario: "Two concurrent SetWithVersion(v=1) writes on key 0 (pages 10, 11) and Steno saga UndoFailed crash log".into(),
        naive_behavior: format!(
            "batch_commit_unchecked commits both stale writes (version 1 -> {}) and clear_all_dirty sets page 11 dirty = {} (write lost)",
            naive_st.committed_version(0),
            naive_st.is_dirty(11)
        ),
        verified_guard: format!(
            "commit_batch_safe commits page 10 (v=2, dirty={}), rejects stale page 11 ({:?}, dirty={}); Steno replay_saga_node -> ({:?}, unwinding={})",
            safe_st.is_dirty(10),
            safe_out[1].entry.reason.unwrap(),
            safe_st.is_dirty(11),
            saga.0,
            saga.1
        ),
        guarded: true,
    }
}

fn demo_sql() -> DemoRecord {
    let subquery = [Some(2), None];
    let probe = Some(1);

    // Naive optimizer rewrites `1 NOT IN (SELECT y FROM t)` to `NOT EXISTS` on nullable t = [2, NULL]
    let naive_rewritten_passes = sql_not_exists(probe, &subquery).where_passes();
    assert!(naive_rewritten_passes);

    let rows = [
        TenantRow {
            row_id: 1,
            tenant_id: 7,
            payload: 100,
        },
        TenantRow {
            row_id: 2,
            tenant_id: 8,
            payload: 200,
        },
    ];
    // Naive unparenthesized string filter `tenant_id = 7 OR 1=1`
    let naive_or_visible = rows.iter().filter(|r| r.tenant_id == 7 || true).count();
    assert_eq!(naive_or_visible, 2);

    // VeriCore schema-gated rewrite verifier and Kleene 3VL RLS conjunction guard
    let rewrite_sound = check_not_in_to_not_exists_soundness(false, true);
    let exact_not_in = sql_not_in(probe, &subquery);
    let guarded_rls = enforce_rls_conjunction(7, &rows, |_| Val3::True);
    assert!(!rewrite_sound);
    assert_eq!(exact_not_in, Val3::Unknown);
    assert!(!exact_not_in.where_passes());
    assert_eq!(guarded_rls.len(), 1);
    assert_eq!(guarded_rls[0].tenant_id, 7);

    DemoRecord {
        domain_id: "sql",
        rule_id: "VC106",
        rust_module: "vericore::sql",
        scenario: "WHERE 1 NOT IN (SELECT y FROM t) over t = [2, NULL] and adversarial OR 1=1 predicate across tenants 7 and 8".into(),
        naive_behavior: format!(
            "Unguarded NOT EXISTS rewrite returns row (where_passes = {naive_rewritten_passes}); naive OR 1=1 filter exposes {naive_or_visible}/2 tenant rows"
        ),
        verified_guard: format!(
            "check_not_in_to_not_exists_soundness = {rewrite_sound} (sql_not_in = {exact_not_in:?}, where_passes = {}); enforce_rls_conjunction keeps {}/2 rows (tenant 7 only)",
            exact_not_in.where_passes(),
            guarded_rls.len()
        ),
        guarded: true,
    }
}

fn demo_automata() -> DemoRecord {
    // Irreversible 10-cell Rule 30 Landauer collision audit vs reversible 2D HPP lattice gas
    let irr = audit_elementary_ring_landauer(RULE_30, 10, DEFAULT_TEMPERATURE_K);
    let rev_hpp = audit_margolus_4x4_landauer(MargolusRule::HppGas, DEFAULT_TEMPERATURE_K);
    assert!(!irr.is_bijective && irr.in_degree_collisions > 0);
    assert!(rev_hpp.is_bijective && rev_hpp.bits_erased_per_step == 0.0);

    // Evolve 32x32 2D HPP droplet forward 40 steps (entropy rises) and backward 40 steps (0 bit errors)
    let init_gas = HppGas::chamber_expansion(32, 32, 0x9988);
    let s_init = gas_coarse_entropy(&init_gas, 8, 8).shannon_bits_per_macrocell;
    let mut gas = init_gas.clone();
    gas.evolve_forward(40);
    let s_mid = gas_coarse_entropy(&gas, 8, 8).shannon_bits_per_macrocell;
    let mid_diff = gas.hamming_distance(&init_gas);
    assert!(s_mid > s_init && mid_diff > 100);

    for _ in 0..40 {
        gas.step_backward();
    }
    let bit_errors = gas.hamming_distance(&init_gas);
    assert_eq!(bit_errors, 0);

    DemoRecord {
        domain_id: "automata",
        rule_id: "VC107",
        rust_module: "vericore::automata",
        scenario: "32x32 2D HPP lattice-gas droplet evolved 40 steps forward and 40 steps backward + 300 K Landauer bit-erasure audit".into(),
        naive_behavior: format!(
            "Irreversible 10-cell Rule 30 has {} state collisions ({:.3} bits erased/step, >= {:.2e} J/step Landauer heat; prior state lost)",
            irr.in_degree_collisions, irr.bits_erased_per_step, irr.landauer_min_joules_per_step
        ),
        verified_guard: format!(
            "HPP entropy rises {s_init:.2} -> {s_mid:.2} bits ({mid_diff} cells moved), step_backward x40 recovers initial state with {bit_errors} bit errors ({:.1} J Landauer bound)",
            rev_hpp.landauer_min_joules_per_step
        ),
        guarded: true,
    }
}

fn demo_circuit() -> DemoRecord {
    // Pair of 3-qubit Toffoli (CCX) gates: [CCX(0, 1, 2), CCX(0, 1, 2)]
    let raw = [Gate::Ccx(0, 1, 2), Gate::Ccx(0, 1, 2)];
    const CLIFFORD_T_GATES_PER_CCX: usize = 15;
    let naive_unrolled_1q2q_gates = raw.len() * CLIFFORD_T_GATES_PER_CCX;
    assert_eq!(naive_unrolled_1q2q_gates, 30);

    let optimized = cancel_self_inverse_pass(&raw);
    let eq_all_256 = circuits_truth_table_equivalent(&raw, &optimized, 8);
    assert!(optimized.is_empty() && eq_all_256);

    DemoRecord {
        domain_id: "circuit",
        rule_id: "VC108",
        rust_module: "vericore::circuit",
        scenario: "Adjacent 3-qubit Toffoli pair [CCX(0,1,2), CCX(0,1,2)] transpiled across an 8-qubit register (256 basis states)".into(),
        naive_behavior: format!(
            "Unrolling 3q gates before inverse cancellation expands 2 CCX gates into {naive_unrolled_1q2q_gates} 1q/2q Clifford+T gates"
        ),
        verified_guard: format!(
            "cancel_self_inverse_pass in init_stage reduces circuit to {} gates before 3q unrolling (256/256 8-qubit basis states equivalent = {eq_all_256})",
            optimized.len()
        ),
        guarded: true,
    }
}

type DemoBuilder = fn() -> DemoRecord;

/// Run live side-by-side Naive-vs-VeriCore demonstrations for one resolved domain or all 8 domains.
#[must_use]
pub fn run_demos(domain_id: Option<&str>) -> Vec<DemoRecord> {
    let builders: [(&str, DemoBuilder); 8] = [
        ("crypto", demo_crypto),
        ("gpu-alloc", demo_gpu_alloc),
        ("virtio", demo_virtio),
        ("prob", demo_prob),
        ("storage", demo_storage),
        ("sql", demo_sql),
        ("automata", demo_automata),
        ("circuit", demo_circuit),
    ];

    let mut out = Vec::new();
    for (id, run_fn) in builders {
        if domain_id.is_none_or(|target| target == id) {
            out.push(run_fn());
        }
    }
    out
}

/// Render live `vericore demo` comparisons in scannable side-by-side table or JSON format.
#[must_use]
pub fn render_demos(records: &[DemoRecord], format: TableOrJson) -> String {
    match format {
        TableOrJson::Table => {
            let mut out = String::new();
            let _ = writeln!(
                out,
                "VERICORE LIVE SIDE-BY-SIDE DEMO (NAIVE BEHAVIOR VS. VERIFIED GUARD)"
            );
            let _ = writeln!(out, "{}", "=".repeat(96));
            for rec in records {
                let status = if rec.guarded { "GUARDED" } else { "FAILED" };
                let _ = writeln!(
                    out,
                    "[{}] {:<10} ({}) | {}",
                    rec.rule_id, rec.domain_id, rec.rust_module, status
                );
                let _ = writeln!(out, "  Input    : {}", rec.scenario);
                let _ = writeln!(out, "  Naive    : {}", rec.naive_behavior);
                let _ = writeln!(out, "  VeriCore : {}", rec.verified_guard);
                let _ = writeln!(out, "{}", "-".repeat(96));
            }
            let guarded_count = records.iter().filter(|r| r.guarded).count();
            let _ = writeln!(
                out,
                "SUMMARY: {}/{} live Naive-vs-VeriCore demonstrations verified",
                guarded_count,
                records.len()
            );
            out
        }
        TableOrJson::Json => {
            let mut out = String::from("[\n");
            for (idx, rec) in records.iter().enumerate() {
                let comma = if idx + 1 < records.len() { "," } else { "" };
                let _ = writeln!(
                    out,
                    "  {{\n    \"domain\": \"{}\",\n    \"ruleId\": \"{}\",\n    \"rustModule\": \"{}\",\n    \"status\": \"{}\",\n    \"scenario\": \"{}\",\n    \"naiveBehavior\": \"{}\",\n    \"verifiedGuard\": \"{}\"\n  }}{comma}",
                    json_escape(rec.domain_id),
                    json_escape(rec.rule_id),
                    json_escape(rec.rust_module),
                    if rec.guarded { "GUARDED" } else { "FAILED" },
                    json_escape(&rec.scenario),
                    json_escape(&rec.naive_behavior),
                    json_escape(&rec.verified_guard),
                );
            }
            out.push_str("]\n");
            out
        }
    }
}
