//! Live side-by-side "Naive / Unverified Behavior vs. VeriCore Verified Guard"
//! demonstrations across all 10 verified domains (`vericore demo`) plus the
//! 5-stage cross-domain pipeline (`vericore demo pipeline`).

use std::fmt::Write as _;

use vericore_automata::{
    audit_elementary_ring_landauer, audit_margolus_4x4_landauer, canonicalize_grid_prog,
    gas_coarse_entropy, sha256_hex, D4Op, GridStep, HppGas, MargolusRule, DEFAULT_TEMPERATURE_K,
    RULE_30,
};
use vericore_circuit::{cancel_self_inverse_pass, circuits_truth_table_equivalent, Gate};
use vericore_cps::{
    check_whitney_jamming_margin, parse_gram_matrix, verify_pd_ldlt, verify_psd_ldlt, LdltOutcome,
    QRat, ShieldSpec, Wrench,
};
use vericore_crypto::{barrett_reduce, barrett_reduce_checked, ct_is_all_zero_slice};
use vericore_gpu_alloc::{checked_align_up, is_on_same_page, ResourceKind, SubAllocator};
use vericore_ifc::{
    standard_mcp_policy, validate_archive_entry_path, ArchivePathError, Cap, CapSet, ConfLabel,
    DeniedReason, Event, HumanResponse, MonitorState, ToolCall, Verdict,
};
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
use vericore_virtio::{
    walk_descriptor_chain, ChainError, CheckedMmioRegion, DescFlags, Descriptor, DmaRegion,
};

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

/// One stage in the multi-domain verification pipeline (`vericore demo pipeline`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PipelineStageRecord {
    pub stage: usize,
    pub domain_id: &'static str,
    pub rule_id: &'static str,
    pub check_summary: String,
    pub stage_sha256: String,
    pub passed: bool,
}

/// Complete multi-stage pipeline execution report (`IFC -> SQL RLS -> CPS LDLT -> VirtIO MMIO -> SHA-256 Merkle`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PipelineDemoReport {
    pub stages: Vec<PipelineStageRecord>,
    pub merkle_root_sha256: String,
    pub all_passed: bool,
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

    // VeriCore overflow-safe DMA/MMIO containment and fuel-bounded cycle detector
    let region = DmaRegion::new(region_base, 0x80_0000, region_size, false).expect("dma");
    let mmio = CheckedMmioRegion::new(0x1000, 256, false).expect("mmio");
    let guarded_dma_ok = region.contains_slice(attack_addr, attack_len);
    let guarded_mmio_ok = mmio.contains_access(u64::MAX - 3, 8, false);
    let guarded_walk = walk_descriptor_chain(&cyclic_ring, 0);
    assert!(!guarded_dma_ok && !guarded_mmio_ok);
    assert_eq!(guarded_walk, Err(ChainError::CycleDetected));

    DemoRecord {
        domain_id: "virtio",
        rule_id: "VC103",
        rust_module: "vericore::virtio",
        scenario: "Guest DMA/MMIO request near u64::MAX (addr = u64::MAX - 15, len = 64) and cyclic descriptor ring (0 -> 1 -> 0)".into(),
        naive_behavior: format!(
            "Wrapping addr + len = {naive_wrapped_end} <= 0x{region_end:x} accepts OOB DMA/MMIO (accept = {naive_dma_ok}); unguarded walker spins {naive_hops}+ hops"
        ),
        verified_guard: format!(
            "DmaRegion::contains_slice = {guarded_dma_ok}, CheckedMmioRegion::contains_access = {guarded_mmio_ok}; walk_descriptor_chain = {guarded_walk:?}"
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

    // D4 algebraic canonicalization collapses [Rot90 x 4] to Id (0 MDL cost)
    let canon = canonicalize_grid_prog(&[GridStep::Spatial(D4Op::Rot90); 4]);
    assert_eq!((canon.spatial, canon.mdl_cost()), (D4Op::Id, 0));

    DemoRecord {
        domain_id: "automata",
        rule_id: "VC107",
        rust_module: "vericore::automata",
        scenario: "32x32 2D HPP lattice-gas time reversal (40 steps), 300 K Landauer bit-erasure audit, and D4 2D grid canonicalization".into(),
        naive_behavior: format!(
            "Irreversible 10-cell Rule 30 has {} state collisions ({:.3} bits erased/step, >= {:.2e} J/step Landauer heat); unpruned grid search keeps 4-step Rot90^4",
            irr.in_degree_collisions, irr.bits_erased_per_step, irr.landauer_min_joules_per_step
        ),
        verified_guard: format!(
            "HPP entropy rises {s_init:.2} -> {s_mid:.2} bits ({mid_diff} cells moved), step_backward x40 recovers {bit_errors} bit errors; canonicalize_grid_prog collapses Rot90^4 -> {:?}",
            canon.spatial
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

fn demo_ifc() -> DemoRecord {
    let policy = standard_mcp_policy();
    let root_caps = CapSet::of_slice(&[Cap::ReadRepo, Cap::OpenIssue]);

    // Naive gateway checks root session label (Public) without merging returning child taint,
    // and checks archive entry_path ("sub/link") without resolving symlink target ("../../etc/passwd").
    let naive_parent_taint = ConfLabel::Public;
    let naive_exfil_allowed = naive_parent_taint.flows_to(ConfLabel::Public);
    let naive_entry_has_dotdot = "sub/link".contains("..");
    assert!(naive_exfil_allowed && !naive_entry_has_dotdot);

    // VeriCore MonitorState attenuates child caps, merges Secret taint on return, blocks Public sink even on Approve,
    // and validate_archive_entry_path rejects escaping symlink targets.
    let mut mon = MonitorState::init(0, ConfLabel::Public, false, root_caps);
    let _ = mon.step(
        &policy,
        &Event::SpawnChild {
            parent_id: 0,
            child_id: 1,
            attenuated_caps: CapSet::of_slice(&[Cap::ReadRepo, Cap::NetworkExec]),
        },
        HumanResponse::NoApproval,
    );
    assert!(!mon.session(1).unwrap().caps.has_cap(Cap::NetworkExec));
    let _ = mon.step(
        &policy,
        &Event::ToolCall {
            session_id: 1,
            call: ToolCall::new("vault", "read_token", "secrets/api_key"),
        },
        HumanResponse::NoApproval,
    );
    let _ = mon.step(
        &policy,
        &Event::ReturnChild { child_id: 1 },
        HumanResponse::NoApproval,
    );
    let exfil_verdict = mon.step(
        &policy,
        &Event::ToolCall {
            session_id: 0,
            call: ToolCall::new("github", "open_issue", "public/leak"),
        },
        HumanResponse::Approve,
    );
    let symlink_check = validate_archive_entry_path("sub/link", Some("../../etc/passwd"));
    assert_eq!(
        exfil_verdict,
        Verdict::Denied(DeniedReason::LatticeViolation)
    );
    assert_eq!(
        symlink_check,
        Err(ArchivePathError::SymlinkTargetEscapesRoot)
    );

    DemoRecord {
        domain_id: "ifc",
        rule_id: "VC109",
        rust_module: "vericore::ifc",
        scenario: "Subagent reads vault/secrets/api_key, returns to parent, parent calls github/open_issue with HumanResponse::Approve + archive symlink sub/link -> ../../etc/passwd".into(),
        naive_behavior: format!(
            "Unmerged parent label stays {naive_parent_taint} (exfil allowed = {naive_exfil_allowed}); entry-only path check sees '..' = {naive_entry_has_dotdot} (root escape missed)"
        ),
        verified_guard: format!(
            "ReturnChild merges parent taint to Secret, step -> {exfil_verdict:?} (even on Approve); validate_archive_entry_path -> {symlink_check:?}"
        ),
        guarded: true,
    }
}

fn demo_cps() -> DemoRecord {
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

type DemoBuilder = fn() -> DemoRecord;

/// Run live side-by-side Naive-vs-VeriCore demonstrations for one resolved domain or all 10 domains.
#[must_use]
pub fn run_demos(domain_id: Option<&str>) -> Vec<DemoRecord> {
    let builders: [(&str, DemoBuilder); 10] = [
        ("crypto", demo_crypto),
        ("gpu-alloc", demo_gpu_alloc),
        ("virtio", demo_virtio),
        ("prob", demo_prob),
        ("storage", demo_storage),
        ("sql", demo_sql),
        ("automata", demo_automata),
        ("circuit", demo_circuit),
        ("ifc", demo_ifc),
        ("cps", demo_cps),
    ];

    let mut out = Vec::new();
    for (id, run_fn) in builders {
        if domain_id.is_none_or(|target| target == id) {
            out.push(run_fn());
        }
    }
    out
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

/// Render `vericore demo pipeline` in scannable table or JSON format.
#[must_use]
pub fn render_pipeline_demo(report: &PipelineDemoReport, format: TableOrJson) -> String {
    match format {
        TableOrJson::Table => {
            let mut out = String::new();
            let _ = writeln!(
                out,
                "VERICORE 5-STAGE VERIFICATION PIPELINE (IFC -> SQL RLS -> CPS LDLT -> VIRTIO MMIO -> SHA-256)"
            );
            let _ = writeln!(out, "{}", "=".repeat(96));
            for st in &report.stages {
                let status = if st.passed { "PASS" } else { "FAIL" };
                let _ = writeln!(
                    out,
                    "Stage {} [{}] {:<9} | {} | sha256: {}",
                    st.stage,
                    st.rule_id,
                    st.domain_id,
                    status,
                    &st.stage_sha256[..16]
                );
                let _ = writeln!(out, "  Detail : {}", st.check_summary);
                let _ = writeln!(out, "{}", "-".repeat(96));
            }
            let passed_count = report.stages.iter().filter(|s| s.passed).count();
            let _ = writeln!(
                out,
                "PIPELINE SUMMARY: {}/{} stages PASS | Merkle SHA-256: {}",
                passed_count,
                report.stages.len(),
                report.merkle_root_sha256
            );
            out
        }
        TableOrJson::Json => {
            let mut out = String::new();
            let _ = writeln!(out, "{{");
            let _ = writeln!(out, "  \"pipeline\": \"ifc->sql->cps->virtio->sha256\",");
            let _ = writeln!(
                out,
                "  \"status\": \"{}\",",
                if report.all_passed { "PASS" } else { "FAIL" }
            );
            let _ = writeln!(
                out,
                "  \"merkleRootSha256\": \"{}\",",
                report.merkle_root_sha256
            );
            out.push_str("  \"stages\": [\n");
            for (idx, st) in report.stages.iter().enumerate() {
                let comma = if idx + 1 < report.stages.len() {
                    ","
                } else {
                    ""
                };
                let _ = writeln!(
                    out,
                    "    {{ \"stage\": {}, \"domain\": \"{}\", \"ruleId\": \"{}\", \"status\": \"{}\", \"sha256\": \"{}\", \"detail\": \"{}\" }}{comma}",
                    st.stage,
                    json_escape(st.domain_id),
                    json_escape(st.rule_id),
                    if st.passed { "PASS" } else { "FAIL" },
                    st.stage_sha256,
                    json_escape(&st.check_summary),
                );
            }
            out.push_str("  ]\n}\n");
            out
        }
    }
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
