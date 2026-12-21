// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Side-by-side Naive-vs-VeriCore demonstrations for formal and security domains
//! (`prob`, `sql`, `circuit`, `ifc`).

use vericore_circuit::{cancel_self_inverse_pass, circuits_truth_table_equivalent, Gate};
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

use super::DemoRecord;

pub(super) fn demo_prob() -> DemoRecord {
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

pub(super) fn demo_sql() -> DemoRecord {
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

pub(super) fn demo_circuit() -> DemoRecord {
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

pub(super) fn demo_ifc() -> DemoRecord {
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
