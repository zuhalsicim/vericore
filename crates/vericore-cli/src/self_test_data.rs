// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Deterministic differential self-tests for `prob` and `sql` domains.

use std::time::Instant;

use vericore_prob::{
    check_joint_consistency, frechet_complement, frechet_conditional, frechet_conjunction,
    frechet_disjunction, Constraint, Interval, Model, ProbInterval, PropagationOutcome, Rational,
};
use vericore_sql::{
    check_not_in_to_not_exists_soundness, enforce_rls_conjunction, is_distinct_from, not3, sql_in,
    sql_not_exists, sql_not_in, TenantRow, Val3,
};

use crate::self_test::SelfTestResult;

pub(crate) fn self_test_prob() -> SelfTestResult {
    let start = Instant::now();
    let mut seed = 0x2026_1219_CAFE_BABEu64;
    let mut checks = 0usize;

    for _ in 0..128 {
        let mut weights = [0i128; 4];
        let mut total = 0i128;
        for w in &mut weights {
            seed = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = seed;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            *w = i128::from(((z ^ (z >> 31)) % 83) + 1);
            total += *w;
        }

        let p_a = Rational::new(weights[1] + weights[3], total).expect("p_a");
        let p_b = Rational::new(weights[2] + weights[3], total).expect("p_b");
        let p_ab = Rational::new(weights[3], total).expect("p_ab");
        let p_aob = Rational::new(weights[1] + weights[2] + weights[3], total).expect("p_aob");
        let p_na = Rational::new(weights[0] + weights[2], total).expect("p_na");
        let p_b_given_a = p_ab.checked_div(p_a).expect("p_b_given_a");

        let iv_a = ProbInterval::point(p_a).expect("iv_a");
        let iv_b = ProbInterval::point(p_b).expect("iv_b");
        let iv_cond = ProbInterval::point(p_b_given_a).expect("iv_cond");

        assert!(frechet_conjunction(iv_a, iv_b)
            .expect("conj")
            .contains(p_ab));
        assert!(frechet_disjunction(iv_a, iv_b)
            .expect("disj")
            .contains(p_aob));
        assert!(frechet_complement(iv_a).expect("comp").contains(p_na));
        assert!(frechet_conditional(iv_a, iv_cond)
            .expect("cond")
            .contains(p_ab));
        checks += 4;
    }

    let mut bad = Model::new("contradiction");
    let a = bad.add_node("A", "m1");
    let b = bad.add_node("B", "m1");
    let ab = bad.add_node("AB", "m2");
    bad.add_constraint(Constraint::Prior {
        module: "m1".into(),
        node: a,
        bounds: Interval::new(Rational::parse("0.85").expect("0.85"), Rational::ONE),
    });
    bad.add_constraint(Constraint::Prior {
        module: "m1".into(),
        node: b,
        bounds: Interval::new(Rational::parse("0.85").expect("0.85"), Rational::ONE),
    });
    bad.add_constraint(Constraint::Prior {
        module: "m2".into(),
        node: ab,
        bounds: Interval::new(Rational::ZERO, Rational::parse("0.60").expect("0.60")),
    });
    bad.add_constraint(Constraint::And {
        module: "m2".into(),
        a,
        b,
        ab,
    });
    assert!(matches!(
        check_joint_consistency(&bad).expect("propagate"),
        PropagationOutcome::Inconsistent { .. }
    ));
    checks += 1;

    SelfTestResult {
        domain_id: "prob",
        rule_id: "VC104",
        rust_crate: "vericore-prob",
        passed: true,
        checks_executed: checks,
        duration_us: start.elapsed().as_micros(),
        detail: "128 exact i128 rational joint distributions and modular Frechet contradiction witness verified".into(),
    }
}

pub(crate) fn self_test_sql() -> SelfTestResult {
    let start = Instant::now();
    let mut checks = 0usize;

    assert!(!check_not_in_to_not_exists_soundness(false, true));
    assert!(check_not_in_to_not_exists_soundness(true, true));
    assert_eq!(sql_not_in(Some(1), &[Some(2), None]), Val3::Unknown);
    assert_eq!(sql_not_exists(Some(1), &[Some(2), None]), Val3::True);
    assert!(!is_distinct_from(None, None) && is_distinct_from(Some(1), None));
    checks += 5;

    let vals = [Some(0), Some(1), Some(2)];
    for &a in &vals {
        for &b in &vals {
            for &c in &vals {
                let table = [a, b, c];
                for &x in &vals {
                    assert_eq!(sql_not_in(x, &table), not3(sql_in(x, &table)));
                    assert_eq!(
                        sql_not_in(x, &table).where_passes(),
                        sql_not_exists(x, &table).where_passes()
                    );
                    checks += 2;
                }
            }
        }
    }

    let rows = [
        TenantRow {
            row_id: 1,
            tenant_id: 7,
            payload: 10,
        },
        TenantRow {
            row_id: 2,
            tenant_id: 8,
            payload: 20,
        },
    ];
    for v in Val3::ALL {
        let kept = enforce_rls_conjunction(7, &rows, |_| v);
        assert!(kept.iter().all(|r| r.tenant_id == 7));
        checks += 1;
    }

    SelfTestResult {
        domain_id: "sql",
        rule_id: "VC106",
        rust_crate: "vericore-sql",
        passed: true,
        checks_executed: checks,
        duration_us: start.elapsed().as_micros(),
        detail: "Kleene 3VL nullable counterexample, exhaustive NOT NULL equivalence, and RLS non-interference verified".into(),
    }
}
