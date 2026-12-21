// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

use vericore::prob::{
    frechet_conjunction, frechet_disjunction, propagate, Constraint, Interval, Model, ProbInterval,
    PropagationOutcome, Rational,
};

#[test]
fn umbrella_prob_frechet_bounds_and_contradiction_detection() {
    let p_a = ProbInterval::new(Rational::parse("0.85").unwrap(), Rational::ONE).unwrap();
    let p_b = ProbInterval::new(Rational::parse("0.80").unwrap(), Rational::ONE).unwrap();
    let conj = frechet_conjunction(p_a, p_b).unwrap();
    let disj = frechet_disjunction(p_a, p_b).unwrap();
    assert_eq!(conj.lo(), Rational::parse("0.65").unwrap());
    assert_eq!(disj.lo(), Rational::parse("0.85").unwrap());

    let mut model = Model::new("contradictory_joint_slo");
    let a = model.add_node("service_a", "auth");
    let b = model.add_node("service_b", "storage");
    let ab = model.add_node("joint_ab", "gateway");

    let p90 = Interval::point(Rational::parse("9/10").unwrap());
    let le_half = Interval::new(Rational::ZERO, Rational::parse("1/2").unwrap());
    model.add_constraint(Constraint::Prior {
        module: "auth".into(),
        node: a,
        bounds: p90,
    });
    model.add_constraint(Constraint::Prior {
        module: "storage".into(),
        node: b,
        bounds: p90,
    });
    model.add_constraint(Constraint::Prior {
        module: "gateway".into(),
        node: ab,
        bounds: le_half,
    });
    model.add_constraint(Constraint::And {
        module: "gateway".into(),
        a,
        b,
        ab,
    });

    assert!(
        matches!(
            propagate(&model, 16).expect("propagate"),
            PropagationOutcome::Inconsistent { .. }
        ),
        "P(A)=0.9, P(B)=0.9, P(A and B)<=0.5 violates Frechet lower bound 0.8"
    );
}
