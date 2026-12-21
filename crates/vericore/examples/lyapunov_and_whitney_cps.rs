// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

//! Focused cyber-physical verification example:
//! 1. Certifies a true 3x3 Sum-of-Squares Lyapunov Gram matrix via exact rational `L D L^T`.
//! 2. Refutes a floating-point false-PSD candidate (`[[1, 1], [1, 0.999999]]`) with an exact
//!    rational counterexample witness `x` satisfying `x^T G x < 0`.
//! 3. Projects an unsafe robotic peg-in-hole wrench onto Whitney's coupled 5-invariant
//!    no-jamming polytope and verifies projection idempotence.
//!
//! Run with: `cargo run -p vericore --example lyapunov_and_whitney_cps`

use vericore::cps::{
    check_whitney_jamming_margin, eval_quadratic_form, parse_gram_matrix, verify_pd_ldlt,
    verify_psd_ldlt, LdltOutcome, QRat, ShieldSpec, Wrench,
};

fn main() {
    // 1. Certify an exact 3x3 positive-definite Sum-of-Squares Lyapunov Gram matrix
    let valid_gram = parse_gram_matrix("4, 2, -2; 2, 5, 1; -2, 1, 6").expect("valid 3x3");
    match verify_pd_ldlt(&valid_gram).expect("pd check") {
        LdltOutcome::Certified {
            pivots,
            strictly_positive_definite,
            ..
        } => {
            assert!(strictly_positive_definite);
            println!("Certified 3x3 SOS Gram matrix: exact Schur pivots = {pivots:?}");
        }
        LdltOutcome::Refuted { .. } => panic!("expected 3x3 PD Gram matrix to certify"),
    }

    // 2. Refute an IEEE-754 SDP candidate whose -5e-7 min eigenvalue passes 1e-5 float tolerances
    let false_gram = parse_gram_matrix("1, 1; 1, 999999/1000000").expect("false psd 2x2");
    match verify_psd_ldlt(&false_gram).expect("psd check") {
        LdltOutcome::Refuted {
            pivot_index,
            pivot_value,
            witness,
            quadratic_form_value,
        } => {
            let exact_eval = eval_quadratic_form(&false_gram, &witness).expect("x^T G x");
            assert_eq!(exact_eval, quadratic_form_value);
            assert!(exact_eval.is_negative());
            println!(
                "Refuted float false-PSD matrix at pivot d_{pivot_index} = {pivot_value}: witness x = {witness:?}, x^T G x = {exact_eval}"
            );
        }
        LdltOutcome::Certified { .. } => panic!("expected false-PSD matrix to be refuted"),
    }

    // 3. Project an aggressive peg-insertion wrench onto Whitney's coupled no-jamming polytope
    let spec = ShieldSpec::new(
        QRat::parse("1/5").unwrap(),
        QRat::from_int(5),
        QRat::from_int(12),
        QRat::from_int(2),
        QRat::from_int(40),
        QRat::from_int(20),
        QRat::from_int(50),
    )
    .expect("valid shield spec");

    let candidate = Wrench {
        fx: QRat::from_int(18),
        fz: QRat::from_int(3),
        m_theta: QRat::from_int(45),
    };
    assert!(!spec.is_safe_wrench(candidate).unwrap());

    let projected = spec.project_shield(candidate).expect("project");
    assert!(spec.is_safe_wrench(projected).unwrap());
    assert_eq!(spec.project_shield(projected).unwrap(), projected);

    let jam = check_whitney_jamming_margin(
        spec.mu,
        QRat::from_int(10),
        QRat::from_int(5),
        QRat::from_int(1),
        projected.fz,
    )
    .expect("whitney margin");
    assert!(jam.no_jamming);
    println!(
        "Projected wrench (fx={}, fz={}, m_theta={}) satisfies all 5 shield invariants; Whitney margin = {}",
        projected.fx, projected.fz, projected.m_theta, jam.margin
    );
}
