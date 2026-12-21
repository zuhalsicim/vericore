// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

use vericore::cps::{
    check_whitney_jamming_margin, parse_gram_matrix, verify_psd_ldlt, LdltOutcome, QRat,
    ShieldSpec, Wrench,
};

#[test]
fn umbrella_cps_exact_ldlt_refutation_and_whitney_peg_safety_shield() {
    let false_psd = parse_gram_matrix("1, 1; 1, 999999/1000000").expect("parse false psd");
    assert!(matches!(
        verify_psd_ldlt(&false_psd).expect("ldlt"),
        LdltOutcome::Refuted { pivot_index: 1, .. }
    ));

    let true_psd = parse_gram_matrix("4, 2; 2, 5").expect("parse true psd");
    assert!(matches!(
        verify_psd_ldlt(&true_psd).expect("ldlt"),
        LdltOutcome::Certified { .. }
    ));

    let safe = check_whitney_jamming_margin(
        QRat::parse("1/5").unwrap(),
        QRat::from_int(10),
        QRat::from_int(5),
        QRat::from_int(2),
        QRat::from_int(6),
    )
    .expect("whitney");
    assert!(safe.no_jamming);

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
    let unsafe_wrench = Wrench {
        fx: QRat::from_int(18),
        fz: QRat::from_int(3),
        m_theta: QRat::from_int(45),
    };
    assert!(!spec.is_safe_wrench(unsafe_wrench).unwrap());
    let projected = spec.project_shield(unsafe_wrench).expect("project");
    assert!(spec.is_safe_wrench(projected).unwrap());
}
