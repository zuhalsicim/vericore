// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

use vericore::automata::{
    perturbation_cone, sha256_hex, step_elementary, step_elementary_scalar, BitRow, HppGas, RULE_30,
};

#[test]
fn umbrella_automata_swar_equivalence_light_cone_hpp_and_sha256() {
    let mut init = BitRow::zeros(256);
    init.set(128, true);

    let mut swar_out = BitRow::zeros(256);
    let mut scalar_out = BitRow::zeros(256);
    step_elementary(RULE_30, &init, &mut swar_out);
    step_elementary_scalar(RULE_30, &init, &mut scalar_out);
    assert_eq!(swar_out, scalar_out);

    let cone = perturbation_cone(RULE_30, &init, 128, 32, 8);
    assert_eq!(cone.light_cone_violations, 0);
    assert!(cone.max_left_speed <= 1.0);
    assert!(cone.max_right_speed <= 1.0);

    let initial_gas = HppGas::chamber_expansion(16, 16, 0x2026);
    let mut gas = initial_gas.clone();
    gas.evolve_forward(24);
    gas.evolve_backward(24);
    assert_eq!(gas.hamming_distance(&initial_gas), 0);

    assert_eq!(
        sha256_hex(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
}
