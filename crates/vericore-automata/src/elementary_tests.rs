// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

use super::*;

#[test]
fn all_256_elementary_rules_match_scalar_oracle_aligned_and_unaligned() {
    for &length in &[16usize, 64, 73, 131] {
        let initial = BitRow::deterministic_chaotic(length, 0x2026_1201 ^ (length as u64));
        let mut swar_out = BitRow::zeros(length);
        let mut scalar_out = BitRow::zeros(length);

        for rule in 0..=u8::MAX {
            step_elementary(rule, &initial, &mut swar_out);
            step_elementary_scalar(rule, &initial, &mut scalar_out);
            assert_eq!(
                swar_out, scalar_out,
                "mismatch for rule={rule}, len={length}"
            );
        }
    }
}

#[test]
fn rule30_center_column_and_light_cone_c_le_1() {
    let expected = [1u8, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1];
    assert_eq!(rule30_center_column(expected.len()), expected);

    let bg = BitRow::deterministic_chaotic(1024, 0x517c_c1b7_2722_0a95);
    let rep = perturbation_cone(RULE_30, &bg, 512, 300, 100);
    assert_eq!(rep.light_cone_violations, 0);
    assert!(rep.max_left_speed <= 1.0 && rep.max_right_speed <= 1.0);
}

#[test]
fn rule30_64bit_periodic_boundary_wraps_bit63_and_bit0() {
    // Single 1 at bit 63: neighbors affected are cell 62 (right=63), cell 63 (center=63),
    // and cell 0 (left=63 via periodic wrap), all yielding 1 under Rule 30 (001->1, 010->1, 100->1).
    let row_msb = BitRow::from_u64_ring(1u64 << 63, 64);
    let mut out = BitRow::zeros(64);
    step_elementary(RULE_30, &row_msb, &mut out);
    assert_eq!(out.words()[0], (1u64 << 62) | (1u64 << 63) | 1u64);

    // Single 1 at bit 0: neighbors affected are cell 63 (right=0 via periodic wrap),
    // cell 0 (center=0), and cell 1 (left=0), all yielding 1 under Rule 30.
    let row_lsb = BitRow::from_u64_ring(1u64, 64);
    step_elementary(RULE_30, &row_lsb, &mut out);
    assert_eq!(out.words()[0], (1u64 << 63) | 1u64 | 2u64);
}
