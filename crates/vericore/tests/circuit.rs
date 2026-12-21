// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

use vericore::circuit::{cancel_self_inverse_pass, circuits_truth_table_equivalent, Gate};

#[test]
fn umbrella_circuit_commuting_three_qubit_self_inverse_cancellation() {
    let raw = [
        Gate::Ccx(0, 1, 2),
        Gate::X(4),
        Gate::Cx(3, 5),
        Gate::Ccx(1, 0, 2),
    ];
    let optimized = cancel_self_inverse_pass(&raw);
    assert_eq!(optimized, vec![Gate::X(4), Gate::Cx(3, 5)]);
    assert!(circuits_truth_table_equivalent(&raw, &optimized, 6));
}
