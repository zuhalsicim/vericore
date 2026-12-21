// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

use crate::elementary::{step_elementary, BitRow};

/// Snapshot of causal perturbation spread at a single discrete time step.
#[derive(Clone, Debug, PartialEq)]
pub struct PerturbationSample {
    pub step: usize,
    pub hamming_divergence: usize,
    pub left_extent: usize,
    pub right_extent: usize,
    pub left_speed: f64,
    pub right_speed: f64,
}

/// Empirical causal light-cone report for a 1-bit flip at `(t = 0, x = origin_cell)`.
#[derive(Clone, Debug, PartialEq)]
pub struct PerturbationConeReport {
    pub rule: u8,
    pub num_cells: usize,
    pub steps: usize,
    pub origin_cell: usize,
    pub max_left_speed: f64,
    pub max_right_speed: f64,
    pub final_left_speed: f64,
    pub final_right_speed: f64,
    pub final_hamming_divergence: usize,
    pub light_cone_violations: usize,
    pub samples: Vec<PerturbationSample>,
}

/// Flip one cell at `origin_cell`, evolve both trajectories for `steps`, and verify causal
/// light-cone speed `c <= 1`.
#[must_use]
pub fn perturbation_cone(
    rule: u8,
    initial: &BitRow,
    origin_cell: usize,
    steps: usize,
    sample_stride: usize,
) -> PerturbationConeReport {
    let n = initial.num_cells();
    assert!(origin_cell < n, "origin_cell out of bounds");
    assert!(
        n > 2 * steps,
        "ring size ({n}) must exceed 2 * steps ({})",
        2 * steps
    );
    assert!(sample_stride >= 1, "sample_stride must be at least 1");

    let mut ref_curr = initial.clone();
    let mut ref_next = BitRow::zeros(n);
    let mut pert_curr = initial.clone();
    pert_curr.flip(origin_cell);
    let mut pert_next = BitRow::zeros(n);

    let half_ring = n / 2;
    let mut max_left_speed = 0.0_f64;
    let mut max_right_speed = 0.0_f64;
    let mut final_left_speed = 0.0_f64;
    let mut final_right_speed = 0.0_f64;
    let mut final_hamming = 1usize;
    let mut violations = 0usize;
    let mut samples = Vec::new();

    for step in 1..=steps {
        step_elementary(rule, &ref_curr, &mut ref_next);
        step_elementary(rule, &pert_curr, &mut pert_next);
        std::mem::swap(&mut ref_curr, &mut ref_next);
        std::mem::swap(&mut pert_curr, &mut pert_next);

        let mut hamming = 0usize;
        let mut left_extent = 0usize;
        let mut right_extent = 0usize;

        for (word_idx, (&rw, &pw)) in ref_curr.words().iter().zip(pert_curr.words()).enumerate() {
            let mut diff = rw ^ pw;
            hamming += diff.count_ones() as usize;
            while diff != 0 {
                let bit_offset = diff.trailing_zeros() as usize;
                let cell_idx = word_idx * 64 + bit_offset;
                let clockwise = (cell_idx + n - origin_cell) % n;
                if clockwise <= half_ring {
                    right_extent = right_extent.max(clockwise);
                    if clockwise > step {
                        violations += 1;
                    }
                } else {
                    let counter_clockwise = n - clockwise;
                    left_extent = left_extent.max(counter_clockwise);
                    if counter_clockwise > step {
                        violations += 1;
                    }
                }
                diff &= diff - 1;
            }
        }

        let left_speed = left_extent as f64 / step as f64;
        let right_speed = right_extent as f64 / step as f64;
        max_left_speed = max_left_speed.max(left_speed);
        max_right_speed = max_right_speed.max(right_speed);
        final_left_speed = left_speed;
        final_right_speed = right_speed;
        final_hamming = hamming;

        if step == 1 || step.is_multiple_of(sample_stride) || step == steps {
            samples.push(PerturbationSample {
                step,
                hamming_divergence: hamming,
                left_extent,
                right_extent,
                left_speed,
                right_speed,
            });
        }
    }

    PerturbationConeReport {
        rule,
        num_cells: n,
        steps,
        origin_cell,
        max_left_speed,
        max_right_speed,
        final_left_speed,
        final_right_speed,
        final_hamming_divergence: final_hamming,
        light_cone_violations: violations,
        samples,
    }
}
