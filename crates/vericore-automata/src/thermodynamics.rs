// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Finitary statistical mechanics: coarse-grained Boltzmann/Shannon entropy,
//! constructive Loschmidt reversal experiments, and Landauer erasure energy bounds.

use crate::elementary::{eval_elementary_minterms, BitRow};
use crate::reversible::{HppGas, MargolusRule, SecondOrderAutomaton};

/// Exact SI 2019 defining value of the Boltzmann constant (`k_B`) in Joules per Kelvin.
pub const BOLTZMANN_CONSTANT_J_PER_K: f64 = 1.380_649e-23;

/// Standard reference temperature (`300 K`) for Landauer heat dissipation accounting.
pub const DEFAULT_TEMPERATURE_K: f64 = 300.0;

/// Minimum thermodynamic heat (`k_B * T * ln(2)`, in Joules) dissipated per irreversibly erased bit.
#[inline]
#[must_use]
pub fn landauer_joules_per_bit(temperature_k: f64) -> f64 {
    BOLTZMANN_CONSTANT_J_PER_K * temperature_k * std::f64::consts::LN_2
}

/// Minimum Landauer thermodynamic energy bound (`bits_erased * k_B * T * ln(2)`, in Joules)
/// for erasing `bits_erased >= 0` bits at `temperature_k >= 0` Kelvin.
#[inline]
#[must_use]
pub fn landauer_erasure_bound_joules(bits_erased: f64, temperature_k: f64) -> f64 {
    bits_erased.max(0.0) * landauer_joules_per_bit(temperature_k.max(0.0))
}

/// Binary Shannon entropy `h_2(p)` in bits, with `h_2(0) = h_2(1) = 0`.
#[inline]
#[must_use]
pub fn binary_entropy_bits(probability: f64) -> f64 {
    if probability <= 0.0 || probability >= 1.0 {
        return 0.0;
    }
    let q = 1.0 - probability;
    -(probability * probability.log2() + q * q.log2())
}

/// Exact integer binomial coefficient `C(n, k)` for `0 <= n <= 64`.
#[must_use]
pub fn binomial_u64(n: usize, k: usize) -> u64 {
    assert!(n <= 64, "binomial_u64 requires n <= 64, got {n}");
    if k > n {
        return 0;
    }
    let sym_k = k.min(n - k);
    let mut acc = 1u128;
    for idx in 0..sym_k {
        acc = (acc * ((n - idx) as u128)) / ((idx + 1) as u128);
    }
    u64::try_from(acc).expect("binomial(n <= 64, k) fits in u64")
}

/// Coarse-grained entropy summary across a partition of macrocells.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CoarseEntropyMetrics {
    pub num_macrocells: usize,
    pub sites_per_macrocell: usize,
    pub shannon_bits_per_macrocell: f64,
    pub shannon_bits_per_site: f64,
    pub boltzmann_bits_per_macrocell: f64,
    pub total_coarse_shannon_bits: f64,
    pub total_coarse_boltzmann_bits: f64,
}

#[must_use]
pub fn coarse_entropy_from_counts(
    counts: &[usize],
    sites_per_macrocell: usize,
) -> CoarseEntropyMetrics {
    assert!(!counts.is_empty(), "counts must be non-empty");
    assert!((1..=64).contains(&sites_per_macrocell));

    let b_f64 = sites_per_macrocell as f64;
    let m_f64 = counts.len() as f64;
    let mut sum_shannon_macro = 0.0_f64;
    let mut sum_boltzmann_macro = 0.0_f64;

    for &count in counts {
        assert!(count <= sites_per_macrocell);
        let p = count as f64 / b_f64;
        sum_shannon_macro += b_f64 * binary_entropy_bits(p);
        let multiplicity = binomial_u64(sites_per_macrocell, count);
        sum_boltzmann_macro += (multiplicity as f64).log2();
    }

    let shannon_bits_per_macrocell = sum_shannon_macro / m_f64;
    CoarseEntropyMetrics {
        num_macrocells: counts.len(),
        sites_per_macrocell,
        shannon_bits_per_macrocell,
        shannon_bits_per_site: shannon_bits_per_macrocell / b_f64,
        boltzmann_bits_per_macrocell: sum_boltzmann_macro / m_f64,
        total_coarse_shannon_bits: sum_shannon_macro,
        total_coarse_boltzmann_bits: sum_boltzmann_macro,
    }
}

#[must_use]
pub fn gas_coarse_entropy(gas: &HppGas, block_w: usize, block_h: usize) -> CoarseEntropyMetrics {
    let counts = gas.macrocell_particle_counts(block_w, block_h);
    coarse_entropy_from_counts(&counts, block_w * block_h)
}

#[must_use]
pub fn bitrow_coarse_entropy(row: &BitRow, block_sites: usize) -> CoarseEntropyMetrics {
    assert!(block_sites > 0 && block_sites <= 64 && row.num_cells().is_multiple_of(block_sites));
    if block_sites == 64 {
        let counts: Vec<usize> = row
            .words()
            .iter()
            .copied()
            .map(|w| w.count_ones() as usize)
            .collect();
        return coarse_entropy_from_counts(&counts, 64);
    }

    let num_blocks = row.num_cells() / block_sites;
    let mut counts = vec![0usize; num_blocks];
    for idx in 0..row.num_cells() {
        if row.get(idx) {
            counts[idx / block_sites] += 1;
        }
    }
    coarse_entropy_from_counts(&counts, block_sites)
}

/// Single-step diagnostic point along a reversible macroscopic expansion trajectory.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct EntropyTrajectoryPoint {
    pub step: usize,
    pub shannon_bits_per_macrocell: f64,
    pub boltzmann_bits_per_macrocell: f64,
    pub left_chamber_particles: usize,
    pub right_chamber_particles: usize,
    pub total_particles: usize,
    pub micro_information_lost_bits: f64,
}

/// Outcome of the 2D Margolus lattice-gas Loschmidt reversal experiment.
#[derive(Clone, Debug, PartialEq)]
pub struct LoschmidtChamberReport {
    pub width: usize,
    pub height: usize,
    pub forward_steps: usize,
    pub total_particles: usize,
    pub initial_shannon_bits_per_macrocell: f64,
    pub equilibrium_shannon_bits_per_macrocell: f64,
    pub micro_information_lost_bits: f64,
    pub unperturbed_reversal_hamming_error: usize,
    pub perturbed_reversal_hamming_divergence: usize,
    pub trajectory: Vec<EntropyTrajectoryPoint>,
}

#[must_use]
pub fn loschmidt_chamber_experiment(
    width: usize,
    height: usize,
    forward_steps: usize,
    sample_stride: usize,
    seed: u64,
) -> LoschmidtChamberReport {
    assert!(width >= 16 && width.is_multiple_of(8) && height >= 8 && height.is_multiple_of(8));
    assert!(sample_stride >= 1);

    let (block_w, block_h) = (8, 8);
    let initial = HppGas::chamber_expansion(width, height, seed);
    let total_particles = initial.total_particles();
    let init_entropy = gas_coarse_entropy(&initial, block_w, block_h);

    let mut gas = initial.clone();
    let mut trajectory = Vec::new();
    let mut micro_lost_bits = 0.0_f64;

    for step in 1..=forward_steps {
        let prev_snapshot = if step.is_multiple_of(sample_stride) || step == forward_steps {
            Some(gas.clone())
        } else {
            None
        };

        gas.step_forward();
        assert_eq!(gas.total_particles(), total_particles);

        if let Some(prev_state) = prev_snapshot {
            let mut probe = gas.clone();
            probe.step_backward();
            let step_err = probe.hamming_distance(&prev_state) as f64;
            micro_lost_bits = micro_lost_bits.max(step_err);

            let ent = gas_coarse_entropy(&gas, block_w, block_h);
            let right_p = gas.region_particles((width / 2)..width, 0..height);
            let left_p = total_particles - right_p;
            trajectory.push(EntropyTrajectoryPoint {
                step,
                shannon_bits_per_macrocell: ent.shannon_bits_per_macrocell,
                boltzmann_bits_per_macrocell: ent.boltzmann_bits_per_macrocell,
                left_chamber_particles: left_p,
                right_chamber_particles: right_p,
                total_particles,
                micro_information_lost_bits: step_err,
            });
        }
    }

    let eq_entropy = gas_coarse_entropy(&gas, block_w, block_h);

    let mut unperturbed = gas.clone();
    unperturbed.evolve_backward(forward_steps);
    let unperturbed_err = unperturbed.hamming_distance(&initial);

    let mut perturbed = gas;
    perturbed.flip(width / 2, height / 2);
    perturbed.evolve_backward(forward_steps);
    let perturbed_div = perturbed.hamming_distance(&initial);

    LoschmidtChamberReport {
        width,
        height,
        forward_steps,
        total_particles,
        initial_shannon_bits_per_macrocell: init_entropy.shannon_bits_per_macrocell,
        equilibrium_shannon_bits_per_macrocell: eq_entropy.shannon_bits_per_macrocell,
        micro_information_lost_bits: micro_lost_bits,
        unperturbed_reversal_hamming_error: unperturbed_err,
        perturbed_reversal_hamming_divergence: perturbed_div,
        trajectory,
    }
}

/// Sensitivity report for 1D second-order reversible chaotic evolution.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Loschmidt1DReport {
    pub rule: u8,
    pub num_cells: usize,
    pub forward_steps: usize,
    pub initial_shannon_bits_per_macrocell: f64,
    pub chaotic_shannon_bits_per_macrocell: f64,
    pub unperturbed_reversal_hamming_error: usize,
    pub perturbed_reversal_hamming_divergence: usize,
}

#[must_use]
pub fn loschmidt_1d_experiment(
    rule: u8,
    num_cells: usize,
    forward_steps: usize,
) -> Loschmidt1DReport {
    assert!(num_cells >= 64 && num_cells.is_multiple_of(64));
    assert!(forward_steps >= 1);

    let initial = SecondOrderAutomaton::new(
        rule,
        BitRow::structured_low_entropy(num_cells),
        BitRow::zeros(num_cells),
    );
    let init_ent = bitrow_coarse_entropy(initial.curr(), 64);

    let mut evolved = initial.clone();
    evolved.evolve_forward(forward_steps);
    let chaotic_ent = bitrow_coarse_entropy(evolved.curr(), 64);

    let mut unperturbed = evolved.clone();
    unperturbed.evolve_backward(forward_steps);
    let unperturbed_err = unperturbed.phase_space_hamming_distance(&initial);

    let mut perturbed = evolved;
    perturbed.curr_mut().flip(0);
    perturbed.evolve_backward(forward_steps);
    let perturbed_div = perturbed.phase_space_hamming_distance(&initial);

    Loschmidt1DReport {
        rule,
        num_cells,
        forward_steps,
        initial_shannon_bits_per_macrocell: init_ent.shannon_bits_per_macrocell,
        chaotic_shannon_bits_per_macrocell: chaotic_ent.shannon_bits_per_macrocell,
        unperturbed_reversal_hamming_error: unperturbed_err,
        perturbed_reversal_hamming_divergence: perturbed_div,
    }
}

/// Exact state-space collision and Landauer bit-erasure audit over a finite `2^K`-state system.
#[derive(Clone, Debug, PartialEq)]
pub struct LandauerAuditReport {
    pub system_name: String,
    pub state_bits: usize,
    pub total_states: usize,
    pub image_states: usize,
    pub in_degree_collisions: usize,
    pub max_in_degree: usize,
    pub is_bijective: bool,
    pub bits_erased_per_step: f64,
    pub temperature_k: f64,
    pub landauer_min_joules_per_step: f64,
}

#[must_use]
pub fn audit_finite_state_map<F>(
    system_name: &str,
    state_bits: usize,
    temperature_k: f64,
    mut step_fn: F,
) -> LandauerAuditReport
where
    F: FnMut(usize) -> usize,
{
    assert!((1..=20).contains(&state_bits));
    let total_states = 1usize << state_bits;
    let mut in_degree = vec![0u32; total_states];

    for state in 0..total_states {
        let next = step_fn(state);
        assert!(next < total_states);
        in_degree[next] += 1;
    }

    let mut image_states = 0usize;
    let mut max_in_degree = 0usize;
    let mut weighted_preimage_log = 0.0_f64;

    for &deg in &in_degree {
        if deg > 0 {
            image_states += 1;
            let d = deg as usize;
            max_in_degree = max_in_degree.max(d);
            if d > 1 {
                let d_f64 = d as f64;
                weighted_preimage_log += d_f64 * d_f64.log2();
            }
        }
    }

    let in_degree_collisions = total_states - image_states;
    let is_bijective = in_degree_collisions == 0;
    let bits_erased = if is_bijective {
        0.0
    } else {
        weighted_preimage_log / (total_states as f64)
    };
    let joules = landauer_erasure_bound_joules(bits_erased, temperature_k);

    LandauerAuditReport {
        system_name: system_name.to_owned(),
        state_bits,
        total_states,
        image_states,
        in_degree_collisions,
        max_in_degree,
        is_bijective,
        bits_erased_per_step: bits_erased,
        temperature_k,
        landauer_min_joules_per_step: joules,
    }
}

#[inline]
#[must_use]
pub fn step_elementary_ring_u64(rule: u8, state: u64, n_cells: usize) -> u64 {
    let mask = (1u64 << n_cells) - 1;
    let c = state & mask;
    let left = ((c << 1) | ((c >> (n_cells - 1)) & 1)) & mask;
    let right = ((c >> 1) | ((c & 1) << (n_cells - 1))) & mask;
    eval_elementary_minterms(rule, left, c, right) & mask
}

#[must_use]
pub fn audit_elementary_ring_landauer(
    rule: u8,
    n_cells: usize,
    temperature_k: f64,
) -> LandauerAuditReport {
    assert!((3..=20).contains(&n_cells));
    audit_finite_state_map(
        &format!("Elementary Rule {rule} ({n_cells}-cell ring)"),
        n_cells,
        temperature_k,
        |state| {
            usize::try_from(step_elementary_ring_u64(rule, state as u64, n_cells))
                .expect("ring state fits in usize")
        },
    )
}

#[must_use]
pub fn audit_second_order_ring_landauer(
    rule: u8,
    n_cells: usize,
    temperature_k: f64,
) -> LandauerAuditReport {
    assert!((3..=10).contains(&n_cells));
    let mask = (1u64 << n_cells) - 1;
    audit_finite_state_map(
        &format!("Reversible Second-Order Rule {rule}R ({n_cells}-cell ring)"),
        2 * n_cells,
        temperature_k,
        |packed| {
            let p = packed as u64;
            let curr = p & mask;
            let prev = (p >> n_cells) & mask;
            let next = step_elementary_ring_u64(rule, curr, n_cells) ^ prev;
            usize::try_from(next | (curr << n_cells)).expect("phase state fits in usize")
        },
    )
}

#[must_use]
pub fn audit_margolus_4x4_landauer(rule: MargolusRule, temperature_k: f64) -> LandauerAuditReport {
    let label = match rule {
        MargolusRule::HppGas => "Reversible 2D Margolus HppGas (4x4 torus)",
        MargolusRule::Critters => "Reversible 2D Margolus Critters (4x4 torus)",
    };
    audit_finite_state_map(label, 16, temperature_k, |state| {
        let s16 = u16::try_from(state & 0xFFFF).unwrap_or(0);
        usize::from(HppGas::step_u16_torus4x4_fast(s16, rule))
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elementary::{RULE_110, RULE_30, RULE_90};

    #[test]
    fn landauer_bounds_separate_reversible_and_irreversible_dynamics() {
        assert!((landauer_erasure_bound_joules(1.0, 300.0) - 2.870_903e-21).abs() < 1e-25);

        let rev_30r = audit_second_order_ring_landauer(RULE_30, 6, DEFAULT_TEMPERATURE_K);
        assert!(rev_30r.is_bijective);
        assert_eq!(rev_30r.bits_erased_per_step, 0.0);
        assert_eq!(rev_30r.landauer_min_joules_per_step, 0.0);

        let rev_hpp = audit_margolus_4x4_landauer(MargolusRule::HppGas, DEFAULT_TEMPERATURE_K);
        assert!(rev_hpp.is_bijective);
        assert_eq!(rev_hpp.bits_erased_per_step, 0.0);

        let irr_30 = audit_elementary_ring_landauer(RULE_30, 12, DEFAULT_TEMPERATURE_K);
        assert!(!irr_30.is_bijective);
        assert!(irr_30.bits_erased_per_step > 0.0);
        assert!(irr_30.landauer_min_joules_per_step > 0.0);

        let irr_110 = audit_elementary_ring_landauer(RULE_110, 12, DEFAULT_TEMPERATURE_K);
        assert!(!irr_110.is_bijective);
        assert!(irr_110.bits_erased_per_step > 0.0);

        let irr_90 = audit_elementary_ring_landauer(RULE_90, 12, DEFAULT_TEMPERATURE_K);
        assert!((irr_90.bits_erased_per_step - 2.0).abs() < 1e-12);
    }

    #[test]
    fn loschmidt_reversal_recovers_zero_error_until_single_bit_defect() {
        let rep = loschmidt_chamber_experiment(64, 64, 16, 4, 0x2026_F191);
        assert_eq!(rep.micro_information_lost_bits, 0.0);
        assert_eq!(rep.unperturbed_reversal_hamming_error, 0);
        assert!(rep.perturbed_reversal_hamming_divergence > 10);
    }
}
