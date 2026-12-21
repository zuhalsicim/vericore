// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

//! 64-cells-per-`u64` SWAR elementary cellular automata, time-reversible second-order
//! and 2D Margolus HPP lattice-gas automata, Landauer erasure energy bounds, compositional
//! 2D grid synthesis pruning (`CompositionalGridSynth`), and zero-dependency FIPS 180-4
//! SHA-256 (`Finitum`).

pub mod elementary;
pub mod grid;
pub mod hpp;
mod hpp_swar;
mod light_cone;
pub mod reversible;
pub mod sha256;
pub mod synth;
pub mod thermodynamics;

pub use elementary::{
    eval_elementary_minterms, eval_rule_30_word, perturbation_cone, rule30_center_column,
    step_elementary, step_elementary_scalar, BitRow, PerturbationConeReport, PerturbationSample,
    RULE_110, RULE_150, RULE_184, RULE_30, RULE_90,
};
pub use reversible::{
    HppGas, MargolusRule, SecondOrderAutomaton, CRITTERS_FORWARD_LUT, CRITTERS_INVERSE_LUT,
    HPP_MARGOLUS_CCW_LUT, HPP_MARGOLUS_LUT,
};
pub use sha256::{sha256_bytes, sha256_hex};
pub use synth::{
    canonicalize_grid_prog, eval_grid_steps, observational_signature, palette_bound,
    prune_grid_candidates, raw_mdl_cost, shape_compatible, CanonicalGridProg, ColorOp, D4Op, Grid,
    GridStep, SynthPruneReport,
};
pub use thermodynamics::{
    audit_elementary_ring_landauer, audit_finite_state_map, audit_margolus_4x4_landauer,
    audit_second_order_ring_landauer, binary_entropy_bits, binomial_u64, bitrow_coarse_entropy,
    coarse_entropy_from_counts, gas_coarse_entropy, landauer_erasure_bound_joules,
    landauer_joules_per_bit, loschmidt_1d_experiment, loschmidt_chamber_experiment,
    step_elementary_ring_u64, CoarseEntropyMetrics, EntropyTrajectoryPoint, LandauerAuditReport,
    Loschmidt1DReport, LoschmidtChamberReport, BOLTZMANN_CONSTANT_J_PER_K, DEFAULT_TEMPERATURE_K,
};
