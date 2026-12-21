// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

//! Exact 128-bit GCD-normalized rational arithmetic, Frechet-Boole probability
//! interval propagation, and modular joint probability consistency checking
//! mirroring `ProbConsistencyGuard`.

pub mod bounds;
pub mod float_diag;
pub mod frechet;
pub mod model;
pub mod propagator;
pub mod rational;
mod rules;

pub use bounds::{FloatInterval, Interval, ProbInterval};
pub use float_diag::{propagate_f64, FloatPropagationOutcome};
pub use frechet::{
    frechet_complement, frechet_conditional, frechet_conditional_posterior, frechet_conjunction,
    frechet_disjunction,
};
pub use model::{Constraint, Model, NodeId, NodeSpec};
pub use propagator::{
    check_joint_consistency, propagate, ConflictWitness, PropagationOutcome, PropagationStep,
};
pub use rational::{ArithError, Rational};
