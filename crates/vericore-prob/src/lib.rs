#![forbid(unsafe_code)]

//! Exact 128-bit GCD-normalized rational arithmetic, Frechet-Boole probability
//! interval propagation, and modular joint probability consistency checking
//! mirroring `ProbConsistencyGuard`.

pub mod model;
pub mod propagator;
pub mod rational;

pub use model::{Constraint, Model, NodeId, NodeSpec};
pub use propagator::{
    check_joint_consistency, frechet_complement, frechet_conditional,
    frechet_conditional_posterior, frechet_conjunction, frechet_disjunction, propagate,
    propagate_f64, ConflictWitness, FloatInterval, FloatPropagationOutcome, PropagationOutcome,
    PropagationStep,
};
pub use rational::{ArithError, Interval, ProbInterval, Rational};
