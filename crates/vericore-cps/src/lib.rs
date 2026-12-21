// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

//! Exact 128-bit rational division-only $L D L^T$ Sum-of-Squares (SOS) positive-semidefinite
//! and positive-definite Gram matrix verifier plus Whitney peg-insertion contact-jamming
//! margin and polytope projection safety shield mirroring `LyapunovLean4` and `CadPegSafety`.

pub mod ldlt;
pub mod qrat;
pub mod shield;

pub use ldlt::{
    eval_quadratic_form, parse_gram_matrix, verify_pd_ldlt, verify_psd_ldlt, LdltOutcome,
};
pub use qrat::{CpsError, QRat};
pub use shield::{check_whitney_jamming_margin, ShieldSpec, WhitneyJammingCheck, Wrench};
