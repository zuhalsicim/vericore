// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

//! Constant-time secret selection primitives and ML-KEM (`q = 3329`) modular
//! arithmetic mirroring the constructive Lean 4 `LibcruxVerify` specification.

pub mod ml_kem;
pub mod secrets;

pub use ml_kem::{
    barrett_reduce, barrett_reduce_checked, cond_subtract_3329_branchless,
    cond_subtract_3329_portable, montgomery_multiply_fe_by_fer, montgomery_reduce,
    to_unsigned_field_modulus, BARRETT_MULTIPLIER, BARRETT_R, BARRETT_SHIFT, FIELD_MODULUS,
    INVERSE_OF_MODULUS_MOD_MONTGOMERY_R, MONTGOMERY_R, MONTGOMERY_R_INV_MOD_Q, MONTGOMERY_SHIFT,
};
pub use secrets::{
    ct_cswap_u16, ct_cswap_u32, ct_cswap_u64, ct_cswap_u8, ct_eq_slice, ct_is_all_zero_slice,
    ct_is_all_zero_u16, ct_is_all_zero_u32, ct_is_all_zero_u64, ct_is_all_zero_u8, ct_mask_u32,
    ct_mask_u64, ct_select_u16, ct_select_u32, ct_select_u64, ct_select_u8, CtZeroElement,
};
