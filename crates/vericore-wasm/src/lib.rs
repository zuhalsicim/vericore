// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

//! Memory-safe, zero-dependency WebAssembly and C11/C++20 FFI kernel for `vericore`.
//!
//! Exposes an integer-only byte-stream FFI backed by `Mutex<Vec<u8>>` input and output
//! buffers plus scalar fast-path guards so browser and native runtimes can invoke all ten
//! Lean 4.36.0 verified Rust engines without raw pointer arithmetic or external crates.

pub mod domains;
pub mod ffi;
pub mod json;
pub mod rpc;

pub use ffi::{
    vericore_ffi_barrett_reduce, vericore_ffi_ct_is_all_zero_u64, vericore_ffi_invoke,
    vericore_ffi_mmio_contains_access, vericore_ffi_push_input_byte, vericore_ffi_read_output_byte,
    vericore_ffi_reset_input, vericore_ffi_sql_not_in_rewrite_sound,
    vericore_ffi_whitney_no_jamming_i64, vericore_wasm_invoke, vericore_wasm_push_input_byte,
    vericore_wasm_read_output_byte, vericore_wasm_reset_input,
};
pub use rpc::invoke_command;
