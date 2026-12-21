// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Pointer-free byte-buffer JSON RPC and scalar fast-path C11/C++20 and WebAssembly FFI exports.

use std::sync::Mutex;

use vericore::cps::{check_whitney_jamming_margin, QRat};
use vericore::crypto::{barrett_reduce, ct_is_all_zero_u64};
use vericore::sql::check_not_in_to_not_exists_soundness;
use vericore::virtio::CheckedMmioRegion;

use crate::json::error_json;
use crate::rpc::invoke_command;

static INPUT_BUFFER: Mutex<Vec<u8>> = Mutex::new(Vec::new());
static OUTPUT_BUFFER: Mutex<Vec<u8>> = Mutex::new(Vec::new());

/// Clear the WASM input byte buffer before pushing a new command payload.
#[inline(never)]
pub extern "C" fn vericore_wasm_reset_input() {
    let mut guard = INPUT_BUFFER
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    guard.clear();
}

/// Append one UTF-8 byte to the WASM input buffer.
#[inline(never)]
pub extern "C" fn vericore_wasm_push_input_byte(byte: u8) {
    let mut guard = INPUT_BUFFER
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    guard.push(byte);
}

/// Execute the queued UTF-8 command line protocol payload, store the UTF-8 JSON response
/// in the output buffer, and return the output byte length.
#[inline(never)]
pub extern "C" fn vericore_wasm_invoke() -> u32 {
    let raw_bytes = {
        let guard = INPUT_BUFFER
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        guard.clone()
    };

    let response = match std::str::from_utf8(&raw_bytes) {
        Ok(text) => invoke_command(text),
        Err(_) => error_json("invalid_utf8", "Input buffer is not valid UTF-8."),
    };

    let out_bytes = response.into_bytes();
    let len = u32::try_from(out_bytes.len()).unwrap_or(u32::MAX);

    let mut out_guard = OUTPUT_BUFFER
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    *out_guard = out_bytes;
    len
}

/// Read one UTF-8 byte at `idx` from the last WASM output buffer (returns `0` if out of bounds).
#[inline(never)]
pub extern "C" fn vericore_wasm_read_output_byte(idx: u32) -> u8 {
    let guard = OUTPUT_BUFFER
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let pos = usize::try_from(idx).unwrap_or(usize::MAX);
    guard.get(pos).copied().unwrap_or(0)
}

/// C11/C++20 byte-buffer FFI alias (`include/vericore.h`) clearing the input buffer.
#[inline(never)]
pub extern "C" fn vericore_ffi_reset_input() {
    vericore_wasm_reset_input();
}

/// C11/C++20 byte-buffer FFI alias (`include/vericore.h`) appending one UTF-8 input byte.
#[inline(never)]
pub extern "C" fn vericore_ffi_push_input_byte(byte: u8) {
    vericore_wasm_push_input_byte(byte);
}

/// C11/C++20 byte-buffer FFI alias (`include/vericore.h`) executing the queued command.
#[inline(never)]
pub extern "C" fn vericore_ffi_invoke() -> u32 {
    vericore_wasm_invoke()
}

/// C11/C++20 byte-buffer FFI alias (`include/vericore.h`) reading one UTF-8 output byte.
#[inline(never)]
pub extern "C" fn vericore_ffi_read_output_byte(idx: u32) -> u8 {
    vericore_wasm_read_output_byte(idx)
}

/// Pointer-free scalar C ABI fast path: constant-time 64-bit zero check (`1` iff `val == 0`).
#[inline(never)]
pub extern "C" fn vericore_ffi_ct_is_all_zero_u64(val: u64) -> u8 {
    ct_is_all_zero_u64(val)
}

/// Pointer-free scalar C ABI fast path: ML-KEM (`q = 3329`) Barrett reduction across all `i16`.
#[inline(never)]
pub extern "C" fn vericore_ffi_barrett_reduce(x: i16) -> i16 {
    barrett_reduce(x)
}

/// Pointer-free scalar C ABI fast path: subtraction-form MMIO BAR slice containment check (`1` iff valid).
#[inline(never)]
pub extern "C" fn vericore_ffi_mmio_contains_access(
    base_offset: u64,
    size: u64,
    writable: u8,
    offset: u64,
    access_len: u32,
    is_write: u8,
) -> u8 {
    let Some(region) = CheckedMmioRegion::new(base_offset, size, writable != 0) else {
        return 0;
    };
    u8::from(region.contains_access(offset, access_len, is_write != 0))
}

/// Pointer-free scalar C ABI fast path: SQL `NOT IN` to `NOT EXISTS` schema soundness check (`1` iff sound).
#[inline(never)]
pub extern "C" fn vericore_ffi_sql_not_in_rewrite_sound(
    subquery_not_null: u8,
    same_int_affinity: u8,
) -> u8 {
    u8::from(check_not_in_to_not_exists_soundness(
        subquery_not_null != 0,
        same_int_affinity != 0,
    ))
}

/// Pointer-free scalar C ABI fast path: exact rational Whitney peg-insertion no-jamming check.
/// Returns `1` when `|mu * (f1 - f2) + m_over_r| < f_z` (`f_z > 0`), `0` when jamming, or `-1` on invalid input.
#[inline(never)]
pub extern "C" fn vericore_ffi_whitney_no_jamming_i64(
    mu_num: i64,
    mu_den: i64,
    f1: i64,
    f2: i64,
    m_over_r_num: i64,
    m_over_r_den: i64,
    fz_num: i64,
    fz_den: i64,
) -> i32 {
    let (Ok(mu), Ok(m_r), Ok(fz)) = (
        QRat::new(i128::from(mu_num), i128::from(mu_den)),
        QRat::new(i128::from(m_over_r_num), i128::from(m_over_r_den)),
        QRat::new(i128::from(fz_num), i128::from(fz_den)),
    ) else {
        return -1;
    };
    match check_whitney_jamming_margin(
        mu,
        QRat::from_int(i128::from(f1)),
        QRat::from_int(i128::from(f2)),
        m_r,
        fz,
    ) {
        Ok(res) => i32::from(res.no_jamming),
        Err(_) => -1,
    }
}

#[allow(dead_code)]
struct FfiRoots {
    wasm_reset: extern "C" fn(),
    wasm_push: extern "C" fn(u8),
    wasm_invoke: extern "C" fn() -> u32,
    wasm_read: extern "C" fn(u32) -> u8,
    ffi_reset: extern "C" fn(),
    ffi_push: extern "C" fn(u8),
    ffi_invoke: extern "C" fn() -> u32,
    ffi_read: extern "C" fn(u32) -> u8,
    ct_zero_u64: extern "C" fn(u64) -> u8,
    barrett: extern "C" fn(i16) -> i16,
    mmio_access: extern "C" fn(u64, u64, u8, u64, u32, u8) -> u8,
    sql_not_in_sound: extern "C" fn(u8, u8) -> u8,
    whitney_no_jamming: extern "C" fn(i64, i64, i64, i64, i64, i64, i64, i64) -> i32,
}

#[used]
static WASM_FFI_ROOTS: FfiRoots = FfiRoots {
    wasm_reset: vericore_wasm_reset_input,
    wasm_push: vericore_wasm_push_input_byte,
    wasm_invoke: vericore_wasm_invoke,
    wasm_read: vericore_wasm_read_output_byte,
    ffi_reset: vericore_ffi_reset_input,
    ffi_push: vericore_ffi_push_input_byte,
    ffi_invoke: vericore_ffi_invoke,
    ffi_read: vericore_ffi_read_output_byte,
    ct_zero_u64: vericore_ffi_ct_is_all_zero_u64,
    barrett: vericore_ffi_barrett_reduce,
    mmio_access: vericore_ffi_mmio_contains_access,
    sql_not_in_sound: vericore_ffi_sql_not_in_rewrite_sound,
    whitney_no_jamming: vericore_ffi_whitney_no_jamming_i64,
};
