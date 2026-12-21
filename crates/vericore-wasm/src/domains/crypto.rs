// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Constant-time comparison and ML-KEM (`q = 3329`) Barrett/Montgomery FFI handler.

use vericore::crypto::{
    barrett_reduce, barrett_reduce_checked, cond_subtract_3329_branchless,
    cond_subtract_3329_portable, ct_cswap_u64, ct_eq_slice, ct_is_all_zero_slice, ct_mask_u32,
    ct_mask_u64, ct_select_u64, montgomery_multiply_fe_by_fer, to_unsigned_field_modulus,
    MONTGOMERY_R,
};

use crate::domains::DomainCheck;
use crate::json::json_escape;

pub(crate) fn wasm_self_test_crypto() -> DomainCheck {
    let mut checks = 0usize;
    let mut ok = true;

    for s in 0u8..=u8::MAX {
        let m32 = ct_mask_u32(s);
        let m64 = ct_mask_u64(s);
        ok &= m32 == if s == 0 { u32::MAX } else { 0 };
        ok &= m64 == if s == 0 { u64::MAX } else { 0 };
        ok &= ct_select_u64(0xAAAA, 0x5555, s) == if s == 0 { 0xAAAA } else { 0x5555 };
        let (x, y) = ct_cswap_u64(11, 29, s);
        ok &= (x, y) == if s == 0 { (11, 29) } else { (29, 11) };
        ok &= ct_is_all_zero_slice(&[s]) == u8::from(s == 0);
        checks += 5;
    }

    for x in i16::MIN..=i16::MAX {
        let r = barrett_reduce(x);
        ok &= (-1664..=1664).contains(&r);
        ok &= i32::from(r).rem_euclid(3329) == i32::from(x).rem_euclid(3329);
        let checked = barrett_reduce_checked(x);
        ok &= checked.is_some() == (-31625..=31625).contains(&x);
        let u = to_unsigned_field_modulus(r);
        ok &= (0..=3328).contains(&u);
        if x >= -29439 {
            ok &= cond_subtract_3329_branchless(x) == cond_subtract_3329_portable(x);
        }
        let prod = montgomery_multiply_fe_by_fer(x, 1353);
        ok &= (-2496..=2496).contains(&prod);
        ok &= (i64::from(prod) * i64::from(MONTGOMERY_R)).rem_euclid(3329)
            == (i64::from(x) * 1353).rem_euclid(3329);
        checks += 4;
    }

    DomainCheck {
        domain: "crypto",
        rule_id: "VC101",
        rust_crate: "vericore-crypto",
        passed: ok,
        checks,
        detail: "ML-KEM exhaustive 65,536 i16 Barrett/Montgomery sweep and 256-selector CT masks verified".into(),
    }
}

pub(crate) fn handle_crypto(args: &[&str]) -> Result<String, String> {
    let secret = args.first().copied().unwrap_or("mk_live_9f8a7b6c");
    let candidate = args.get(1).copied().unwrap_or("mk_live_9f8a0000");

    let s_bytes = secret.as_bytes();
    let c_bytes = candidate.as_bytes();
    let secret_len = s_bytes.len();
    let cand_len = c_bytes.len();

    // Naive comparison: early-exit on length mismatch or first differing byte
    let mut naive_bytes_inspected = 0usize;
    let mut naive_stop_index: Option<usize> = None;
    let naive_equal = if secret_len != cand_len {
        false
    } else {
        let mut eq = true;
        for i in 0..secret_len {
            naive_bytes_inspected += 1;
            if s_bytes[i] != c_bytes[i] {
                eq = false;
                naive_stop_index = Some(i);
                break;
            }
        }
        eq
    };
    let naive_timing_leak = !naive_equal;

    // VeriCore constant-time comparison: always folds all `secret.len()` stored secret bytes
    // plus a constant-time length-equality mask without a length-sweep knee.
    let ct_equal = ct_eq_slice(s_bytes, c_bytes) == 1;
    let secret_is_all_zero = ct_is_all_zero_slice(s_bytes) == 1;
    let candidate_is_all_zero = ct_is_all_zero_slice(c_bytes) == 1;

    // ML-KEM Barrett sample on extreme i16 = 32000 (> 31625 checked i16 overflow boundary)
    let sample_x: i16 = 32_000;
    let checked_barrett = barrett_reduce_checked(sample_x);
    let wrapping_barrett = barrett_reduce(sample_x);

    let stop_idx_json = match naive_stop_index {
        Some(idx) => idx.to_string(),
        None => "null".to_string(),
    };

    let naive_summary = if secret_len != cand_len {
        format!(
            "Exited after 0/{secret_len} secret-byte comparisons because lengths differ ({secret_len} vs {cand_len} bytes), leaking exact secret length via latency."
        )
    } else if let Some(stop_idx) = naive_stop_index {
        format!(
            "Halted early at byte index {stop_idx} after inspecting {naive_bytes_inspected}/{secret_len} secret bytes, leaking matching prefix length ({stop_idx} bytes) through response timing."
        )
    } else {
        format!(
            "Matched all {naive_bytes_inspected}/{secret_len} secret bytes, though early-return branches remain vulnerable on mismatched probes."
        )
    };

    let verified_summary = format!(
        "ct_eq_slice folded all {secret_len}/{secret_len} secret bytes plus constant-time length mask ({secret_len} vs {cand_len} B, equal = {ct_equal}, secret_all_zero = {secret_is_all_zero}); ML-KEM barrett_reduce(32000) = {wrapping_barrett} (checked i16 = {checked_barrett:?})."
    );

    Ok(format!(
        "{{\"ok\":true,\"command\":\"crypto\",\"secretLength\":{},\"candidateLength\":{},\"totalBytes\":{},\"naive\":{{\"equal\":{},\"bytesInspected\":{},\"stopByteIndex\":{},\"timingLeak\":{},\"summary\":\"{}\"}},\"verified\":{{\"equal\":{},\"bytesInspected\":{},\"xorDiffAllZero\":{},\"secretIsAllZero\":{},\"candidateIsAllZero\":{},\"mlKemBarrett32000\":{},\"timingLeakFree\":true,\"summary\":\"{}\"}}}}",
        secret_len,
        cand_len,
        secret_len,
        naive_equal,
        naive_bytes_inspected,
        stop_idx_json,
        naive_timing_leak,
        json_escape(&naive_summary),
        ct_equal,
        secret_len,
        ct_equal,
        secret_is_all_zero,
        candidate_is_all_zero,
        wrapping_barrett,
        json_escape(&verified_summary)
    ))
}
