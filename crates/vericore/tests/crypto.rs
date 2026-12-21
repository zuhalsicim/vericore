// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

use vericore::crypto::{
    barrett_reduce, ct_cswap_u64, ct_eq_slice, ct_is_all_zero_slice, ct_select_u64,
    montgomery_reduce, FIELD_MODULUS,
};

#[test]
fn umbrella_crypto_constant_time_and_mlkem_reductions() {
    assert_eq!(ct_is_all_zero_slice(&[0u8; 64]), 1);
    assert_eq!(ct_is_all_zero_slice(&[0u8, 0, 0, 1]), 0);
    assert_eq!(ct_eq_slice(b"ml-kem-768", b"ml-kem-768"), 1);
    assert_eq!(ct_eq_slice(b"ml-kem-768", b"ml-kem-512"), 0);
    assert_eq!(ct_select_u64(0x1111_2222, 0x3333_4444, 0), 0x1111_2222);
    assert_eq!(ct_select_u64(0x1111_2222, 0x3333_4444, 1), 0x3333_4444);

    let (a, b) = ct_cswap_u64(10, 20, 1);
    assert_eq!((a, b), (20, 10));

    for x in [i16::MIN, -32_000, -3329, -1, 0, 1, 3329, 32_000, i16::MAX] {
        let r = i32::from(barrett_reduce(x));
        let q = i32::from(FIELD_MODULUS);
        assert_eq!((i32::from(x) - r).rem_euclid(q), 0);
        assert!(r.abs() <= q / 2 + 1);
    }

    let m = i64::from(montgomery_reduce(1_234_567));
    let q = i64::from(FIELD_MODULUS);
    assert_eq!((m * 65_536 - 1_234_567).rem_euclid(q), 0);
}
