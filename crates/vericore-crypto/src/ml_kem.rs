// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Portable ML-KEM (`q = 3329`) Barrett and Montgomery modular reduction primitives
//! mirroring `celabshq/libcrux` (`libcrux-ml-kem/src/vector/portable/arithmetic.rs`)
//! and `LibcruxVerify.MlKemArithmetic`.

pub const FIELD_MODULUS: i16 = 3329;
pub const BARRETT_SHIFT: i32 = 26;
pub const BARRETT_R: i32 = 1 << BARRETT_SHIFT;
pub const BARRETT_MULTIPLIER: i32 = 20159;
pub const MONTGOMERY_SHIFT: u8 = 16;
pub const MONTGOMERY_R: i32 = 1 << MONTGOMERY_SHIFT;
pub const MONTGOMERY_R_INV_MOD_Q: i32 = 169;
pub const INVERSE_OF_MODULUS_MOD_MONTGOMERY_R: u32 = 62209;

/// Wrapping two's-complement ML-KEM Barrett reduction valid across all 65,536 `i16` inputs.
///
/// Maps every `value: i16` into `[-1664, 1664]` with `result == value (mod 3329)`.
#[must_use]
pub const fn barrett_reduce(value: i16) -> i16 {
    let t = (value as i32 * BARRETT_MULTIPLIER) + (BARRETT_R >> 1);
    let quotient = (t >> BARRETT_SHIFT) as i16;
    value.wrapping_sub(quotient.wrapping_mul(FIELD_MODULUS))
}

/// Checked `i16` ML-KEM Barrett reduction mirroring upstream `barrett_reduce_element`.
///
/// Succeeds without `i16` multiplication overflow iff `|value| <= 31625`
/// (upstream precondition requires `|value| <= 28296`).
#[must_use]
pub fn barrett_reduce_checked(value: i16) -> Option<i16> {
    let t = i32::from(value)
        .checked_mul(BARRETT_MULTIPLIER)?
        .checked_add(BARRETT_R >> 1)?;
    let quotient = (t >> BARRETT_SHIFT) as i16;
    let q_times_mod = quotient.checked_mul(FIELD_MODULUS)?;
    value.checked_sub(q_times_mod)
}

/// ML-KEM 32-bit Montgomery reduction mapping `value` to `r` such that
/// `r * 2^16 == value (mod 3329)` and `|r| <= 4992` for `|value| <= 3328 * 65536`.
#[must_use]
pub const fn montgomery_reduce(value: i32) -> i16 {
    let k = (value as i16 as i32) * (INVERSE_OF_MODULUS_MOD_MONTGOMERY_R as i32);
    let k_times_modulus = (k as i16 as i32) * (FIELD_MODULUS as i32);
    let c = (k_times_modulus >> MONTGOMERY_SHIFT) as i16;
    let value_high = (value >> MONTGOMERY_SHIFT) as i16;
    value_high.wrapping_sub(c)
}

/// Multiply field element `fe` by Montgomery-domain factor `fer` (`|fer| <= 1664`),
/// producing an output strictly inside `[-2496, 2496]`.
#[must_use]
pub const fn montgomery_multiply_fe_by_fer(fe: i16, fer: i16) -> i16 {
    let product = (fe as i32) * (fer as i32);
    montgomery_reduce(product)
}

/// Portable conditional subtraction of `3329`.
#[must_use]
pub const fn cond_subtract_3329_portable(x: i16) -> i16 {
    if x >= FIELD_MODULUS {
        x - FIELD_MODULUS
    } else {
        x
    }
}

/// Branchless arithmetic-shift mask conditional subtraction of `3329`.
#[must_use]
pub const fn cond_subtract_3329_branchless(x: i16) -> i16 {
    let d = x.wrapping_sub(FIELD_MODULUS);
    let sign_mask = d >> 15;
    d.wrapping_add(sign_mask & FIELD_MODULUS)
}

/// Branchless canonicalization mapping `a in [-3328, 3328]` to `a + 3329` when `a < 0`,
/// yielding `[0, 3328]` whenever `a in [-3328, 3328]`.
#[must_use]
pub const fn to_unsigned_field_modulus(a: i16) -> i16 {
    let sign_mask = a >> 15;
    a.wrapping_add(sign_mask & FIELD_MODULUS)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exhaustive_barrett_reduce_all_65536_i16() {
        let mut min_out = i16::MAX;
        let mut max_out = i16::MIN;
        let mut checked_count = 0usize;
        let mut i16_overflow_count = 0usize;

        for x in i16::MIN..=i16::MAX {
            let t = i32::from(x)
                .checked_mul(BARRETT_MULTIPLIER)
                .and_then(|p| p.checked_add(BARRETT_R >> 1))
                .expect("intermediate i32 product must never overflow");
            assert!((-627_016_704..=694_105_385).contains(&t));

            let q = (t >> BARRETT_SHIFT) as i16;
            assert!((-10..=10).contains(&q));

            let checked = barrett_reduce_checked(x);
            assert_eq!(
                checked.is_some(),
                (-31625..=31625).contains(&x),
                "exact checked i16 boundary mismatch at x={x}"
            );

            let res = barrett_reduce(x);
            if let Some(c_val) = checked {
                checked_count += 1;
                assert_eq!(c_val, res);
            } else {
                i16_overflow_count += 1;
            }

            assert!(
                (-1664..=1664).contains(&res),
                "barrett_reduce output out of [-1664, 1664] at x={x}: {res}"
            );
            assert_eq!(
                i32::from(res).rem_euclid(3329),
                i32::from(x).rem_euclid(3329),
                "barrett_reduce congruence failed at x={x}"
            );

            let canonical = to_unsigned_field_modulus(res);
            assert!((0..=3328).contains(&canonical));
            assert_eq!(i32::from(canonical), i32::from(x).rem_euclid(3329));

            min_out = min_out.min(res);
            max_out = max_out.max(res);
        }

        assert_eq!(checked_count + i16_overflow_count, 65_536);
        assert_eq!(checked_count, 63_251);
        assert_eq!(i16_overflow_count, 2_285);
        assert_eq!(min_out, -1664);
        assert_eq!(max_out, 1664);
    }

    #[test]
    fn exhaustive_to_unsigned_and_cond_subtract_all_65536_i16() {
        for x in i16::MIN..=i16::MAX {
            if (-3328..=3328).contains(&x) {
                let u = to_unsigned_field_modulus(x);
                assert!((0..=3328).contains(&u));
                assert_eq!(i32::from(u), i32::from(x).rem_euclid(3329));
            }
            let branchless = cond_subtract_3329_branchless(x);
            if x >= -29439 {
                assert_eq!(branchless, cond_subtract_3329_portable(x));
            }
            if (0..=6657).contains(&x) {
                assert!((0..=3328).contains(&branchless));
                assert_eq!(
                    i32::from(branchless).rem_euclid(3329),
                    i32::from(x).rem_euclid(3329)
                );
            }
        }
    }

    #[test]
    fn montgomery_reduce_and_multiply_exhaustive_slices() {
        assert_eq!(montgomery_reduce(-3328 * 65536 + 29439), -4992);
        assert_eq!(montgomery_reduce(3327 * 65536 + 32768), 4992);

        let critical_fers: [i16; 11] =
            [-1664, -1663, -1353, -1000, -1, 0, 1, 169, 1353, 1663, 1664];
        for &fer in &critical_fers {
            for fe in i16::MIN..=i16::MAX {
                let res = montgomery_multiply_fe_by_fer(fe, fer);
                assert!((-2496..=2496).contains(&res));
                assert_eq!(
                    (i64::from(res) * i64::from(MONTGOMERY_R)).rem_euclid(3329),
                    (i64::from(fe) * i64::from(fer)).rem_euclid(3329)
                );
                let canonical = to_unsigned_field_modulus(res);
                assert!((0..=3328).contains(&canonical));
                assert_eq!(
                    i64::from(canonical),
                    (i64::from(fe) * i64::from(fer) * i64::from(MONTGOMERY_R_INV_MOD_Q))
                        .rem_euclid(3329)
                );
            }
        }
    }
}
