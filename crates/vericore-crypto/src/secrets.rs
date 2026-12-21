// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Portable constant-time masks, selection, conditional swap, and zero-slice checks
//! mirroring `celabshq/libcrux` (`crates/utils/secrets/src/int.rs`, PR #1716) and
//! `LibcruxVerify.Secrets`.

use core::hint::black_box;

/// Constant-time 32-bit mask from an 8-bit selector.
/// Returns `0xFFFF_FFFF` when `selector == 0`, and `0` otherwise.
#[inline(never)]
#[must_use]
pub fn ct_mask_u32(selector: u8) -> u32 {
    let selector = black_box(selector);
    let is_non_zero = (!(u32::from(selector))).wrapping_add(1u32) >> 31;
    let is_non_zero = black_box(is_non_zero);
    is_non_zero.wrapping_sub(1)
}

/// Constant-time 64-bit mask from an 8-bit selector.
/// Returns `0xFFFF_FFFF_FFFF_FFFF` when `selector == 0`, and `0` otherwise.
#[inline(never)]
#[must_use]
pub fn ct_mask_u64(selector: u8) -> u64 {
    let selector = black_box(selector);
    let is_non_zero = (!(u64::from(selector))).wrapping_add(1u64) >> 63;
    let is_non_zero = black_box(is_non_zero);
    is_non_zero.wrapping_sub(1)
}

/// Constant-time selection for `u8`: returns `a` when `selector == 0`, else `b`.
#[must_use]
pub fn ct_select_u8(a: u8, b: u8, selector: u8) -> u8 {
    let mask = ct_mask_u32(selector) as u8;
    (mask & a) | (!mask & b)
}

/// Constant-time selection for `u16`: returns `a` when `selector == 0`, else `b`.
#[must_use]
pub fn ct_select_u16(a: u16, b: u16, selector: u8) -> u16 {
    let mask = ct_mask_u32(selector) as u16;
    (mask & a) | (!mask & b)
}

/// Constant-time selection for `u32`: returns `a` when `selector == 0`, else `b`.
#[must_use]
pub fn ct_select_u32(a: u32, b: u32, selector: u8) -> u32 {
    let mask = ct_mask_u32(selector);
    (mask & a) | (!mask & b)
}

/// Constant-time selection for `u64`: returns `a` when `selector == 0`, else `b`.
#[must_use]
pub fn ct_select_u64(a: u64, b: u64, selector: u8) -> u64 {
    let mask = ct_mask_u64(selector);
    (mask & a) | (!mask & b)
}

/// Constant-time conditional swap for `u8`: returns `(a, b)` when `selector == 0`, else `(b, a)`.
#[must_use]
pub fn ct_cswap_u8(a: u8, b: u8, selector: u8) -> (u8, u8) {
    let mask = ct_mask_u32(selector) as u8;
    let dummy = !mask & (a ^ b);
    (dummy ^ a, dummy ^ b)
}

/// Constant-time conditional swap for `u16`: returns `(a, b)` when `selector == 0`, else `(b, a)`.
#[must_use]
pub fn ct_cswap_u16(a: u16, b: u16, selector: u8) -> (u16, u16) {
    let mask = ct_mask_u32(selector) as u16;
    let dummy = !mask & (a ^ b);
    (dummy ^ a, dummy ^ b)
}

/// Constant-time conditional swap for `u32`: returns `(a, b)` when `selector == 0`, else `(b, a)`.
#[must_use]
pub fn ct_cswap_u32(a: u32, b: u32, selector: u8) -> (u32, u32) {
    let mask = ct_mask_u32(selector);
    let dummy = !mask & (a ^ b);
    (dummy ^ a, dummy ^ b)
}

/// Constant-time conditional swap for `u64`: returns `(a, b)` when `selector == 0`, else `(b, a)`.
#[must_use]
pub fn ct_cswap_u64(a: u64, b: u64, selector: u8) -> (u64, u64) {
    let mask = ct_mask_u64(selector);
    let dummy = !mask & (a ^ b);
    (dummy ^ a, dummy ^ b)
}

/// Constant-time zero check on `u32`: returns `1` iff `acc == 0`, and `0` otherwise.
#[inline(never)]
#[must_use]
pub fn ct_is_all_zero_u32(acc: u32) -> u8 {
    let acc = black_box(acc);
    let is_non_zero = (acc | acc.wrapping_neg()) >> 31;
    let is_non_zero = black_box(is_non_zero);
    (1u32 ^ is_non_zero) as u8
}

/// Constant-time zero check on `u64`: returns `1` iff `acc == 0`, and `0` otherwise.
#[inline(never)]
#[must_use]
pub fn ct_is_all_zero_u64(acc: u64) -> u8 {
    let acc = black_box(acc);
    let is_non_zero = (acc | acc.wrapping_neg()) >> 63;
    let is_non_zero = black_box(is_non_zero);
    (1u64 ^ is_non_zero) as u8
}

/// Constant-time zero check on `u8`: returns `1` iff `val == 0`, and `0` otherwise.
#[must_use]
pub fn ct_is_all_zero_u8(val: u8) -> u8 {
    ct_is_all_zero_u32(u32::from(val))
}

/// Constant-time zero check on `u16`: returns `1` iff `val == 0`, and `0` otherwise.
#[must_use]
pub fn ct_is_all_zero_u16(val: u16) -> u8 {
    ct_is_all_zero_u32(u32::from(val))
}

/// Scalar integer element supporting branchless bitwise-OR slice zero verification.
pub trait CtZeroElement: Copy {
    /// Fold a slice into `1` iff every element has zero bits, else `0`, without early exit.
    fn slice_is_all_zero(xs: &[Self]) -> u8;
}

impl CtZeroElement for u8 {
    fn slice_is_all_zero(xs: &[Self]) -> u8 {
        let mut acc = 0u8;
        for &x in xs {
            acc = black_box(acc | x);
        }
        ct_is_all_zero_u8(acc)
    }
}

impl CtZeroElement for u16 {
    fn slice_is_all_zero(xs: &[Self]) -> u8 {
        let mut acc = 0u16;
        for &x in xs {
            acc = black_box(acc | x);
        }
        ct_is_all_zero_u16(acc)
    }
}

impl CtZeroElement for u32 {
    fn slice_is_all_zero(xs: &[Self]) -> u8 {
        let mut acc = 0u32;
        for &x in xs {
            acc = black_box(acc | x);
        }
        ct_is_all_zero_u32(acc)
    }
}

impl CtZeroElement for u64 {
    fn slice_is_all_zero(xs: &[Self]) -> u8 {
        let mut acc = 0u64;
        for &x in xs {
            acc = black_box(acc | x);
        }
        ct_is_all_zero_u64(acc)
    }
}

impl CtZeroElement for i8 {
    fn slice_is_all_zero(xs: &[Self]) -> u8 {
        let mut acc = 0u8;
        for &x in xs {
            acc = black_box(acc | x.cast_unsigned());
        }
        ct_is_all_zero_u8(acc)
    }
}

impl CtZeroElement for i16 {
    fn slice_is_all_zero(xs: &[Self]) -> u8 {
        let mut acc = 0u16;
        for &x in xs {
            acc = black_box(acc | x.cast_unsigned());
        }
        ct_is_all_zero_u16(acc)
    }
}

impl CtZeroElement for i32 {
    fn slice_is_all_zero(xs: &[Self]) -> u8 {
        let mut acc = 0u32;
        for &x in xs {
            acc = black_box(acc | x.cast_unsigned());
        }
        ct_is_all_zero_u32(acc)
    }
}

impl CtZeroElement for i64 {
    fn slice_is_all_zero(xs: &[Self]) -> u8 {
        let mut acc = 0u64;
        for &x in xs {
            acc = black_box(acc | x.cast_unsigned());
        }
        ct_is_all_zero_u64(acc)
    }
}

/// Constant-time slice all-zero check returning `1` when every element in `xs` is `0`
/// (including empty slices), and `0` otherwise.
#[must_use]
pub fn ct_is_all_zero_slice<T: CtZeroElement>(xs: &[T]) -> u8 {
    T::slice_is_all_zero(xs)
}

/// Constant-time byte-slice equality check returning `1` iff `secret == candidate`, and `0` otherwise.
///
/// Iterates across all `secret.len()` bytes regardless of prefix mismatches or `candidate.len()`,
/// clamping `candidate` reads branchlessly and combining the byte-XOR fold with a constant-time
/// length-equality mask so padded zeros or length sweeps cannot collide or leak `secret.len()`.
#[must_use]
pub fn ct_eq_slice(secret: &[u8], candidate: &[u8]) -> u8 {
    let len_diff = (secret.len() ^ candidate.len()) as u64;
    let len_eq = ct_is_all_zero_u64(len_diff);
    let mut acc = 0u8;
    if let Some(last_cand_idx) = candidate.len().checked_sub(1) {
        for (i, &sb) in secret.iter().enumerate() {
            let idx = black_box(i).min(black_box(last_cand_idx));
            let cb = candidate[idx];
            acc = black_box(acc | (sb ^ cb));
        }
    } else {
        for &sb in secret {
            acc = black_box(acc | sb);
        }
    }
    ct_is_all_zero_u8(acc) & len_eq
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exhaustive_ct_masks_all_256_selectors() {
        for s in 0u8..=u8::MAX {
            let expected32 = if s == 0 { u32::MAX } else { 0 };
            let expected64 = if s == 0 { u64::MAX } else { 0 };
            assert_eq!(ct_mask_u32(s), expected32, "ct_mask_u32 failed at s={s}");
            assert_eq!(ct_mask_u64(s), expected64, "ct_mask_u64 failed at s={s}");
        }
    }

    #[test]
    fn ct_select_all_widths_and_boundaries() {
        let samples_u8 = [0u8, 1, 0x7f, 0x80, 0x81, 0xaa, 0xff];
        for &a in &samples_u8 {
            for &b in &samples_u8 {
                for s in 0u8..=u8::MAX {
                    let expected = if s == 0 { a } else { b };
                    assert_eq!(ct_select_u8(a, b, s), expected);
                }
            }
        }

        let samples_u16 = [0u16, 1, 0x7fff, 0x8000, 0x8001, 0x55aa, u16::MAX];
        for &a in &samples_u16 {
            for &b in &samples_u16 {
                for s in [0u8, 1, 2, 127, 128, 255] {
                    let expected = if s == 0 { a } else { b };
                    assert_eq!(ct_select_u16(a, b, s), expected);
                }
            }
        }

        let samples_u32 = [0u32, 1, 0x7fff_ffff, 0x8000_0000, 0x8000_0001, u32::MAX];
        for &a in &samples_u32 {
            for &b in &samples_u32 {
                for s in [0u8, 1, 2, 127, 128, 255] {
                    let expected = if s == 0 { a } else { b };
                    assert_eq!(ct_select_u32(a, b, s), expected);
                }
            }
        }

        let samples_u64 = [
            0u64,
            1,
            0x7fff_ffff_ffff_ffff,
            0x8000_0000_0000_0000,
            0x8000_0000_0000_0001,
            u64::MAX,
        ];
        for &a in &samples_u64 {
            for &b in &samples_u64 {
                for s in [0u8, 1, 2, 127, 128, 255] {
                    let expected = if s == 0 { a } else { b };
                    assert_eq!(ct_select_u64(a, b, s), expected);
                }
            }
        }
    }

    #[test]
    fn ct_cswap_involution_and_xor_invariant() {
        for s in 0u8..=u8::MAX {
            let (a8, b8) = (0x81u8, 0x3cu8);
            let (x8, y8) = ct_cswap_u8(a8, b8, s);
            assert_eq!((x8, y8), if s == 0 { (a8, b8) } else { (b8, a8) });
            assert_eq!(x8 ^ y8, a8 ^ b8);
            assert_eq!(ct_cswap_u8(x8, y8, s), (a8, b8));

            let (a16, b16) = (0x8001u16, 0x1234u16);
            let (x16, y16) = ct_cswap_u16(a16, b16, s);
            assert_eq!((x16, y16), if s == 0 { (a16, b16) } else { (b16, a16) });
            assert_eq!(x16 ^ y16, a16 ^ b16);
            assert_eq!(ct_cswap_u16(x16, y16, s), (a16, b16));

            let (a32, b32) = (0x8000_0001u32, 0xdead_beefu32);
            let (x32, y32) = ct_cswap_u32(a32, b32, s);
            assert_eq!((x32, y32), if s == 0 { (a32, b32) } else { (b32, a32) });
            assert_eq!(x32 ^ y32, a32 ^ b32);
            assert_eq!(ct_cswap_u32(x32, y32, s), (a32, b32));

            let (a64, b64) = (0x8000_0000_0000_0001u64, 0x0123_4567_89ab_cdefu64);
            let (x64, y64) = ct_cswap_u64(a64, b64, s);
            assert_eq!((x64, y64), if s == 0 { (a64, b64) } else { (b64, a64) });
            assert_eq!(x64 ^ y64, a64 ^ b64);
            assert_eq!(ct_cswap_u64(x64, y64, s), (a64, b64));
        }
    }

    #[test]
    fn exhaustive_is_all_zero_scalars_and_slices() {
        assert_eq!(ct_is_all_zero_slice::<u8>(&[]), 1);
        assert_eq!(ct_is_all_zero_slice::<u16>(&[]), 1);
        assert_eq!(ct_is_all_zero_slice::<u32>(&[]), 1);
        assert_eq!(ct_is_all_zero_slice::<u64>(&[]), 1);
        assert_eq!(ct_is_all_zero_slice::<i16>(&[]), 1);

        for x in 0u8..=u8::MAX {
            assert_eq!(ct_is_all_zero_u8(x), u8::from(x == 0));
            assert_eq!(ct_is_all_zero_slice(&[x]), u8::from(x == 0));
        }

        for x in 0u16..=u16::MAX {
            assert_eq!(ct_is_all_zero_u16(x), u8::from(x == 0));
            assert_eq!(ct_is_all_zero_slice(&[x]), u8::from(x == 0));
        }

        for bit in 0..32u32 {
            assert_eq!(ct_is_all_zero_u32(1u32 << bit), 0);
            assert_eq!(ct_is_all_zero_slice(&[0u32, 1u32 << bit, 0]), 0);
        }
        assert_eq!(ct_is_all_zero_u32(0), 1);
        assert_eq!(ct_is_all_zero_slice(&[0u32, 0x8000_0000, 0]), 0);
        assert_eq!(ct_is_all_zero_slice(&[0u32, 0, 0]), 1);

        for bit in 0..64u32 {
            assert_eq!(ct_is_all_zero_u64(1u64 << bit), 0);
            assert_eq!(ct_is_all_zero_slice(&[0u64, 1u64 << bit, 0]), 0);
        }
        assert_eq!(ct_is_all_zero_u64(0), 1);
        assert_eq!(ct_is_all_zero_slice(&[0u64, 0x8000_0000_0000_0000, 0]), 0);
        assert_eq!(ct_is_all_zero_slice(&[0i16, i16::MIN, 0]), 0);
        assert_eq!(ct_is_all_zero_slice(&[0i16, 0, 0]), 1);
    }

    #[test]
    fn ct_eq_slice_handles_unequal_lengths_zero_padding_and_control_bytes() {
        assert_eq!(ct_eq_slice(b"", b""), 1);
        assert_eq!(ct_eq_slice(b"abcd", b"abcd"), 1);
        assert_eq!(ct_eq_slice(b"abcd", b"ab"), 0);
        assert_eq!(ct_eq_slice(b"abcd", b"abcdef"), 0);
        assert_eq!(ct_eq_slice(b"abcd", b""), 0);
        assert_eq!(ct_eq_slice(b"", b"ab"), 0);
        assert_eq!(ct_eq_slice(b"aaaa", b"aa"), 0);
        assert_eq!(ct_eq_slice(b"\0\0\0\0", b"\0\0"), 0);
        assert_eq!(ct_eq_slice(b"abc\r", b"abc"), 0);
        assert_eq!(ct_eq_slice(b"abc\r", b"abc\r"), 1);
        assert_eq!(ct_eq_slice("sarma 🥟".as_bytes(), "sarma 🥟".as_bytes()), 1);
        assert_eq!(ct_eq_slice("sarma 🥟".as_bytes(), "sarma ".as_bytes()), 0);
    }
}
