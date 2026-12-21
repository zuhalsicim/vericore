// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Exact reduced 128-bit rational numbers (`QRat`) and error types for CPS verification.

use std::cmp::Ordering;
use std::fmt;

/// Errors returned by exact rational cyber-physical verification routines.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CpsError {
    ZeroDenominator,
    Overflow,
    ParseError(String),
    EmptyMatrix,
    NonSquareMatrix { rows: usize, cols: usize },
    AsymmetricMatrix { row: usize, col: usize },
    DimensionMismatch { expected: usize, actual: usize },
    InvalidShieldSpec(&'static str),
}

impl fmt::Display for CpsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ZeroDenominator => write!(f, "rational denominator must be non-zero"),
            Self::Overflow => write!(f, "128-bit exact rational arithmetic overflow"),
            Self::ParseError(raw) => write!(f, "invalid rational literal: {raw}"),
            Self::EmptyMatrix => write!(f, "Gram matrix must be non-empty"),
            Self::NonSquareMatrix { rows, cols } => {
                write!(f, "Gram matrix must be square (got {rows}x{cols})")
            }
            Self::AsymmetricMatrix { row, col } => {
                write!(f, "Gram matrix is not symmetric at ({row}, {col})")
            }
            Self::DimensionMismatch { expected, actual } => {
                write!(
                    f,
                    "vector dimension mismatch (expected {expected}, got {actual})"
                )
            }
            Self::InvalidShieldSpec(msg) => write!(f, "invalid shield specification: {msg}"),
        }
    }
}

impl std::error::Error for CpsError {}

const fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

const fn mul_u128_wide(x: u128, y: u128) -> (u128, u128) {
    let x_lo = x & 0xFFFF_FFFF_FFFF_FFFF;
    let x_hi = x >> 64;
    let y_lo = y & 0xFFFF_FFFF_FFFF_FFFF;
    let y_hi = y >> 64;

    let p0 = x_lo * y_lo;
    let p1 = x_lo * y_hi;
    let p2 = x_hi * y_lo;
    let p3 = x_hi * y_hi;

    let mid1 = (p0 >> 64) + (p1 & 0xFFFF_FFFF_FFFF_FFFF) + (p2 & 0xFFFF_FFFF_FFFF_FFFF);
    let lo = (p0 & 0xFFFF_FFFF_FFFF_FFFF) | (mid1 << 64);
    let hi = p3 + (p1 >> 64) + (p2 >> 64) + (mid1 >> 64);
    (hi, lo)
}

fn cmp_products(a: i128, b: i128, c: i128, d: i128) -> Ordering {
    match (a.cmp(&0), c.cmp(&0)) {
        (Ordering::Less, Ordering::Equal | Ordering::Greater)
        | (Ordering::Equal, Ordering::Greater) => Ordering::Less,
        (Ordering::Greater, Ordering::Equal | Ordering::Less)
        | (Ordering::Equal, Ordering::Less) => Ordering::Greater,
        (Ordering::Equal, Ordering::Equal) => Ordering::Equal,
        (Ordering::Greater, Ordering::Greater) => mul_u128_wide(a.unsigned_abs(), b.unsigned_abs())
            .cmp(&mul_u128_wide(c.unsigned_abs(), d.unsigned_abs())),
        (Ordering::Less, Ordering::Less) => mul_u128_wide(c.unsigned_abs(), d.unsigned_abs())
            .cmp(&mul_u128_wide(a.unsigned_abs(), b.unsigned_abs())),
    }
}

/// Exact reduced 128-bit rational number `num / den` (`den > 0`, `gcd(|num|, den) == 1`)
/// mirroring `LyapunovLean4.QRat` and `CadPegSafety.QRat`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct QRat {
    num: i128,
    den: i128,
}

impl QRat {
    pub const ZERO: Self = Self { num: 0, den: 1 };
    pub const ONE: Self = Self { num: 1, den: 1 };
    pub const TWO: Self = Self { num: 2, den: 1 };

    /// Construct a GCD-normalized rational `num / den`.
    pub fn new(num: i128, den: i128) -> Result<Self, CpsError> {
        if den == 0 {
            return Err(CpsError::ZeroDenominator);
        }
        if num == 0 {
            return Ok(Self::ZERO);
        }
        let (n, d) = if den < 0 {
            (
                num.checked_neg().ok_or(CpsError::Overflow)?,
                den.checked_neg().ok_or(CpsError::Overflow)?,
            )
        } else {
            (num, den)
        };
        let g = gcd_u128(n.unsigned_abs(), d.unsigned_abs());
        let g_i = i128::try_from(g).map_err(|_| CpsError::Overflow)?;
        Ok(Self {
            num: n / g_i,
            den: d / g_i,
        })
    }

    #[must_use]
    pub const fn from_int(n: i128) -> Self {
        Self { num: n, den: 1 }
    }

    #[must_use]
    pub const fn num(self) -> i128 {
        self.num
    }

    #[must_use]
    pub const fn den(self) -> i128 {
        self.den
    }

    #[must_use]
    pub const fn is_zero(self) -> bool {
        self.num == 0
    }

    #[must_use]
    pub const fn is_positive(self) -> bool {
        self.num > 0
    }

    #[must_use]
    pub const fn is_negative(self) -> bool {
        self.num < 0
    }

    /// Parse exact integer (`"5"`), fraction (`"-3/4"`), or decimal (`"0.999999"`).
    pub fn parse(raw: &str) -> Result<Self, CpsError> {
        let trimmed = raw.trim();
        if let Some((n_str, d_str)) = trimmed.split_once('/') {
            let n: i128 = n_str
                .trim()
                .parse()
                .map_err(|_| CpsError::ParseError(trimmed.to_string()))?;
            let d: i128 = d_str
                .trim()
                .parse()
                .map_err(|_| CpsError::ParseError(trimmed.to_string()))?;
            return Self::new(n, d);
        }
        if let Some((whole, frac)) = trimmed.split_once('.') {
            let (neg, whole_abs) = if let Some(rest) = whole.strip_prefix('-') {
                (true, rest)
            } else if let Some(rest) = whole.strip_prefix('+') {
                (false, rest)
            } else {
                (false, whole)
            };
            if frac.is_empty()
                || !frac.bytes().all(|b| b.is_ascii_digit())
                || (!whole_abs.is_empty() && !whole_abs.bytes().all(|b| b.is_ascii_digit()))
            {
                return Err(CpsError::ParseError(trimmed.to_string()));
            }
            let scale = 10_i128
                .checked_pow(u32::try_from(frac.len()).map_err(|_| CpsError::Overflow)?)
                .ok_or(CpsError::Overflow)?;
            let w: i128 = if whole_abs.is_empty() {
                0
            } else {
                whole_abs
                    .parse()
                    .map_err(|_| CpsError::ParseError(trimmed.to_string()))?
            };
            let f: i128 = frac
                .parse()
                .map_err(|_| CpsError::ParseError(trimmed.to_string()))?;
            let mag = w
                .checked_mul(scale)
                .and_then(|v| v.checked_add(f))
                .ok_or(CpsError::Overflow)?;
            let signed = if neg {
                mag.checked_neg().ok_or(CpsError::Overflow)?
            } else {
                mag
            };
            return Self::new(signed, scale);
        }
        let n: i128 = trimmed
            .parse()
            .map_err(|_| CpsError::ParseError(trimmed.to_string()))?;
        Ok(Self::from_int(n))
    }

    pub fn checked_neg(self) -> Result<Self, CpsError> {
        Ok(Self {
            num: self.num.checked_neg().ok_or(CpsError::Overflow)?,
            den: self.den,
        })
    }

    pub fn checked_abs(self) -> Result<Self, CpsError> {
        if self.num < 0 {
            self.checked_neg()
        } else {
            Ok(self)
        }
    }

    pub fn checked_add(self, rhs: Self) -> Result<Self, CpsError> {
        let g = gcd_u128(self.den.unsigned_abs(), rhs.den.unsigned_abs());
        let g_i = i128::try_from(g).map_err(|_| CpsError::Overflow)?;
        let a_den_red = self.den / g_i;
        let b_den_red = rhs.den / g_i;
        let lhs_term = self.num.checked_mul(b_den_red).ok_or(CpsError::Overflow)?;
        let rhs_term = rhs.num.checked_mul(a_den_red).ok_or(CpsError::Overflow)?;
        let num = lhs_term.checked_add(rhs_term).ok_or(CpsError::Overflow)?;
        let den = a_den_red.checked_mul(rhs.den).ok_or(CpsError::Overflow)?;
        Self::new(num, den)
    }

    pub fn checked_sub(self, rhs: Self) -> Result<Self, CpsError> {
        self.checked_add(rhs.checked_neg()?)
    }

    pub fn checked_mul(self, rhs: Self) -> Result<Self, CpsError> {
        if self.num == 0 || rhs.num == 0 {
            return Ok(Self::ZERO);
        }
        let g1 = gcd_u128(self.num.unsigned_abs(), rhs.den.unsigned_abs());
        let g2 = gcd_u128(rhs.num.unsigned_abs(), self.den.unsigned_abs());
        let g1_i = i128::try_from(g1).map_err(|_| CpsError::Overflow)?;
        let g2_i = i128::try_from(g2).map_err(|_| CpsError::Overflow)?;
        let num = (self.num / g1_i)
            .checked_mul(rhs.num / g2_i)
            .ok_or(CpsError::Overflow)?;
        let den = (self.den / g2_i)
            .checked_mul(rhs.den / g1_i)
            .ok_or(CpsError::Overflow)?;
        Ok(Self { num, den })
    }

    pub fn checked_div(self, rhs: Self) -> Result<Self, CpsError> {
        if rhs.num == 0 {
            return Err(CpsError::ZeroDenominator);
        }
        let inv = Self::new(rhs.den, rhs.num)?;
        self.checked_mul(inv)
    }

    #[must_use]
    pub fn clamp(self, lo: Self, hi: Self) -> Self {
        if self < lo {
            lo
        } else if self > hi {
            hi
        } else {
            self
        }
    }

    #[must_use]
    pub fn to_f64(self) -> f64 {
        (self.num as f64) / (self.den as f64)
    }
}

impl Ord for QRat {
    fn cmp(&self, other: &Self) -> Ordering {
        cmp_products(self.num, other.den, other.num, self.den)
    }
}

impl PartialOrd for QRat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for QRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}
