//! Exact reduced `i128` rational numbers and unit-bounded probability intervals.

use std::cmp::Ordering;
use std::fmt;

/// Arithmetic and domain errors for exact checked rational and probability interval operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ArithError {
    ZeroDenominator,
    Overflow,
    InvalidProbabilityBounds,
    ParseError(String),
}

impl fmt::Display for ArithError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ZeroDenominator => write!(f, "denominator must be non-zero"),
            Self::Overflow => write!(f, "128-bit rational arithmetic overflow"),
            Self::InvalidProbabilityBounds => {
                write!(f, "probability interval must satisfy 0 <= lo <= hi <= 1")
            }
            Self::ParseError(msg) => write!(f, "invalid rational literal: {msg}"),
        }
    }
}

impl std::error::Error for ArithError {}

/// Exact reduced rational number `num / den` backed by checked `i128`.
///
/// Invariants:
/// - `den > 0`
/// - `gcd(|num|, den) == 1`
/// - Zero is canonically represented as `0 / 1`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Rational {
    num: i128,
    den: i128,
}

const fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

impl Rational {
    pub const ZERO: Self = Self { num: 0, den: 1 };
    pub const ONE: Self = Self { num: 1, den: 1 };

    /// Construct a GCD-normalized exact rational `num / den`.
    pub fn new(num: i128, den: i128) -> Result<Self, ArithError> {
        if den == 0 {
            return Err(ArithError::ZeroDenominator);
        }
        if num == 0 {
            return Ok(Self::ZERO);
        }
        let (n, d) = if den < 0 {
            (
                num.checked_neg().ok_or(ArithError::Overflow)?,
                den.checked_neg().ok_or(ArithError::Overflow)?,
            )
        } else {
            (num, den)
        };
        let g = gcd_u128(n.unsigned_abs(), d.unsigned_abs());
        let g_i128 = i128::try_from(g).map_err(|_| ArithError::Overflow)?;
        Ok(Self {
            num: n / g_i128,
            den: d / g_i128,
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

    /// Parse exact decimal (`"0.75"`, `"-0.1"`) or fraction (`"3/4"`) string.
    pub fn parse(s: &str) -> Result<Self, ArithError> {
        let trimmed = s.trim();
        if let Some((n_str, d_str)) = trimmed.split_once('/') {
            let n: i128 = n_str
                .trim()
                .parse()
                .map_err(|_| ArithError::ParseError(trimmed.to_string()))?;
            let d: i128 = d_str
                .trim()
                .parse()
                .map_err(|_| ArithError::ParseError(trimmed.to_string()))?;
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
                return Err(ArithError::ParseError(trimmed.to_string()));
            }
            let scale = 10_i128
                .checked_pow(u32::try_from(frac.len()).map_err(|_| ArithError::Overflow)?)
                .ok_or(ArithError::Overflow)?;
            let w: i128 = if whole_abs.is_empty() {
                0
            } else {
                whole_abs
                    .parse()
                    .map_err(|_| ArithError::ParseError(trimmed.to_string()))?
            };
            let f: i128 = frac
                .parse()
                .map_err(|_| ArithError::ParseError(trimmed.to_string()))?;
            let mag = w
                .checked_mul(scale)
                .and_then(|v| v.checked_add(f))
                .ok_or(ArithError::Overflow)?;
            let signed = if neg {
                mag.checked_neg().ok_or(ArithError::Overflow)?
            } else {
                mag
            };
            return Self::new(signed, scale);
        }
        let n: i128 = trimmed
            .parse()
            .map_err(|_| ArithError::ParseError(trimmed.to_string()))?;
        Ok(Self::from_int(n))
    }

    pub fn checked_neg(self) -> Result<Self, ArithError> {
        Ok(Self {
            num: self.num.checked_neg().ok_or(ArithError::Overflow)?,
            den: self.den,
        })
    }

    pub fn checked_add(self, rhs: Self) -> Result<Self, ArithError> {
        let g = gcd_u128(self.den.unsigned_abs(), rhs.den.unsigned_abs());
        let g_i = i128::try_from(g).map_err(|_| ArithError::Overflow)?;
        let a_den_red = self.den / g_i;
        let b_den_red = rhs.den / g_i;
        let lhs_term = self
            .num
            .checked_mul(b_den_red)
            .ok_or(ArithError::Overflow)?;
        let rhs_term = rhs.num.checked_mul(a_den_red).ok_or(ArithError::Overflow)?;
        let num = lhs_term.checked_add(rhs_term).ok_or(ArithError::Overflow)?;
        let den = a_den_red.checked_mul(rhs.den).ok_or(ArithError::Overflow)?;
        Self::new(num, den)
    }

    pub fn checked_sub(self, rhs: Self) -> Result<Self, ArithError> {
        self.checked_add(rhs.checked_neg()?)
    }

    pub fn checked_mul(self, rhs: Self) -> Result<Self, ArithError> {
        if self.num == 0 || rhs.num == 0 {
            return Ok(Self::ZERO);
        }
        let g1 = gcd_u128(self.num.unsigned_abs(), rhs.den.unsigned_abs());
        let g2 = gcd_u128(rhs.num.unsigned_abs(), self.den.unsigned_abs());
        let g1_i = i128::try_from(g1).map_err(|_| ArithError::Overflow)?;
        let g2_i = i128::try_from(g2).map_err(|_| ArithError::Overflow)?;
        let num = (self.num / g1_i)
            .checked_mul(rhs.num / g2_i)
            .ok_or(ArithError::Overflow)?;
        let den = (self.den / g2_i)
            .checked_mul(rhs.den / g1_i)
            .ok_or(ArithError::Overflow)?;
        Ok(Self { num, den })
    }

    pub fn checked_div(self, rhs: Self) -> Result<Self, ArithError> {
        if rhs.num == 0 {
            return Err(ArithError::ZeroDenominator);
        }
        let inv = Self::new(rhs.den, rhs.num)?;
        self.checked_mul(inv)
    }

    /// Approximate conversion to `f64` for diagnostic comparison only.
    #[must_use]
    pub fn to_f64(self) -> f64 {
        (self.num as f64) / (self.den as f64)
    }

    /// Soundly round downward to denominator `target_den > 0`: returns `q <= self`.
    pub fn round_down_to(self, target_den: i128) -> Result<Self, ArithError> {
        if target_den <= 0 {
            return Err(ArithError::ZeroDenominator);
        }
        if self.den <= target_den {
            return Ok(self);
        }
        let scale = target_den.unsigned_abs();
        let den = self.den.unsigned_abs();
        let mag = self.num.unsigned_abs();
        let (q_u128, rem) = mul_div_u128_wide(mag, scale, den)?;
        let q = i128::try_from(q_u128).map_err(|_| ArithError::Overflow)?;
        let floored = if self.num >= 0 {
            q
        } else if rem == 0 {
            q.checked_neg().ok_or(ArithError::Overflow)?
        } else {
            q.checked_neg()
                .and_then(|v| v.checked_sub(1))
                .ok_or(ArithError::Overflow)?
        };
        Self::new(floored, target_den)
    }

    /// Soundly round upward to denominator `target_den > 0`: returns `q >= self`.
    pub fn round_up_to(self, target_den: i128) -> Result<Self, ArithError> {
        self.checked_neg()?.round_down_to(target_den)?.checked_neg()
    }
}

fn mul_div_u128_wide(a: u128, b: u128, d: u128) -> Result<(u128, u128), ArithError> {
    if d == 0 {
        return Err(ArithError::ZeroDenominator);
    }
    let (hi, lo) = mul_u128_wide(a, b);
    if hi >= d {
        return Err(ArithError::Overflow);
    }
    let mut rem: u128 = hi;
    let mut quot: u128 = 0;
    for shift in (0..128).rev() {
        let bit = (lo >> shift) & 1;
        let carry = rem >> 127;
        rem = (rem << 1) | bit;
        quot <<= 1;
        if carry != 0 || rem >= d {
            rem = rem.wrapping_sub(d);
            quot |= 1;
        }
    }
    Ok((quot, rem))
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

impl Ord for Rational {
    fn cmp(&self, other: &Self) -> Ordering {
        cmp_products(self.num, other.den, other.num, self.den)
    }
}

impl PartialOrd for Rational {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

/// General closed exact rational interval `[lo, hi]` (allows `lo > hi` to witness emptiness).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Interval {
    pub lo: Rational,
    pub hi: Rational,
}

impl Interval {
    pub const UNIT: Self = Self {
        lo: Rational::ZERO,
        hi: Rational::ONE,
    };

    #[must_use]
    pub const fn new(lo: Rational, hi: Rational) -> Self {
        Self { lo, hi }
    }

    #[must_use]
    pub const fn point(q: Rational) -> Self {
        Self { lo: q, hi: q }
    }

    #[must_use]
    pub fn is_empty(self) -> bool {
        self.lo > self.hi
    }

    #[must_use]
    pub fn contains(self, q: Rational) -> bool {
        self.lo <= q && q <= self.hi
    }

    pub fn width(self) -> Result<Rational, ArithError> {
        self.hi.checked_sub(self.lo)
    }

    #[must_use]
    pub fn intersect(self, other: Self) -> Self {
        Self {
            lo: self.lo.max(other.lo),
            hi: self.hi.min(other.hi),
        }
    }

    #[must_use]
    pub fn clamp_unit(self) -> Self {
        self.intersect(Self::UNIT)
    }
}

impl fmt::Display for Interval {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}, {}]", self.lo, self.hi)
    }
}

/// Validated non-empty probability interval `[lo, hi] subseteq [0, 1]`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProbInterval {
    lo: Rational,
    hi: Rational,
}

impl ProbInterval {
    pub const UNIT: Self = Self {
        lo: Rational::ZERO,
        hi: Rational::ONE,
    };

    /// Construct a validated probability interval satisfying `0 <= lo <= hi <= 1`.
    pub fn new(lo: Rational, hi: Rational) -> Result<Self, ArithError> {
        if lo < Rational::ZERO || hi > Rational::ONE || lo > hi {
            return Err(ArithError::InvalidProbabilityBounds);
        }
        Ok(Self { lo, hi })
    }

    /// Construct an exact point probability `[p, p]` with `0 <= p <= 1`.
    pub fn point(p: Rational) -> Result<Self, ArithError> {
        Self::new(p, p)
    }

    #[must_use]
    pub const fn lo(self) -> Rational {
        self.lo
    }

    #[must_use]
    pub const fn hi(self) -> Rational {
        self.hi
    }

    #[must_use]
    pub fn contains(self, p: Rational) -> bool {
        self.lo <= p && p <= self.hi
    }

    pub fn width(self) -> Result<Rational, ArithError> {
        self.hi.checked_sub(self.lo)
    }

    /// Intersect two probability intervals, returning `None` if they are disjoint.
    #[must_use]
    pub fn intersect(self, other: Self) -> Option<Self> {
        let lo = self.lo.max(other.lo);
        let hi = self.hi.min(other.hi);
        if lo <= hi {
            Some(Self { lo, hi })
        } else {
            None
        }
    }

    #[must_use]
    pub const fn to_interval(self) -> Interval {
        Interval {
            lo: self.lo,
            hi: self.hi,
        }
    }
}

impl fmt::Display for ProbInterval {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}, {}]", self.lo, self.hi)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_decimals_fractions_and_normalizes_gcd() {
        let a = Rational::parse("0.1").expect("0.1");
        let b = Rational::parse("0.2").expect("0.2");
        let c = Rational::parse("0.3").expect("0.3");
        assert_eq!(a.checked_add(b).expect("sum"), c);
        assert_eq!(
            Rational::new(-12, -16).expect("reduce"),
            Rational::new(3, 4).expect("3/4")
        );
    }

    #[test]
    fn prob_interval_enforces_unit_domain() {
        let lo = Rational::new(1, 4).expect("1/4");
        let hi = Rational::new(3, 4).expect("3/4");
        let pi = ProbInterval::new(lo, hi).expect("valid");
        assert!(pi.contains(Rational::new(1, 2).expect("1/2")));
        assert!(ProbInterval::new(hi, lo).is_err());
        assert!(ProbInterval::new(Rational::new(-1, 10).expect("-1/10"), hi).is_err());
        assert!(ProbInterval::new(lo, Rational::new(11, 10).expect("11/10")).is_err());
    }

    #[test]
    fn rational_edge_cases_i128_min_zero_den_20_digits_and_malformed_signs() {
        assert_eq!(Rational::new(1, 0), Err(ArithError::ZeroDenominator));
        assert_eq!(Rational::new(0, -99), Ok(Rational::ZERO));
        assert_eq!(Rational::new(-15, 25), Rational::new(-3, 5));
        assert_eq!(Rational::new(15, -25), Rational::new(-3, 5));
        assert_eq!(Rational::new(1, i128::MIN), Err(ArithError::Overflow));
        assert_eq!(Rational::new(i128::MIN, -1), Err(ArithError::Overflow));
        assert!(Rational::new(i128::MIN, 2).is_ok());

        let big_a = Rational::parse("12345678901234567890/98765432109876543210").expect("20-digit");
        assert_eq!(
            big_a,
            Rational::new(1_234_567_890_123_456_789, 9_876_543_210_987_654_321).unwrap()
        );

        assert!(Rational::parse("--0.5").is_err());
        assert!(Rational::parse("-+0.5").is_err());
        assert!(Rational::parse("++0.5").is_err());
        assert!(Rational::parse(".").is_err());
        assert!(Rational::parse("1/0").is_err());
    }
}
