// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Closed exact rational intervals, validated unit probability intervals `[0, 1]`,
//! and IEEE-754 `f64` diagnostic intervals.

use std::fmt;

use crate::rational::{ArithError, Rational};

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

/// IEEE-754 `f64` interval for diagnostic comparison against exact rationals.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct FloatInterval {
    pub lo: f64,
    pub hi: f64,
}

impl FloatInterval {
    pub const UNIT: Self = Self { lo: 0.0, hi: 1.0 };

    #[must_use]
    pub fn is_empty(self) -> bool {
        self.lo > self.hi
    }

    #[must_use]
    pub fn intersect(self, other: Self) -> Self {
        Self {
            lo: self.lo.max(other.lo),
            hi: self.hi.min(other.hi),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
}
