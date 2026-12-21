// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Reversible 2D Margolus block cellular automata (`HppGas` and `Critters`).

use crate::elementary::splitmix64_next;
use crate::hpp_swar::{eval_swar_row_pair, shift_row_left_circular_1, shift_row_right_circular_1};

/// Clockwise 2x2 Margolus lookup table for Toffoli-Margolus HPP lattice gas.
pub const HPP_MARGOLUS_LUT: [u8; 16] = [0, 2, 8, 10, 1, 3, 6, 11, 4, 9, 12, 14, 5, 7, 13, 15];

/// Counter-clockwise 2x2 Margolus lookup table (exact inverse of [`HPP_MARGOLUS_LUT`]).
pub const HPP_MARGOLUS_CCW_LUT: [u8; 16] = [0, 4, 1, 5, 8, 12, 6, 13, 2, 9, 3, 7, 10, 14, 11, 15];

/// Forward lookup table for 2x2 Margolus Critters reversible block cellular automaton.
pub const CRITTERS_FORWARD_LUT: [u8; 16] = [15, 14, 13, 3, 11, 5, 6, 1, 7, 9, 10, 2, 12, 4, 8, 0];

/// Inverse lookup table for 2x2 Margolus Critters reversible block cellular automaton.
pub const CRITTERS_INVERSE_LUT: [u8; 16] = [15, 7, 11, 3, 13, 5, 6, 8, 14, 9, 10, 4, 12, 2, 1, 0];

/// Reversible 2x2 block cellular automaton rule on an alternating Margolus partition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MargolusRule {
    HppGas,
    Critters,
}

impl MargolusRule {
    #[inline]
    #[must_use]
    pub const fn partition_lut(self, odd_partition: bool, inverse: bool) -> [u8; 16] {
        match self {
            Self::HppGas => {
                if odd_partition ^ inverse {
                    HPP_MARGOLUS_CCW_LUT
                } else {
                    HPP_MARGOLUS_LUT
                }
            }
            Self::Critters => {
                if inverse {
                    CRITTERS_INVERSE_LUT
                } else {
                    CRITTERS_FORWARD_LUT
                }
            }
        }
    }
}

/// Bit-packed 2D reversible Margolus block lattice gas on an even-sized periodic torus.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HppGas {
    width: usize,
    height: usize,
    words_per_row: usize,
    rule: MargolusRule,
    words: Vec<u64>,
    reversed: bool,
}

impl HppGas {
    #[must_use]
    pub fn new(width: usize, height: usize) -> Self {
        Self::with_rule(width, height, MargolusRule::HppGas)
    }

    #[must_use]
    pub fn with_rule(width: usize, height: usize, rule: MargolusRule) -> Self {
        assert!(
            width >= 4 && width.is_multiple_of(2),
            "HppGas width ({width}) must be an even integer >= 4"
        );
        assert!(
            height >= 4 && height.is_multiple_of(2),
            "HppGas height ({height}) must be an even integer >= 4"
        );
        let words_per_row = width.div_ceil(64);
        Self {
            width,
            height,
            words_per_row,
            rule,
            words: vec![0u64; height * words_per_row],
            reversed: false,
        }
    }

    #[must_use]
    pub fn chamber_expansion(width: usize, height: usize, seed: u64) -> Self {
        let mut gas = Self::new(width, height);
        let mut rng = seed;
        let chamber_width = width / 2;
        for y in 0..height {
            let mut bits = splitmix64_next(&mut rng);
            for x in 0..chamber_width {
                if x.is_multiple_of(64) && x > 0 {
                    bits = splitmix64_next(&mut rng);
                }
                if ((bits >> (x % 64)) & 1) != 0 {
                    gas.set(x, y, true);
                }
            }
        }
        gas
    }

    #[must_use]
    pub fn from_u16_torus4x4(state: u16, rule: MargolusRule) -> Self {
        let mut gas = Self::with_rule(4, 4, rule);
        gas.reset_u16_torus4x4(state);
        gas
    }

    #[inline]
    pub(crate) fn reset_u16_torus4x4(&mut self, state: u16) {
        debug_assert!(self.width == 4 && self.height == 4);
        self.reversed = false;
        self.words[0] = u64::from(state & 0xF);
        self.words[1] = u64::from((state >> 4) & 0xF);
        self.words[2] = u64::from((state >> 8) & 0xF);
        self.words[3] = u64::from((state >> 12) & 0xF);
    }

    /// Branchless register-only 1-cycle forward step on a packed 4x4 periodic torus (`u16`),
    /// bit-for-bit identical to `from_u16_torus4x4` + `step_forward` + `to_u16_torus4x4`.
    #[inline]
    #[must_use]
    pub(crate) fn step_u16_torus4x4_fast(state: u16, rule: MargolusRule) -> u16 {
        let lut_even = rule.partition_lut(false, false);
        let lut_odd = rule.partition_lut(true, false);

        let r0 = usize::from(state & 0xF);
        let r1 = usize::from((state >> 4) & 0xF);
        let r2 = usize::from((state >> 8) & 0xF);
        let r3 = usize::from((state >> 12) & 0xF);

        // Even Margolus partition: (r0, r1) and (r2, r3)
        let b00 = usize::from(lut_even[(r0 & 0x3) | ((r1 & 0x3) << 2)]);
        let b10 = usize::from(lut_even[((r0 >> 2) & 0x3) | (r1 & 0xC)]);
        let b01 = usize::from(lut_even[(r2 & 0x3) | ((r3 & 0x3) << 2)]);
        let b11 = usize::from(lut_even[((r2 >> 2) & 0x3) | (r3 & 0xC)]);

        let e0 = (b00 & 0x3) | ((b10 & 0x3) << 2);
        let e1 = (b00 >> 2) | (b10 & 0xC);
        let e2 = (b01 & 0x3) | ((b11 & 0x3) << 2);
        let e3 = (b01 >> 2) | (b11 & 0xC);

        // Odd Margolus partition: shift right 1, apply to (s1, s2) and (s3, s0), shift left 1
        let s0 = ((e0 >> 1) | ((e0 & 1) << 3)) & 0xF;
        let s1 = ((e1 >> 1) | ((e1 & 1) << 3)) & 0xF;
        let s2 = ((e2 >> 1) | ((e2 & 1) << 3)) & 0xF;
        let s3 = ((e3 >> 1) | ((e3 & 1) << 3)) & 0xF;

        let m00 = usize::from(lut_odd[(s1 & 0x3) | ((s2 & 0x3) << 2)]);
        let m10 = usize::from(lut_odd[((s1 >> 2) & 0x3) | (s2 & 0xC)]);
        let m01 = usize::from(lut_odd[(s3 & 0x3) | ((s0 & 0x3) << 2)]);
        let m11 = usize::from(lut_odd[((s3 >> 2) & 0x3) | (s0 & 0xC)]);

        let n1 = (m00 & 0x3) | ((m10 & 0x3) << 2);
        let n2 = (m00 >> 2) | (m10 & 0xC);
        let n3 = (m01 & 0x3) | ((m11 & 0x3) << 2);
        let n0 = (m01 >> 2) | (m11 & 0xC);

        let o0 = ((n0 << 1) | (n0 >> 3)) & 0xF;
        let o1 = ((n1 << 1) | (n1 >> 3)) & 0xF;
        let o2 = ((n2 << 1) | (n2 >> 3)) & 0xF;
        let o3 = ((n3 << 1) | (n3 >> 3)) & 0xF;

        (o0 | (o1 << 4) | (o2 << 8) | (o3 << 12)) as u16
    }

    #[must_use]
    pub fn to_u16_torus4x4(&self) -> u16 {
        assert!(
            self.width == 4 && self.height == 4,
            "to_u16_torus4x4 requires a 4x4 torus"
        );
        let mut acc = 0u16;
        for (y, &word) in self.words.iter().enumerate().take(4) {
            let nibble = u16::try_from(word & 0xF).expect("4-bit nibble fits in u16");
            acc |= nibble << (y * 4);
        }
        acc
    }

    #[inline]
    #[must_use]
    pub const fn width(&self) -> usize {
        self.width
    }

    #[inline]
    #[must_use]
    pub const fn height(&self) -> usize {
        self.height
    }

    #[inline]
    #[must_use]
    pub const fn rule(&self) -> MargolusRule {
        self.rule
    }

    #[inline]
    #[must_use]
    pub fn get(&self, x: usize, y: usize) -> bool {
        assert!(
            x < self.width && y < self.height,
            "coordinates out of bounds"
        );
        let word = self.words[y * self.words_per_row + (x / 64)];
        ((word >> (x % 64)) & 1) != 0
    }

    #[inline]
    pub fn set(&mut self, x: usize, y: usize, occupied: bool) {
        assert!(
            x < self.width && y < self.height,
            "coordinates out of bounds"
        );
        let idx = y * self.words_per_row + (x / 64);
        let mask = 1u64 << (x % 64);
        if occupied {
            self.words[idx] |= mask;
        } else {
            self.words[idx] &= !mask;
        }
    }

    #[inline]
    pub fn flip(&mut self, x: usize, y: usize) {
        assert!(
            x < self.width && y < self.height,
            "coordinates out of bounds"
        );
        let idx = y * self.words_per_row + (x / 64);
        self.words[idx] ^= 1u64 << (x % 64);
    }

    #[inline]
    #[must_use]
    pub fn total_particles(&self) -> usize {
        self.words
            .iter()
            .copied()
            .map(|w| w.count_ones() as usize)
            .sum()
    }

    #[must_use]
    pub fn region_particles(
        &self,
        x_range: std::ops::Range<usize>,
        y_range: std::ops::Range<usize>,
    ) -> usize {
        assert!(x_range.start <= x_range.end && x_range.end <= self.width);
        assert!(y_range.start <= y_range.end && y_range.end <= self.height);
        let mut count = 0usize;
        for y in y_range {
            for x in x_range.clone() {
                count += usize::from(self.get(x, y));
            }
        }
        count
    }

    #[must_use]
    pub fn macrocell_particle_counts(&self, block_w: usize, block_h: usize) -> Vec<usize> {
        assert!(
            block_w > 0
                && block_h > 0
                && self.width.is_multiple_of(block_w)
                && self.height.is_multiple_of(block_h),
            "grid must be divisible by macrocell dimensions"
        );
        let macro_cols = self.width / block_w;
        let macro_rows = self.height / block_h;
        let mut counts = vec![0usize; macro_cols * macro_rows];

        for y in 0..self.height {
            let my = y / block_h;
            let row = &self.words[y * self.words_per_row..(y + 1) * self.words_per_row];
            for (word_idx, &word_val) in row.iter().enumerate() {
                let mut w = word_val;
                while w != 0 {
                    let bit = w.trailing_zeros() as usize;
                    let x = word_idx * 64 + bit;
                    counts[my * macro_cols + (x / block_w)] += 1;
                    w &= w - 1;
                }
            }
        }
        counts
    }

    #[must_use]
    pub fn hamming_distance(&self, other: &Self) -> usize {
        assert!(self.width == other.width && self.height == other.height);
        self.words
            .iter()
            .zip(&other.words)
            .map(|(&lhs, &rhs)| (lhs ^ rhs).count_ones() as usize)
            .sum()
    }

    /// Invert the time arrow of [`Self::step_forward`].
    ///
    /// Calling `reverse_time()`, evolving `k` steps with `step_forward()`, and calling
    /// `reverse_time()` again recovers the initial microstate bit-for-bit.
    #[inline]
    pub fn reverse_time(&mut self) {
        self.reversed = !self.reversed;
    }

    /// Advance one full Margolus cycle along the current time orientation.
    pub fn step_forward(&mut self) {
        if self.reversed {
            self.apply_odd_partition(true);
            self.apply_even_partition(true);
        } else {
            self.apply_even_partition(false);
            self.apply_odd_partition(false);
        }
    }

    /// Reverse one full Margolus cycle against the current time orientation.
    pub fn step_backward(&mut self) {
        if self.reversed {
            self.apply_even_partition(false);
            self.apply_odd_partition(false);
        } else {
            self.apply_odd_partition(true);
            self.apply_even_partition(true);
        }
    }

    pub fn evolve_forward(&mut self, steps: usize) {
        for _ in 0..steps {
            self.step_forward();
        }
    }

    pub fn evolve_backward(&mut self, steps: usize) {
        for _ in 0..steps {
            self.step_backward();
        }
    }

    #[inline]
    const fn row_tail_mask(&self) -> u64 {
        let rem = self.width % 64;
        if rem == 0 {
            u64::MAX
        } else {
            (1u64 << rem) - 1
        }
    }

    fn apply_even_partition(&mut self, inverse: bool) {
        let wpr = self.words_per_row;
        let tail_mask = self.row_tail_mask();
        let rule = self.rule;

        for pair_idx in 0..(self.height / 2) {
            let start = (2 * pair_idx) * wpr;
            let (top_row, rest) = self.words[start..].split_at_mut(wpr);
            let bot_row = &mut rest[..wpr];
            eval_swar_row_pair(rule, false, inverse, top_row, bot_row, tail_mask);
        }
    }

    fn apply_odd_partition(&mut self, inverse: bool) {
        let wpr = self.words_per_row;
        let tail_mask = self.row_tail_mask();
        let rule = self.rule;
        let width = self.width;

        for row_idx in 0..self.height {
            let row = &mut self.words[row_idx * wpr..(row_idx + 1) * wpr];
            shift_row_right_circular_1(row, width, tail_mask);
        }

        let odd_pairs = (self.height / 2) - 1;
        for pair_idx in 0..odd_pairs {
            let start = (2 * pair_idx + 1) * wpr;
            let (top_row, rest) = self.words[start..].split_at_mut(wpr);
            let bot_row = &mut rest[..wpr];
            eval_swar_row_pair(rule, true, inverse, top_row, bot_row, tail_mask);
        }

        let (first_rows, tail_rows) = self.words.split_at_mut((self.height - 1) * wpr);
        let row0 = &mut first_rows[..wpr];
        let row_last = &mut tail_rows[..wpr];
        eval_swar_row_pair(rule, true, inverse, row_last, row0, tail_mask);

        for row_idx in 0..self.height {
            let row = &mut self.words[row_idx * wpr..(row_idx + 1) * wpr];
            shift_row_left_circular_1(row, width, tail_mask);
        }
    }
}
