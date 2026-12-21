// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Exact microscopic time-reversible second-order cellular automata and 2D Margolus
//! HPP block lattice gases (`step_forward`, `step_backward`, `reverse_time`).

use crate::elementary::{step_elementary, BitRow};

pub use crate::hpp::{
    HppGas, MargolusRule, CRITTERS_FORWARD_LUT, CRITTERS_INVERSE_LUT, HPP_MARGOLUS_CCW_LUT,
    HPP_MARGOLUS_LUT,
};

/// Second-order reversible Fredkin/Takesue 1D cellular automaton:
/// `s_{t+1} = f_rule(s_t) ^ s_{t-1}`.
#[derive(Clone, Debug, Eq)]
pub struct SecondOrderAutomaton {
    rule: u8,
    curr: BitRow,
    prev: BitRow,
    scratch: BitRow,
    steps_taken: i64,
}

impl PartialEq for SecondOrderAutomaton {
    fn eq(&self, other: &Self) -> bool {
        self.rule == other.rule
            && self.curr == other.curr
            && self.prev == other.prev
            && self.steps_taken == other.steps_taken
    }
}

impl SecondOrderAutomaton {
    #[must_use]
    pub fn new(rule: u8, curr: BitRow, prev: BitRow) -> Self {
        assert_eq!(
            curr.num_cells(),
            prev.num_cells(),
            "curr and prev BitRow lengths must match"
        );
        let scratch = BitRow::zeros(curr.num_cells());
        Self {
            rule,
            curr,
            prev,
            scratch,
            steps_taken: 0,
        }
    }

    #[inline]
    #[must_use]
    pub const fn rule(&self) -> u8 {
        self.rule
    }

    #[inline]
    #[must_use]
    pub const fn num_cells(&self) -> usize {
        self.curr.num_cells()
    }

    #[inline]
    #[must_use]
    pub const fn curr(&self) -> &BitRow {
        &self.curr
    }

    #[inline]
    pub fn curr_mut(&mut self) -> &mut BitRow {
        &mut self.curr
    }

    #[inline]
    #[must_use]
    pub const fn prev(&self) -> &BitRow {
        &self.prev
    }

    #[inline]
    #[must_use]
    pub const fn steps_taken(&self) -> i64 {
        self.steps_taken
    }

    /// Advance one reversible step forward: `(s_t, s_{t-1}) -> (f(s_t) ^ s_{t-1}, s_t)`.
    #[inline]
    pub fn step_forward(&mut self) {
        step_elementary(self.rule, &self.curr, &mut self.scratch);
        self.prev.xor_assign(&self.scratch);
        std::mem::swap(&mut self.curr, &mut self.prev);
        self.steps_taken += 1;
    }

    /// Reverse one step backward: `(s_{t+1}, s_t) -> (s_t, f(s_t) ^ s_{t+1})`.
    #[inline]
    pub fn step_backward(&mut self) {
        step_elementary(self.rule, &self.prev, &mut self.scratch);
        self.curr.xor_assign(&self.scratch);
        std::mem::swap(&mut self.curr, &mut self.prev);
        self.steps_taken -= 1;
    }

    /// Apply the exact time-reversal involution `(curr, prev) -> (prev, curr)`.
    ///
    /// Conjugating `evolve_forward(k)` on both sides by `reverse_time()` is bit-for-bit
    /// identical to `evolve_backward(k)`.
    #[inline]
    pub fn reverse_time(&mut self) {
        std::mem::swap(&mut self.curr, &mut self.prev);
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

    #[must_use]
    pub fn phase_space_hamming_distance(&self, other: &Self) -> usize {
        self.curr.hamming_distance(&other.curr) + self.prev.hamming_distance(&other.prev)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elementary::{RULE_110, RULE_30};

    #[test]
    fn exact_bit_for_bit_time_reversal_for_second_order_and_hpp_gas() {
        let init_curr = BitRow::deterministic_chaotic(512, 0x1234_5678);
        let init_prev = BitRow::structured_low_entropy(512);
        let initial = SecondOrderAutomaton::new(RULE_30, init_curr, init_prev);

        let mut ca = initial.clone();
        ca.evolve_forward(1_000);
        assert!(ca.phase_space_hamming_distance(&initial) > 300);
        ca.reverse_time();
        ca.evolve_forward(1_000);
        ca.reverse_time();
        assert_eq!(ca.phase_space_hamming_distance(&initial), 0);

        let initial_110 = SecondOrderAutomaton::new(
            RULE_110,
            BitRow::structured_low_entropy(512),
            BitRow::single_seed(512, 0),
        );
        let mut ca_110 = initial_110.clone();
        ca_110.evolve_forward(1_000);
        ca_110.evolve_backward(1_000);
        assert_eq!(ca_110, initial_110);

        let initial_gas = HppGas::chamber_expansion(64, 64, 0x9988_7766);
        let particles = initial_gas.total_particles();
        let mut gas = initial_gas.clone();
        gas.evolve_forward(64);
        assert_eq!(gas.total_particles(), particles);
        assert!(gas.hamming_distance(&initial_gas) > 500);
        gas.reverse_time();
        gas.evolve_forward(64);
        gas.reverse_time();
        assert_eq!(gas.hamming_distance(&initial_gas), 0);
        assert_eq!(gas, initial_gas);

        // Verify fast register 4x4 torus step matches HppGas SWAR step across sampled states
        for rule in [MargolusRule::HppGas, MargolusRule::Critters] {
            let mut ref_gas = HppGas::with_rule(4, 4, rule);
            for s in (0u16..=u16::MAX).step_by(17) {
                ref_gas.reset_u16_torus4x4(s);
                ref_gas.step_forward();
                assert_eq!(
                    HppGas::step_u16_torus4x4_fast(s, rule),
                    ref_gas.to_u16_torus4x4()
                );
            }
        }

        // Verify 0-step and >64-step bijection on a 64-cell ring
        let init_64 = SecondOrderAutomaton::new(
            RULE_30,
            BitRow::from_u64_ring(0x8000_0000_0000_0001, 64),
            BitRow::structured_low_entropy(64),
        );
        for steps in [0usize, 1, 64, 65, 200] {
            let mut ca64 = init_64.clone();
            ca64.evolve_forward(steps);
            ca64.evolve_backward(steps);
            assert_eq!(ca64.phase_space_hamming_distance(&init_64), 0);
        }
    }
}
