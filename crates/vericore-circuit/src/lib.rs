// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

//! Reversible and quantum computational-basis circuit optimizer mirroring
//! `CircuitVerify` and `Qiskit/qiskit#17753` (executing adjacent and commuting-wire
//! self-inverse cancellation for 1q/2q/3q `X`, `CX`, `SWAP`, `CCX`/Toffoli, and
//! `CSWAP`/Fredkin gates prior to 3-qubit gate unrolling).

/// Self-inverse reversible / quantum computational-basis gate over up to 64 wires.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Gate {
    /// Single-qubit Pauli-X (`NOT`) gate on `target`.
    X(u8),
    /// Two-qubit Controlled-NOT (`CX`) gate `(control, target)`.
    Cx(u8, u8),
    /// Two-qubit `SWAP` gate `(a, b)`.
    Swap(u8, u8),
    /// Three-qubit Toffoli (`CCX`) gate `(control1, control2, target)`.
    Ccx(u8, u8, u8),
    /// Three-qubit Fredkin (`CSWAP`) gate `(control, target1, target2)`.
    Cswap(u8, u8, u8),
}

impl Gate {
    /// Canonicalize symmetric wire operands (`Swap`, `Ccx` controls, `Cswap` targets).
    #[must_use]
    pub const fn canonical(self) -> Self {
        match self {
            Self::X(t) => Self::X(t),
            Self::Cx(c, t) => Self::Cx(c, t),
            Self::Swap(a, b) => {
                if a <= b {
                    Self::Swap(a, b)
                } else {
                    Self::Swap(b, a)
                }
            }
            Self::Ccx(c1, c2, t) => {
                if c1 <= c2 {
                    Self::Ccx(c1, c2, t)
                } else {
                    Self::Ccx(c2, c1, t)
                }
            }
            Self::Cswap(c, a, b) => {
                if a <= b {
                    Self::Cswap(c, a, b)
                } else {
                    Self::Cswap(c, b, a)
                }
            }
        }
    }
}

/// Check that every wire index of `gate` lies strictly below `num_wires <= 64`
/// and that multi-qubit wire operands are pairwise distinct.
#[must_use]
pub const fn is_well_formed(gate: Gate, num_wires: u8) -> bool {
    if num_wires > 64 {
        return false;
    }
    match gate {
        Gate::X(t) => t < num_wires,
        Gate::Cx(c, t) => c < num_wires && t < num_wires && c != t,
        Gate::Swap(a, b) => a < num_wires && b < num_wires && a != b,
        Gate::Ccx(c1, c2, t) => {
            c1 < num_wires && c2 < num_wires && t < num_wires && c1 != c2 && c1 != t && c2 != t
        }
        Gate::Cswap(c, a, b) => {
            c < num_wires && a < num_wires && b < num_wires && c != a && c != b && a != b
        }
    }
}

/// Check that every gate in `circuit` satisfies [`is_well_formed`] for `num_wires`.
#[must_use]
pub fn is_circuit_well_formed(circuit: &[Gate], num_wires: u8) -> bool {
    circuit.iter().all(|&g| is_well_formed(g, num_wires))
}

#[inline]
const fn wire_bit(w: u8) -> u64 {
    if w < 64 {
        1u64 << w
    } else {
        0
    }
}

/// Return the 64-bit wire footprint mask touched by `gate`.
#[must_use]
pub const fn wires_mask(gate: Gate) -> u64 {
    match gate {
        Gate::X(t) => wire_bit(t),
        Gate::Cx(c, t) => wire_bit(c) | wire_bit(t),
        Gate::Swap(a, b) => wire_bit(a) | wire_bit(b),
        Gate::Ccx(c1, c2, t) => wire_bit(c1) | wire_bit(c2) | wire_bit(t),
        Gate::Cswap(c, a, b) => wire_bit(c) | wire_bit(a) | wire_bit(b),
    }
}

/// Return `true` when `a` and `b` act on disjoint sets of wires (sufficient for exact commutation).
#[must_use]
pub const fn disjoint_wires(a: Gate, b: Gate) -> bool {
    is_well_formed(a, 64) && is_well_formed(b, 64) && (wires_mask(a) & wires_mask(b)) == 0
}

#[inline]
const fn swap_bits(state: u64, a: u8, b: u8) -> u64 {
    let diff = ((state >> a) ^ (state >> b)) & 1;
    state ^ ((diff << a) | (diff << b))
}

/// Evaluate a single well-formed `gate` on a 64-bit computational-basis state vector
/// (where qubit `w` is stored in bit `w`).
#[must_use]
pub const fn apply_gate(gate: Gate, state: u64) -> u64 {
    if !is_well_formed(gate, 64) {
        return state;
    }
    match gate {
        Gate::X(t) => state ^ (1u64 << t),
        Gate::Cx(c, t) => {
            if ((state >> c) & 1) != 0 {
                state ^ (1u64 << t)
            } else {
                state
            }
        }
        Gate::Swap(a, b) => swap_bits(state, a, b),
        Gate::Ccx(c1, c2, t) => {
            if ((state >> c1) & (state >> c2) & 1) != 0 {
                state ^ (1u64 << t)
            } else {
                state
            }
        }
        Gate::Cswap(c, a, b) => {
            if ((state >> c) & 1) != 0 {
                swap_bits(state, a, b)
            } else {
                state
            }
        }
    }
}

/// Evaluate a sequence of gates left-to-right on computational-basis state `state`.
#[must_use]
pub fn eval_circuit(circuit: &[Gate], mut state: u64) -> u64 {
    for &gate in circuit {
        state = apply_gate(gate, state);
    }
    state
}

#[inline]
const fn gates_self_inverse_match(a: Gate, b: Gate) -> bool {
    if !is_well_formed(a, 64) || !is_well_formed(b, 64) {
        return false;
    }
    match (a.canonical(), b.canonical()) {
        (Gate::X(t1), Gate::X(t2)) => t1 == t2,
        (Gate::Cx(c1, t1), Gate::Cx(c2, t2)) => c1 == c2 && t1 == t2,
        (Gate::Swap(a1, b1), Gate::Swap(a2, b2)) => a1 == a2 && b1 == b2,
        (Gate::Ccx(x1, y1, t1), Gate::Ccx(x2, y2, t2)) => x1 == x2 && y1 == y2 && t1 == t2,
        (Gate::Cswap(c1, a1, b1), Gate::Cswap(c2, a2, b2)) => c1 == c2 && a1 == a2 && b1 == b2,
        _ => false,
    }
}

fn cancel_pass_once(circuit: &[Gate]) -> Vec<Gate> {
    let mut out: Vec<Gate> = Vec::with_capacity(circuit.len());

    'outer: for &gate in circuit {
        if !is_well_formed(gate, 64) {
            out.push(gate);
            continue;
        }
        let mut idx = out.len();
        while idx > 0 {
            idx -= 1;
            let prev = out[idx];
            if gates_self_inverse_match(prev, gate) {
                out.remove(idx);
                continue 'outer;
            }
            if !disjoint_wires(prev, gate) {
                break;
            }
        }
        out.push(gate);
    }

    out
}

/// Optimize `circuit` by cancelling both adjacent and disjoint-wire-commuting self-inverse
/// 1q/2q/3q gates (`X`, `Cx`, `Swap`, `Ccx`/Toffoli, `Cswap`/Fredkin) to a fixed point
/// before 3-qubit unrolling (`Qiskit/qiskit#17753`).
#[must_use]
pub fn cancel_self_inverse_pass(circuit: &[Gate]) -> Vec<Gate> {
    let mut current = cancel_pass_once(circuit);
    loop {
        let next = cancel_pass_once(&current);
        if next.len() == current.len() {
            return next;
        }
        current = next;
    }
}

/// Decompose 3-qubit Fredkin (`Cswap(c, a, b)`) gates into `[Cx(b, a), Ccx(c, a, b), Cx(b, a)]`,
/// illustrating why cancelling 3-qubit self-inverse gates before `unroll_3q` reduces gate depth.
#[must_use]
pub fn unroll_fredkin_to_toffoli(circuit: &[Gate]) -> Vec<Gate> {
    let mut out = Vec::with_capacity(circuit.len());
    for &g in circuit {
        match g {
            Gate::Cswap(c, a, b) if is_well_formed(g, 64) => {
                out.push(Gate::Cx(b, a));
                out.push(Gate::Ccx(c, a, b));
                out.push(Gate::Cx(b, a));
            }
            other => out.push(other),
        }
    }
    out
}

fn eval_circuit_bitsliced_64(circuit: &[Gate], base_state: u64) -> [u64; 64] {
    let mut planes = [0u64; 64];
    planes[0] = 0xAAAA_AAAA_AAAA_AAAA;
    planes[1] = 0xCCCC_CCCC_CCCC_CCCC;
    planes[2] = 0xF0F0_F0F0_F0F0_F0F0;
    planes[3] = 0xFF00_FF00_FF00_FF00;
    planes[4] = 0xFFFF_0000_FFFF_0000;
    planes[5] = 0xFFFF_FFFF_0000_0000;
    for (w, slot) in planes.iter_mut().enumerate().take(16).skip(6) {
        if ((base_state >> w) & 1) != 0 {
            *slot = u64::MAX;
        }
    }
    for &gate in circuit {
        if !is_well_formed(gate, 64) {
            continue;
        }
        match gate {
            Gate::X(t) => {
                let ti = usize::from(t);
                planes[ti] = !planes[ti];
            }
            Gate::Cx(c, t) => {
                let ci = usize::from(c);
                let ti = usize::from(t);
                planes[ti] ^= planes[ci];
            }
            Gate::Swap(a, b) => {
                planes.swap(usize::from(a), usize::from(b));
            }
            Gate::Ccx(c1, c2, t) => {
                let m = planes[usize::from(c1)] & planes[usize::from(c2)];
                planes[usize::from(t)] ^= m;
            }
            Gate::Cswap(c, a, b) => {
                let ai = usize::from(a);
                let bi = usize::from(b);
                let diff = planes[usize::from(c)] & (planes[ai] ^ planes[bi]);
                planes[ai] ^= diff;
                planes[bi] ^= diff;
            }
        }
    }
    planes
}

/// Verify exhaustive computational-basis truth-table equivalence across all `2^num_wires` states
/// (`num_wires <= 16`).
#[must_use]
pub fn circuits_truth_table_equivalent(a: &[Gate], b: &[Gate], num_wires: u8) -> bool {
    assert!(num_wires <= 16, "truth-table check supports up to 16 wires");
    let total_states = 1u64 << num_wires;
    if num_wires < 6 {
        for state in 0..total_states {
            if eval_circuit(a, state) != eval_circuit(b, state) {
                return false;
            }
        }
        return true;
    }

    let mut base_state = 0u64;
    while base_state < total_states {
        if eval_circuit_bitsliced_64(a, base_state) != eval_circuit_bitsliced_64(b, base_state) {
            return false;
        }
        base_state += 64;
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exhaustive_8_qubit_self_inverse_and_fredkin_decomposition() {
        let samples = [
            Gate::X(0),
            Gate::X(7),
            Gate::Cx(0, 7),
            Gate::Cx(5, 2),
            Gate::Swap(1, 6),
            Gate::Ccx(0, 3, 7),
            Gate::Cswap(2, 4, 7),
        ];

        for &g in &samples {
            assert!(is_well_formed(g, 8));
            for state in 0u64..256 {
                assert_eq!(apply_gate(g, apply_gate(g, state)), state);
            }
        }

        // Fredkin == CX(b,a) * CCX(c,a,b) * CX(b,a) on all 256 8-qubit basis states
        let fredkin = [Gate::Cswap(1, 3, 6)];
        let unrolled = unroll_fredkin_to_toffoli(&fredkin);
        assert_eq!(unrolled.len(), 3);
        assert!(circuits_truth_table_equivalent(&fredkin, &unrolled, 8));
        assert!(!circuits_truth_table_equivalent(
            &fredkin,
            &[Gate::Cx(3, 6)],
            8
        ));
    }

    #[test]
    fn qiskit_17753_init_stage_3q_toffoli_fredkin_commuting_cancellation() {
        // Two Toffoli gates (with swapped control order) and two Fredkin gates (with swapped
        // targets) separated by disjoint single- and two-qubit operations on wires 5, 6, 7.
        let circuit = [
            Gate::Ccx(0, 1, 2),
            Gate::X(5),
            Gate::Cswap(3, 4, 7),
            Gate::Cx(5, 6),
            Gate::Ccx(1, 0, 2),
            Gate::Cswap(3, 7, 4),
            Gate::Cx(5, 6),
        ];
        assert!(is_circuit_well_formed(&circuit, 8));

        let optimized = cancel_self_inverse_pass(&circuit);
        // Both 3q pairs and the commuting CX(5,6) pair cancel, leaving only `[Gate::X(5)]`.
        assert_eq!(optimized, vec![Gate::X(5)]);
        assert!(circuits_truth_table_equivalent(&circuit, &optimized, 8));
    }

    #[test]
    fn overlapping_wire_barriers_and_control_target_asymmetry_never_mis_cancel() {
        // Overlapping intermediate wire 0 blocks Toffoli cancellation
        let blocked = [Gate::Ccx(0, 1, 2), Gate::X(0), Gate::Ccx(0, 1, 2)];
        assert_eq!(cancel_self_inverse_pass(&blocked), blocked);

        // Disjoint intermediate wire 3 commutes and allows Toffoli cancellation
        let disjoint = [Gate::Ccx(0, 1, 2), Gate::X(3), Gate::Ccx(0, 1, 2)];
        assert_eq!(cancel_self_inverse_pass(&disjoint), vec![Gate::X(3)]);
        assert!(circuits_truth_table_equivalent(&disjoint, &[Gate::X(3)], 4));

        // CCX is symmetric in controls (0, 1) ONLY, NOT in target (2 vs 1)
        assert!(cancel_self_inverse_pass(&[Gate::Ccx(0, 1, 2), Gate::Ccx(1, 0, 2)]).is_empty());
        let diff_ccx_target = [Gate::Ccx(0, 1, 2), Gate::Ccx(0, 2, 1)];
        assert_eq!(cancel_self_inverse_pass(&diff_ccx_target), diff_ccx_target);
        assert!(!circuits_truth_table_equivalent(&diff_ccx_target, &[], 3));

        // CSWAP is symmetric in targets (1, 2) ONLY, NOT in control (0 vs 1)
        assert!(cancel_self_inverse_pass(&[Gate::Cswap(0, 1, 2), Gate::Cswap(0, 2, 1)]).is_empty());
        let diff_cswap_ctrl = [Gate::Cswap(0, 1, 2), Gate::Cswap(1, 0, 2)];
        assert_eq!(cancel_self_inverse_pass(&diff_cswap_ctrl), diff_cswap_ctrl);
        assert!(!circuits_truth_table_equivalent(&diff_cswap_ctrl, &[], 3));
    }

    #[test]
    fn exhaustive_8_qubit_truth_table_equivalence_across_400_random_circuits() {
        fn next_u64(seed: &mut u64) -> u64 {
            *seed = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = *seed;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        }

        fn pick_distinct_3(seed: &mut u64) -> (u8, u8, u8) {
            let a = (next_u64(seed) % 8) as u8;
            let mut b = (next_u64(seed) % 8) as u8;
            while b == a {
                b = (next_u64(seed) % 8) as u8;
            }
            let mut c = (next_u64(seed) % 8) as u8;
            while c == a || c == b {
                c = (next_u64(seed) % 8) as u8;
            }
            (a, b, c)
        }

        let mut seed = 0x2026_1219_1775_3001u64;

        for _ in 0..400 {
            let mut circuit = Vec::with_capacity(24);
            for _ in 0..14 {
                let (a, b, c) = pick_distinct_3(&mut seed);
                let gate = match next_u64(&mut seed) % 5 {
                    0 => Gate::X(a),
                    1 => Gate::Cx(a, b),
                    2 => Gate::Swap(a, b),
                    3 => Gate::Ccx(a, b, c),
                    _ => Gate::Cswap(a, b, c),
                };
                circuit.push(gate);
                // Frequently inject adjacent or disjoint-commuting inverse pairs.
                let mode = next_u64(&mut seed) % 4;
                if mode == 0 {
                    circuit.push(gate);
                } else if mode == 1 {
                    // Find a wire disjoint from `gate`
                    let mask = wires_mask(gate);
                    for w in 0..8u8 {
                        if (mask & (1u64 << w)) == 0 {
                            circuit.push(Gate::X(w));
                            break;
                        }
                    }
                    circuit.push(gate);
                }
            }

            assert!(is_circuit_well_formed(&circuit, 8));
            let optimized = cancel_self_inverse_pass(&circuit);
            assert!(optimized.len() <= circuit.len());
            assert_eq!(cancel_self_inverse_pass(&optimized), optimized);
            assert!(
                circuits_truth_table_equivalent(&circuit, &optimized, 8),
                "8-qubit truth-table mismatch!\norig={circuit:?}\nopt={optimized:?}"
            );
        }
    }
}
