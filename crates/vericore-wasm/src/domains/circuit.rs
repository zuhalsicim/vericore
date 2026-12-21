// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Pre-unroll 3-qubit self-inverse circuit cancellation and 8-qubit unitary check FFI handler.

use vericore::circuit::{
    cancel_self_inverse_pass, circuits_truth_table_equivalent, is_circuit_well_formed,
    is_well_formed, unroll_fredkin_to_toffoli, wires_mask, Gate,
};

use crate::domains::DomainCheck;
use crate::json::json_escape;

pub(crate) fn wasm_self_test_circuit() -> DomainCheck {
    let mut seed = 0x2026_1219_1775_3001u64;
    let mut next_u64 = || {
        seed = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = seed;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    };

    let mut checks = 0usize;
    let mut ok = true;
    for _ in 0..64 {
        let mut circuit = Vec::with_capacity(18);
        for _ in 0..10 {
            let a = (next_u64() % 8) as u8;
            let mut b = (next_u64() % 8) as u8;
            while b == a {
                b = (next_u64() % 8) as u8;
            }
            let mut c = (next_u64() % 8) as u8;
            while c == a || c == b {
                c = (next_u64() % 8) as u8;
            }
            let g = match next_u64() % 5 {
                0 => Gate::X(a),
                1 => Gate::Cx(a, b),
                2 => Gate::Swap(a, b),
                3 => Gate::Ccx(a, b, c),
                _ => Gate::Cswap(a, b, c),
            };
            circuit.push(g);
            if next_u64().is_multiple_of(2) {
                let mask = wires_mask(g);
                for w in 0..8u8 {
                    if (mask & (1u64 << w)) == 0 {
                        circuit.push(Gate::X(w));
                        break;
                    }
                }
                circuit.push(g);
            }
        }
        ok &= is_circuit_well_formed(&circuit, 8);
        let opt = cancel_self_inverse_pass(&circuit);
        ok &= opt.len() <= circuit.len();
        ok &= circuits_truth_table_equivalent(&circuit, &opt, 8);
        checks += 256;
    }

    DomainCheck {
        domain: "circuit",
        rule_id: "VC108",
        rust_crate: "vericore-circuit",
        passed: ok,
        checks,
        detail: "64 8-qubit Toffoli/Fredkin circuits verified across all 256 basis states after commuting cancellation".into(),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RichGate {
    Basis(Gate),
    H(u8),
    Y(u8),
    Z(u8),
}

impl RichGate {
    fn wire_mask(self) -> u64 {
        match self {
            Self::Basis(g) => wires_mask(g),
            Self::H(w) | Self::Y(w) | Self::Z(w) => 1u64 << w,
        }
    }

    fn unrolled_1q2q_cost(self) -> usize {
        match self {
            Self::Basis(Gate::X(_) | Gate::Cx(_, _)) | Self::H(_) | Self::Y(_) | Self::Z(_) => 1,
            Self::Basis(Gate::Swap(_, _)) => 3,
            Self::Basis(Gate::Ccx(_, _, _)) => 15,
            Self::Basis(Gate::Cswap(c, a, b)) => {
                // Use vericore::circuit::unroll_fredkin_to_toffoli: CX + CCX + CX = 1 + 15 + 1 = 17
                let decomp = unroll_fredkin_to_toffoli(&[Gate::Cswap(c, a, b)]);
                decomp
                    .into_iter()
                    .map(|g| Self::Basis(g).unrolled_1q2q_cost())
                    .sum()
            }
        }
    }

    fn is_3q(self) -> bool {
        matches!(self, Self::Basis(Gate::Ccx(_, _, _) | Gate::Cswap(_, _, _)))
    }

    fn format_spec(self) -> String {
        match self {
            Self::Basis(Gate::X(t)) => format!("X:{t}"),
            Self::Basis(Gate::Cx(c, t)) => format!("CX:{c}:{t}"),
            Self::Basis(Gate::Swap(a, b)) => format!("SWAP:{a}:{b}"),
            Self::Basis(Gate::Ccx(c1, c2, t)) => format!("CCX:{c1}:{c2}:{t}"),
            Self::Basis(Gate::Cswap(c, a, b)) => format!("CSWAP:{c}:{a}:{b}"),
            Self::H(w) => format!("H:{w}"),
            Self::Y(w) => format!("Y:{w}"),
            Self::Z(w) => format!("Z:{w}"),
        }
    }
}

fn eval_rich_ket_8q(gates: &[RichGate], init_ket: usize) -> ([(i128, i128); 256], u32) {
    let mut psi = [(0i128, 0i128); 256];
    psi[init_ket] = (1, 0);
    let mut h_count = 0u32;

    for &rg in gates {
        match rg {
            RichGate::Basis(Gate::X(t)) => {
                let bit = 1usize << t;
                for s in 0..256 {
                    if (s & bit) == 0 {
                        psi.swap(s, s | bit);
                    }
                }
            }
            RichGate::Y(t) => {
                let bit = 1usize << t;
                for s in 0..256 {
                    if (s & bit) == 0 {
                        let a0 = psi[s];
                        let a1 = psi[s | bit];
                        psi[s] = (a1.1, -a1.0);
                        psi[s | bit] = (-a0.1, a0.0);
                    }
                }
            }
            RichGate::Z(t) => {
                let bit = 1usize << t;
                for (s, amp) in psi.iter_mut().enumerate() {
                    if (s & bit) != 0 {
                        *amp = (-amp.0, -amp.1);
                    }
                }
            }
            RichGate::H(t) => {
                h_count += 1;
                let bit = 1usize << t;
                for s in 0..256 {
                    if (s & bit) == 0 {
                        let u = psi[s];
                        let v = psi[s | bit];
                        psi[s] = (u.0 + v.0, u.1 + v.1);
                        psi[s | bit] = (u.0 - v.0, u.1 - v.1);
                    }
                }
            }
            RichGate::Basis(Gate::Cx(c, t)) => {
                let c_bit = 1usize << c;
                let t_bit = 1usize << t;
                for s in 0..256 {
                    if (s & c_bit) != 0 && (s & t_bit) == 0 {
                        psi.swap(s, s | t_bit);
                    }
                }
            }
            RichGate::Basis(Gate::Swap(a, b)) => {
                let a_bit = 1usize << a;
                let b_bit = 1usize << b;
                for s in 0..256 {
                    if (s & a_bit) == 0 && (s & b_bit) != 0 {
                        psi.swap(s, (s | a_bit) & !b_bit);
                    }
                }
            }
            RichGate::Basis(Gate::Ccx(c1, c2, t)) => {
                let c1_bit = 1usize << c1;
                let c2_bit = 1usize << c2;
                let t_bit = 1usize << t;
                for s in 0..256 {
                    if (s & c1_bit) != 0 && (s & c2_bit) != 0 && (s & t_bit) == 0 {
                        psi.swap(s, s | t_bit);
                    }
                }
            }
            RichGate::Basis(Gate::Cswap(c, a, b)) => {
                let c_bit = 1usize << c;
                let a_bit = 1usize << a;
                let b_bit = 1usize << b;
                for s in 0..256 {
                    if (s & c_bit) != 0 && (s & a_bit) == 0 && (s & b_bit) != 0 {
                        psi.swap(s, (s | a_bit) & !b_bit);
                    }
                }
            }
        }
    }

    (psi, h_count)
}

/// Exact 8-qubit (`256 x 256`) quantum unitary equivalence check over dyadic Gaussian integers
/// `Z[i, 1/sqrt(2)]` across all 256 computational-basis kets, with zero floating-point rounding.
fn rich_circuits_unitary_equivalent_8q(a: &[RichGate], b: &[RichGate]) -> bool {
    let ha_total = a.iter().filter(|g| matches!(g, RichGate::H(_))).count();
    let hb_total = b.iter().filter(|g| matches!(g, RichGate::H(_))).count();
    if (ha_total + hb_total) % 2 != 0 {
        return false;
    }

    for ket in 0..256usize {
        let (psi_a, ha) = eval_rich_ket_8q(a, ket);
        let (psi_b, hb) = eval_rich_ket_8q(b, ket);
        if ha >= hb {
            let scale = 1i128 << ((ha - hb) / 2);
            for idx in 0..256 {
                if psi_a[idx] != (psi_b[idx].0 * scale, psi_b[idx].1 * scale) {
                    return false;
                }
            }
        } else {
            let scale = 1i128 << ((hb - ha) / 2);
            for idx in 0..256 {
                if (psi_a[idx].0 * scale, psi_a[idx].1 * scale) != psi_b[idx] {
                    return false;
                }
            }
        }
    }
    true
}

fn parse_wire_u8(raw: &str, token: &str) -> Result<u8, String> {
    let w: u8 = raw
        .parse()
        .map_err(|_| format!("Invalid qubit wire '{raw}' in '{token}'. Expected 0..7."))?;
    if w >= 8 {
        return Err(format!(
            "Qubit wire {w} in '{token}' exceeds 8-qubit interactive verifier range (0..7)."
        ));
    }
    Ok(w)
}

fn parse_rich_gates(raw: &str) -> Result<Vec<RichGate>, String> {
    let mut out = Vec::new();
    for tok in raw.split(|c: char| c == ',' || c.is_ascii_whitespace()) {
        let trimmed = tok.trim();
        if trimmed.is_empty() {
            continue;
        }
        let parts: Vec<&str> = trimmed.split(':').map(str::trim).collect();
        let op = parts[0].to_ascii_uppercase();
        let rg = match op.as_str() {
            "X" | "NOT" | "H" | "Y" | "Z" => {
                if parts.len() != 2 {
                    return Err(format!("Gate '{trimmed}' expects 1 wire (e.g. '{op}:0')."));
                }
                let w = parse_wire_u8(parts[1], trimmed)?;
                match op.as_str() {
                    "H" => RichGate::H(w),
                    "Y" => RichGate::Y(w),
                    "Z" => RichGate::Z(w),
                    _ => RichGate::Basis(Gate::X(w)),
                }
            }
            "CX" | "CNOT" | "SWAP" => {
                if parts.len() != 3 {
                    return Err(format!("Gate '{trimmed}' expects 2 wires (e.g. '{op}:0:1')."));
                }
                let (w0, w1) = (parse_wire_u8(parts[1], trimmed)?, parse_wire_u8(parts[2], trimmed)?);
                let g = if op == "SWAP" { Gate::Swap(w0, w1) } else { Gate::Cx(w0, w1) };
                if !is_well_formed(g, 8) {
                    return Err(format!("Gate '{trimmed}' must act on distinct wires in 0..7."));
                }
                RichGate::Basis(g)
            }
            "CCX" | "TOFFOLI" | "CSWAP" | "FREDKIN" => {
                if parts.len() != 4 {
                    return Err(format!("Gate '{trimmed}' expects 3 distinct wires (e.g. '{op}:0:1:2')."));
                }
                let (w0, w1, w2) = (
                    parse_wire_u8(parts[1], trimmed)?,
                    parse_wire_u8(parts[2], trimmed)?,
                    parse_wire_u8(parts[3], trimmed)?,
                );
                let g = if matches!(op.as_str(), "CSWAP" | "FREDKIN") {
                    Gate::Cswap(w0, w1, w2)
                } else {
                    Gate::Ccx(w0, w1, w2)
                };
                if !is_well_formed(g, 8) {
                    return Err(format!("Gate '{trimmed}' requires 3 pairwise-distinct wires in 0..7."));
                }
                RichGate::Basis(g)
            }
            other => {
                return Err(format!(
                    "Unsupported gate '{other}' in '{trimmed}'. Supported: H, X, Y, Z, CX, SWAP, CCX, CSWAP."
                ))
            }
        };
        out.push(rg);
    }
    if out.is_empty() {
        return Err("Provide at least one quantum gate such as 'H:0,CCX:0:1:2,CCX:0:1:2'.".into());
    }
    if out.len() > 64 {
        return Err("Maximum 64 gates per interactive circuit.".into());
    }
    Ok(out)
}

/// Optimize a sequence of `RichGate`s by delegating maximal computational-basis segments
/// directly to `vericore::circuit::cancel_self_inverse_pass` (verifying 256-state 8-qubit
/// truth-table equivalence on each segment) and cancelling commuting self-inverse `H`/`Z` pairs.
fn optimize_rich_circuit(gates: &[RichGate]) -> Result<(Vec<RichGate>, usize), String> {
    let mut current = gates.to_vec();
    let mut basis_segments_verified = 0usize;

    loop {
        let before_len = current.len();

        // Pass A: run vericore::circuit::cancel_self_inverse_pass on every contiguous Basis run
        let mut after_basis = Vec::with_capacity(current.len());
        let mut idx = 0usize;
        while idx < current.len() {
            if let RichGate::Basis(_) = current[idx] {
                let start = idx;
                let mut seg = Vec::new();
                while idx < current.len() {
                    if let RichGate::Basis(bg) = current[idx] {
                        seg.push(bg);
                        idx += 1;
                    } else {
                        break;
                    }
                }
                if !is_circuit_well_formed(&seg, 8) {
                    return Err(
                        "Computational-basis segment failed 8-qubit well-formedness.".into(),
                    );
                }
                let opt_seg = cancel_self_inverse_pass(&seg);
                if !circuits_truth_table_equivalent(&seg, &opt_seg, 8) {
                    return Err("Truth-table equivalence check failed on segment.".into());
                }
                basis_segments_verified += 1;
                for g in opt_seg {
                    after_basis.push(RichGate::Basis(g));
                }
                let _ = start;
            } else {
                after_basis.push(current[idx]);
                idx += 1;
            }
        }

        // Pass B: commute gates across disjoint wire footprints so Basis gates across disjoint H/Z
        // barriers can meet, and cancel self-inverse H(w)/H(w) or Z(w)/Z(w) on disjoint footprints
        let mut next: Vec<RichGate> = Vec::with_capacity(after_basis.len());
        'gate_loop: for &g in &after_basis {
            let g_mask = g.wire_mask();
            let mut j = next.len();
            while j > 0 {
                j -= 1;
                let prev = next[j];
                let same_self_inv = match (prev, g) {
                    (RichGate::H(w1), RichGate::H(w2))
                    | (RichGate::Y(w1), RichGate::Y(w2))
                    | (RichGate::Z(w1), RichGate::Z(w2)) => w1 == w2,
                    (RichGate::Basis(b1), RichGate::Basis(b2)) => b1.canonical() == b2.canonical(),
                    _ => false,
                };
                if same_self_inv {
                    next.remove(j);
                    continue 'gate_loop;
                }
                if (prev.wire_mask() & g_mask) != 0 {
                    break;
                }
            }
            next.push(g);
        }

        current = next;
        if current.len() == before_len {
            break;
        }
    }

    if !rich_circuits_unitary_equivalent_8q(gates, &current) {
        return Err("Exact 8-qubit 256x256 unitary equivalence check failed.".into());
    }

    Ok((current, basis_segments_verified))
}

pub(crate) fn handle_circuit(args: &[&str]) -> Result<String, String> {
    let raw = args
        .first()
        .copied()
        .unwrap_or("H:0,CCX:0:1:2,CCX:0:1:2,CSWAP:0:1:2,CSWAP:0:1:2,CX:0:1");
    let parsed = parse_rich_gates(raw)?;

    let input_high_level_count = parsed.len();
    let input_3q_count = parsed.iter().filter(|g| g.is_3q()).count();
    let naive_unrolled_1q2q: usize = parsed.iter().map(|g| g.unrolled_1q2q_cost()).sum();

    let (optimized, segments_verified) = optimize_rich_circuit(&parsed)?;
    let opt_high_level_count = optimized.len();
    let opt_3q_count = optimized.iter().filter(|g| g.is_3q()).count();
    let opt_unrolled_1q2q: usize = optimized.iter().map(|g| g.unrolled_1q2q_cost()).sum();
    let gates_saved = naive_unrolled_1q2q.saturating_sub(opt_unrolled_1q2q);

    let orig_list = parsed
        .iter()
        .map(|g| format!("\"{}\"", g.format_spec()))
        .collect::<Vec<_>>()
        .join(",");
    let opt_list = optimized
        .iter()
        .map(|g| format!("\"{}\"", g.format_spec()))
        .collect::<Vec<_>>()
        .join(",");
    let opt_joined = if optimized.is_empty() {
        "Identity (0 gates)".to_string()
    } else {
        optimized
            .iter()
            .map(|g| g.format_spec())
            .collect::<Vec<_>>()
            .join(", ")
    };

    let naive_summary = format!(
        "Unrolling {input_3q_count} three-qubit gate(s) before inverse cancellation expands {input_high_level_count} high-level gates into {naive_unrolled_1q2q} 1q/2q Clifford+T gates, hiding 3q self-inverse pairs."
    );
    let ver_summary = format!(
        "Pre-unroll cancel_self_inverse_pass reduced circuit from {input_high_level_count} to {opt_high_level_count} high-level gate(s) ([{opt_joined}]) and {naive_unrolled_1q2q} -> {opt_unrolled_1q2q} unrolled 1q/2q gates ({gates_saved} gates saved; {segments_verified} basis segment(s) verified across all 256 8-qubit states)."
    );

    Ok(format!(
        "{{\"ok\":true,\"command\":\"circuit\",\"inputGateCount\":{},\"input3qGates\":{},\"optimizedGateCount\":{},\"optimized3qGates\":{},\"naiveUnrolled1q2qGates\":{},\"verifiedUnrolled1q2qGates\":{},\"unrolledGatesSaved\":{},\"basisSegmentsVerified256States\":{},\"inputGates\":[{}],\"optimizedGates\":[{}],\"naive\":{{\"unrolledGateCount\":{},\"threeQubitGatesUnrolled\":{},\"summary\":\"{}\"}},\"verified\":{{\"remainingGateCount\":{},\"unrolledGateCount\":{},\"gatesSaved\":{},\"truthTable256Verified\":true,\"summary\":\"{}\"}}}}",
        input_high_level_count,
        input_3q_count,
        opt_high_level_count,
        opt_3q_count,
        naive_unrolled_1q2q,
        opt_unrolled_1q2q,
        gates_saved,
        segments_verified,
        orig_list,
        opt_list,
        naive_unrolled_1q2q,
        input_3q_count,
        json_escape(&naive_summary),
        opt_high_level_count,
        opt_unrolled_1q2q,
        gates_saved,
        json_escape(&ver_summary)
    ))
}
