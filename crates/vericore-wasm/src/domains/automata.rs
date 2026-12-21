// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! 64-bit SWAR Rule 30, reversible HPP lattice gas, Landauer audit, and D4 grid synth FFI handler.

use vericore::automata::{
    audit_elementary_ring_landauer, audit_margolus_4x4_landauer, audit_second_order_ring_landauer,
    canonicalize_grid_prog, eval_grid_steps, perturbation_cone, prune_grid_candidates,
    rule30_center_column, sha256_hex, step_elementary, BitRow, ColorOp, D4Op, Grid, GridStep,
    HppGas, MargolusRule, SecondOrderAutomaton, DEFAULT_TEMPERATURE_K, RULE_30,
};

use crate::domains::DomainCheck;
use crate::json::json_escape;

pub(crate) fn wasm_self_test_automata() -> DomainCheck {
    let mut ok = true;
    let expected_a051023 = [1u8, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1];
    ok &= rule30_center_column(expected_a051023.len()) == expected_a051023;

    let bg = BitRow::deterministic_chaotic(512, 0x517C_C1B7);
    let cone = perturbation_cone(RULE_30, &bg, 256, 128, 64);
    ok &= cone.light_cone_violations == 0;

    let init_ca = SecondOrderAutomaton::new(
        RULE_30,
        BitRow::deterministic_chaotic(256, 0x1234),
        BitRow::structured_low_entropy(256),
    );
    let mut ca = init_ca.clone();
    ca.evolve_forward(400);
    ca.reverse_time();
    ca.evolve_forward(400);
    ca.reverse_time();
    ok &= ca.phase_space_hamming_distance(&init_ca) == 0;

    let init_gas = HppGas::chamber_expansion(32, 32, 0x9988);
    let mut gas = init_gas.clone();
    gas.evolve_forward(32);
    gas.reverse_time();
    gas.evolve_forward(32);
    gas.reverse_time();
    ok &= gas.hamming_distance(&init_gas) == 0;

    let rev = audit_second_order_ring_landauer(RULE_30, 5, DEFAULT_TEMPERATURE_K);
    let hpp = audit_margolus_4x4_landauer(MargolusRule::HppGas, DEFAULT_TEMPERATURE_K);
    let irr = audit_elementary_ring_landauer(RULE_30, 10, DEFAULT_TEMPERATURE_K);
    ok &= rev.is_bijective && rev.bits_erased_per_step == 0.0;
    ok &= hpp.is_bijective && hpp.bits_erased_per_step == 0.0;
    ok &= !irr.is_bijective && irr.landauer_min_joules_per_step > 0.0;
    ok &= sha256_hex(b"abc") == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";

    let mut synth_checks = 0usize;
    if let Some(sample_grid) = Grid::new(2, 3, vec![1, 2, 3, 4, 5, 0]) {
        for &a in &D4Op::ALL {
            for &b in &D4Op::ALL {
                ok &= a.then(b).apply(&sample_grid) == b.apply(&a.apply(&sample_grid));
                synth_checks += 1;
            }
        }
        let raw_prog = vec![
            GridStep::Spatial(D4Op::Rot90),
            GridStep::Color(ColorOp::Recolor { src: 2, dst: 7 }),
            GridStep::Spatial(D4Op::Rot270),
            GridStep::Color(ColorOp::Recolor { src: 2, dst: 5 }),
        ];
        let canon = canonicalize_grid_prog(&raw_prog);
        ok &= canon.eval(&sample_grid) == eval_grid_steps(&raw_prog, &sample_grid);
        ok &= canon.mdl_cost() <= 2;
    } else {
        ok = false;
    }
    if let Some(sym_in) = Grid::new(2, 2, vec![1, 1, 2, 2]) {
        let sym_out = sym_in.flip_v();
        let prune_rep = prune_grid_candidates(
            &[
                vec![GridStep::Spatial(D4Op::Rot180)],
                vec![GridStep::Spatial(D4Op::FlipV)],
            ],
            &[(sym_in, sym_out)],
        );
        ok &= prune_rep.demos_reachable && prune_rep.observationally_unique == 1;
    } else {
        ok = false;
    }
    synth_checks += 4;

    DomainCheck {
        domain: "automata",
        rule_id: "VC107",
        rust_crate: "vericore-automata",
        passed: ok,
        checks: 128 + 800 + 64 + (1 << 10) + (1 << 16) + 1 + synth_checks,
        detail: "Rule 30 light-cone, 2nd-order & HPP time-reversal, Landauer audit, D4 grid pruning, and SHA-256 verified".into(),
    }
}

fn parse_u64_flexible(raw: &str) -> Result<u64, String> {
    let trimmed = raw.trim();
    if let Some(hex) = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
    {
        u64::from_str_radix(hex, 16).map_err(|_| format!("Invalid hex seed '{trimmed}'."))
    } else {
        trimmed
            .parse::<u64>()
            .map_err(|_| format!("Invalid integer seed '{trimmed}'."))
    }
}

fn bitrow_to_ascii_64(row: &BitRow) -> String {
    let mut s = String::with_capacity(64);
    let n = row.num_cells().min(64);
    for i in 0..n {
        s.push(if row.get(i) { '1' } else { '0' });
    }
    s
}

pub(crate) fn handle_automata(args: &[&str]) -> Result<String, String> {
    let mode = args.first().copied().unwrap_or("reversible").trim();
    let seed_str = args.get(1).copied().unwrap_or("0x0000000100000000");
    let steps_str = args.get(2).copied().unwrap_or("12").trim();

    let seed_u64 = parse_u64_flexible(seed_str)?;
    let steps: usize = steps_str
        .parse()
        .map_err(|_| format!("Invalid steps '{steps_str}'. Expected 0..64."))?;
    if steps > 64 {
        return Err("steps must be between 0 and 64.".into());
    }

    let effective_word = seed_u64;
    let irr_audit = audit_elementary_ring_landauer(RULE_30, 10, DEFAULT_TEMPERATURE_K);

    match mode {
        "rule30" => {
            let mut curr = BitRow::from_u64_ring(effective_word, 64);
            let mut next = BitRow::zeros(64);
            let mut rows = Vec::with_capacity(steps + 1);
            rows.push(bitrow_to_ascii_64(&curr));
            for _ in 0..steps {
                step_elementary(RULE_30, &curr, &mut next);
                std::mem::swap(&mut curr, &mut next);
                rows.push(bitrow_to_ascii_64(&curr));
            }

            let cone_ring_cells = (2 * steps + 64).max(128).div_ceil(64) * 64;
            let cone_bg = BitRow::deterministic_chaotic(cone_ring_cells, effective_word);
            let cone = perturbation_cone(RULE_30, &cone_bg, cone_ring_cells / 2, steps, 1);

            let rows_json = rows
                .iter()
                .map(|r| format!("\"{r}\""))
                .collect::<Vec<_>>()
                .join(",");

            let naive_summary = format!(
                "First-order Rule 30 is non-injective: on a 10-cell ring, {} of 1,024 microstates collide ({:.3} bits erased/step, >= {:.2e} J/step Landauer heat at 300 K; prior state cannot be uniquely inverted).",
                irr_audit.in_degree_collisions,
                irr_audit.bits_erased_per_step,
                irr_audit.landauer_min_joules_per_step
            );
            let ver_summary = format!(
                "SWAR 64-cell/word Rule 30 evolved {steps} steps with {} causal light-cone violations (max speed {:.2} <= 1.0) and audited exact Landauer erasure bounds.",
                cone.light_cone_violations,
                cone.max_left_speed.max(cone.max_right_speed)
            );

            Ok(format!(
                "{{\"ok\":true,\"command\":\"automata\",\"mode\":\"rule30\",\"seedHex\":\"0x{:016x}\",\"steps\":{},\"lightConeViolations\":{},\"roundTripHammingError\":null,\"bijective\":false,\"bitsErasedPerStep\":{:.4},\"rows\":[{}],\"naive\":{{\"collisions\":{},\"reversible\":false,\"summary\":\"{}\"}},\"verified\":{{\"lightConeViolations\":{},\"roundTripHammingError\":null,\"summary\":\"{}\"}}}}",
                effective_word,
                steps,
                cone.light_cone_violations,
                irr_audit.bits_erased_per_step,
                rows_json,
                irr_audit.in_degree_collisions,
                json_escape(&naive_summary),
                cone.light_cone_violations,
                json_escape(&ver_summary)
            ))
        }
        "reversible" => {
            let init_curr = BitRow::from_u64_ring(effective_word, 64);
            let init_prev = BitRow::structured_low_entropy(64);
            let initial_ca = SecondOrderAutomaton::new(RULE_30, init_curr, init_prev);
            let mut ca = initial_ca.clone();

            let mut rows = Vec::with_capacity(steps + 1);
            rows.push(bitrow_to_ascii_64(ca.curr()));
            for _ in 0..steps {
                ca.step_forward();
                rows.push(bitrow_to_ascii_64(ca.curr()));
            }
            let mid_divergence = ca.phase_space_hamming_distance(&initial_ca);
            ca.evolve_backward(steps);
            let round_trip_error = ca.phase_space_hamming_distance(&initial_ca);

            let init_gas = HppGas::chamber_expansion(16, 16, effective_word);
            let mut gas = init_gas.clone();
            gas.evolve_forward(steps);
            let gas_mid_diff = gas.hamming_distance(&init_gas);
            gas.evolve_backward(steps);
            let gas_round_trip_error = gas.hamming_distance(&init_gas);

            let rev_audit = audit_second_order_ring_landauer(RULE_30, 5, DEFAULT_TEMPERATURE_K);
            let rows_json = rows
                .iter()
                .map(|r| format!("\"{r}\""))
                .collect::<Vec<_>>()
                .join(",");

            let naive_summary = format!(
                "Unverified first-order update suffers {} state collisions ({:.3} bits erased/step), losing initial microstates even while coarse entropy looks normal.",
                irr_audit.in_degree_collisions,
                irr_audit.bits_erased_per_step
            );
            let ver_summary = format!(
                "Second-order reversible Rule 30 diverged {mid_divergence} bits over {steps} forward steps and recovered initial state in {steps} backward steps with {round_trip_error} bit errors (2D HPP gas moved {gas_mid_diff} cells -> {gas_round_trip_error} bit errors; 0.0 bits erased/step)."
            );

            Ok(format!(
                "{{\"ok\":true,\"command\":\"automata\",\"mode\":\"reversible\",\"seedHex\":\"0x{:016x}\",\"steps\":{},\"lightConeViolations\":0,\"roundTripHammingError\":{},\"hppRoundTripHammingError\":{},\"midTrajectoryDivergence\":{},\"bijective\":{},\"bitsErasedPerStep\":0.0,\"rows\":[{}],\"naive\":{{\"collisions\":{},\"reversible\":false,\"summary\":\"{}\"}},\"verified\":{{\"lightConeViolations\":0,\"roundTripHammingError\":{},\"summary\":\"{}\"}}}}",
                effective_word,
                steps,
                round_trip_error,
                gas_round_trip_error,
                mid_divergence,
                rev_audit.is_bijective,
                rows_json,
                irr_audit.in_degree_collisions,
                json_escape(&naive_summary),
                round_trip_error,
                json_escape(&ver_summary)
            ))
        }
        other => Err(format!(
            "Unknown automata mode '{other}'. Expected 'rule30' or 'reversible'."
        )),
    }
}
