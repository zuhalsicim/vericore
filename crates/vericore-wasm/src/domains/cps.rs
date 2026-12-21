// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Exact 128-bit rational LDLT SOS Lyapunov and Whitney peg-jamming FFI handler.

use vericore::cps::{
    check_whitney_jamming_margin, eval_quadratic_form, parse_gram_matrix, verify_pd_ldlt,
    verify_psd_ldlt, LdltOutcome, QRat, ShieldSpec, Wrench,
};

use crate::domains::DomainCheck;
use crate::json::json_escape;

pub(crate) fn wasm_self_test_cps() -> DomainCheck {
    let mut checks = 0usize;
    let mut ok = true;
    let mut seed = 0x2026_1221_C950_1100u64;
    let mut next_i128 = |modulus: i128| -> i128 {
        seed = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = seed;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        let v = ((z ^ (z >> 31)) % (modulus as u64)) as i128;
        v - (modulus / 2)
    };

    for idx in 0..128usize {
        let n = (idx % 3) + 2;
        let strict = idx % 4 != 0;
        let mut l_mat = vec![vec![QRat::ZERO; n]; n];
        let mut d_vec = vec![QRat::ZERO; n];
        for i in 0..n {
            l_mat[i][i] = QRat::ONE;
            let num = if !strict && i + 1 == n {
                0
            } else {
                (next_i128(7).abs() % 4) + 1
            };
            d_vec[i] = QRat::new(num, (i as i128) + 1).unwrap_or(QRat::ONE);
            for cell in l_mat[i].iter_mut().take(i) {
                *cell = QRat::new(next_i128(7), 2).unwrap_or(QRat::ZERO);
            }
        }
        let mut gram = vec![vec![QRat::ZERO; n]; n];
        for i in 0..n {
            for j in 0..n {
                let mut acc = QRat::ZERO;
                for k in 0..=i.min(j) {
                    let term = l_mat[i][k]
                        .checked_mul(d_vec[k])
                        .and_then(|v| v.checked_mul(l_mat[j][k]))
                        .unwrap_or(QRat::ZERO);
                    acc = acc.checked_add(term).unwrap_or(QRat::ZERO);
                }
                gram[i][j] = acc;
            }
        }
        let res = if strict {
            verify_pd_ldlt(&gram)
        } else {
            verify_psd_ldlt(&gram)
        };
        ok &= matches!(res, Ok(LdltOutcome::Certified { .. }));
        checks += 1;
    }

    for k in 1..=64i128 {
        let scale = k * 1_000;
        let diag2 = QRat::new(scale - 1, scale).unwrap_or(QRat::ONE);
        let false_psd = vec![vec![QRat::ONE, QRat::ONE], vec![QRat::ONE, diag2]];
        if let Ok(LdltOutcome::Refuted {
            witness,
            quadratic_form_value,
            ..
        }) = verify_psd_ldlt(&false_psd)
        {
            ok &= quadratic_form_value.is_negative();
            ok &= eval_quadratic_form(&false_psd, &witness) == Ok(quadratic_form_value);
        } else {
            ok = false;
        }
        checks += 1;
    }

    if let Ok(shield) = ShieldSpec::new(
        QRat::parse("1/5").unwrap_or(QRat::ONE),
        QRat::from_int(5),
        QRat::from_int(12),
        QRat::from_int(2),
        QRat::from_int(40),
        QRat::from_int(20),
        QRat::from_int(50),
    ) {
        let mu = QRat::parse("1/5").unwrap_or(QRat::ONE);
        for _ in 0..128 {
            let raw_w = Wrench {
                fx: QRat::new(next_i128(91), 2).unwrap_or(QRat::ZERO),
                fz: QRat::new(next_i128(111), 2).unwrap_or(QRat::ONE),
                m_theta: QRat::new(next_i128(151), 2).unwrap_or(QRat::ZERO),
            };
            if let Ok(proj) = shield.project_shield(raw_w) {
                ok &= shield.is_safe_wrench(proj) == Ok(true);
                ok &= shield.project_shield(proj) == Ok(proj);
                let f1 = QRat::from_int(next_i128(41).abs() + 1);
                let f2 = QRat::from_int(next_i128(41).abs());
                let m_r = QRat::new(next_i128(31), 2).unwrap_or(QRat::ZERO);
                if let Ok(jam) = check_whitney_jamming_margin(mu, f1, f2, m_r, proj.fz) {
                    ok &= jam.no_jamming == jam.margin.is_positive();
                } else {
                    ok = false;
                }
            } else {
                ok = false;
            }
            checks += 2;
        }
    } else {
        ok = false;
    }

    DomainCheck {
        domain: "cps",
        rule_id: "VC110",
        rust_crate: "vericore-cps",
        passed: ok && checks == 448,
        checks,
        detail: "192 exact 128-bit rational LDLT Gram factorizations/refutations and 256 Whitney peg-shield checks verified".into(),
    }
}

pub(crate) fn handle_cps(args: &[&str]) -> Result<String, String> {
    let gram_spec = args
        .first()
        .copied()
        .unwrap_or("1, 1; 1, 999999/1000000")
        .trim();
    let wrench_spec = args.get(1).copied().unwrap_or("1/5, 30, 5, 8, 12").trim();

    let gram = parse_gram_matrix(gram_spec).map_err(|e| format!("Gram matrix error: {e}"))?;
    let dim = gram.len();

    let parts: Vec<&str> = wrench_spec.split(',').map(str::trim).collect();
    if parts.len() != 5 {
        return Err(
            "Expected 5 comma-separated Whitney parameters: 'mu, f1, f2, m_over_r, fz'.".into(),
        );
    }
    let mu = QRat::parse(parts[0]).map_err(|e| format!("Invalid mu: {e}"))?;
    let f1 = QRat::parse(parts[1]).map_err(|e| format!("Invalid f1: {e}"))?;
    let f2 = QRat::parse(parts[2]).map_err(|e| format!("Invalid f2: {e}"))?;
    let m_over_r = QRat::parse(parts[3]).map_err(|e| format!("Invalid m_over_r: {e}"))?;
    let fz = QRat::parse(parts[4]).map_err(|e| format!("Invalid fz: {e}"))?;

    let jam = check_whitney_jamming_margin(mu, f1, f2, m_over_r, fz)
        .map_err(|e| format!("Whitney jamming check error: {e}"))?;

    // Naive float PSD heuristic: diagonal >= -1e-5 and 2x2 trace/det within 1e-5 solver tolerance
    let mut min_diag_f64 = f64::INFINITY;
    for (i, row) in gram.iter().enumerate() {
        min_diag_f64 = min_diag_f64.min(row[i].to_f64());
    }
    let approx_det_2x2 = if dim >= 2 {
        gram[0][0].to_f64() * gram[1][1].to_f64() - gram[0][1].to_f64() * gram[1][0].to_f64()
    } else {
        gram[0][0].to_f64()
    };
    let naive_float_psd = min_diag_f64 >= -1.0e-5 && approx_det_2x2 >= -1.0e-5;
    let naive_box_ok = fz.to_f64() > 0.0
        && (f1.to_f64() - f2.to_f64()).abs() <= 40.0
        && m_over_r.to_f64().abs() <= 40.0;

    let ldlt = verify_psd_ldlt(&gram).map_err(|e| format!("LDLT error: {e}"))?;
    let (psd_certified, strict_pd, pivots_display, witness_display, qform_display) = match &ldlt {
        LdltOutcome::Certified {
            pivots,
            strictly_positive_definite,
            ..
        } => {
            let p_str = pivots
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ");
            (
                true,
                *strictly_positive_definite,
                format!("[{p_str}]"),
                "none".to_string(),
                ">= 0".to_string(),
            )
        }
        LdltOutcome::Refuted {
            pivot_index,
            pivot_value,
            witness,
            quadratic_form_value,
        } => {
            let w_str = witness
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ");
            (
                false,
                false,
                format!("d_{pivot_index} = {pivot_value}"),
                format!("[{w_str}]"),
                quadratic_form_value.to_string(),
            )
        }
    };

    let naive_summary = format!(
        "Float solver tolerance (1e-5) sees min_diag = {min_diag_f64:.6}, det_2x2 = {approx_det_2x2:.2e} -> float_psd = {naive_float_psd}; independent per-axis wrench box check = {naive_box_ok}."
    );
    let ver_summary = format!(
        "Exact 128-bit QRat LDLT on {dim}x{dim} Gram -> certified = {psd_certified} (pivots: {pivots_display}, witness: {witness_display}, x^T G x: {qform_display}); Whitney |mu*(f1-f2) + M/R| = {} vs Fz = {} (margin = {}, no_jamming = {}).",
        jam.demand, jam.axial_force, jam.margin, jam.no_jamming
    );

    Ok(format!(
        "{{\"ok\":true,\"command\":\"cps\",\"dimension\":{},\"naive\":{{\"floatPsdAccepted\":{},\"approxDet2x2\":{:.8},\"perAxisBoxAccepted\":{},\"summary\":\"{}\"}},\"verified\":{{\"psdCertified\":{},\"strictlyPositiveDefinite\":{},\"pivots\":\"{}\",\"witness\":\"{}\",\"quadraticForm\":\"{}\",\"whitneyDemand\":\"{}\",\"whitneyMargin\":\"{}\",\"whitneyNoJamming\":{},\"summary\":\"{}\"}}}}",
        dim,
        naive_float_psd,
        approx_det_2x2,
        naive_box_ok,
        json_escape(&naive_summary),
        psd_certified,
        strict_pd,
        json_escape(&pivots_display),
        json_escape(&witness_display),
        json_escape(&qform_display),
        jam.demand,
        jam.margin,
        jam.no_jamming,
        json_escape(&ver_summary),
    ))
}

fn format_qrat_ratio(q: QRat) -> String {
    format!("{}/{}", q.num(), q.den())
}

pub(crate) fn handle_ldlt_rpc(args: &[&str]) -> Result<String, String> {
    let strict_flag = args.first().copied().unwrap_or("0").trim();
    let require_strict_pd = match strict_flag {
        "1" | "true" | "yes" => true,
        "0" | "false" | "no" => false,
        other => {
            return Err(format!(
                "Invalid strict_pd flag '{other}'. Expected 0 or 1."
            ))
        }
    };
    let gram_spec = args
        .get(1)
        .copied()
        .ok_or_else(|| "Missing Gram matrix specification for ldlt.".to_string())?
        .trim();
    let gram = parse_gram_matrix(gram_spec).map_err(|e| format!("Gram matrix error: {e}"))?;
    let dim = gram.len();

    let psd_res = verify_psd_ldlt(&gram).map_err(|e| format!("LDLT error: {e}"))?;
    let primary_res = if require_strict_pd {
        verify_pd_ldlt(&gram).map_err(|e| format!("LDLT PD error: {e}"))?
    } else {
        psd_res.clone()
    };

    let is_psd = matches!(psd_res, LdltOutcome::Certified { .. });
    match primary_res {
        LdltOutcome::Certified {
            lower,
            pivots,
            strictly_positive_definite,
        } => {
            let l_json = lower
                .iter()
                .map(|row| {
                    let cells = row
                        .iter()
                        .map(|&c| format!("\"{}\"", format_qrat_ratio(c)))
                        .collect::<Vec<_>>()
                        .join(",");
                    format!("[{cells}]")
                })
                .collect::<Vec<_>>()
                .join(",");
            let d_json = pivots
                .iter()
                .map(|&p| format!("\"{}\"", format_qrat_ratio(p)))
                .collect::<Vec<_>>()
                .join(",");
            Ok(format!(
                "{{\"ok\":true,\"command\":\"ldlt\",\"backend\":\"vericore_rust\",\"dimension\":{dim},\"isPsd\":true,\"isStrictPd\":{strictly_positive_definite},\"lFactor\":[{l_json}],\"dDiag\":[{d_json}],\"violationWitness\":null,\"violationQuadraticValue\":null,\"reason\":\"\"}}"
            ))
        }
        LdltOutcome::Refuted {
            pivot_index,
            pivot_value,
            witness,
            quadratic_form_value,
        } => {
            let (l_json, d_json) = if let LdltOutcome::Certified { lower, pivots, .. } = &psd_res {
                let lj = lower
                    .iter()
                    .map(|row| {
                        let cells = row
                            .iter()
                            .map(|&c| format!("\"{}\"", format_qrat_ratio(c)))
                            .collect::<Vec<_>>()
                            .join(",");
                        format!("[{cells}]")
                    })
                    .collect::<Vec<_>>()
                    .join(",");
                let dj = pivots
                    .iter()
                    .map(|&p| format!("\"{}\"", format_qrat_ratio(p)))
                    .collect::<Vec<_>>()
                    .join(",");
                (lj, dj)
            } else {
                let mut id_rows = Vec::with_capacity(dim);
                let mut zero_d = Vec::with_capacity(dim);
                for r in 0..dim {
                    let mut cells = Vec::with_capacity(dim);
                    for c in 0..dim {
                        cells.push(if r == c { "\"1/1\"" } else { "\"0/1\"" });
                    }
                    id_rows.push(format!("[{}]", cells.join(",")));
                    zero_d.push("\"0/1\"");
                }
                (id_rows.join(","), zero_d.join(","))
            };
            let w_json = witness
                .iter()
                .map(|&w| format!("\"{}\"", format_qrat_ratio(w)))
                .collect::<Vec<_>>()
                .join(",");
            let q_str = format_qrat_ratio(quadratic_form_value);
            let reason = if is_psd && require_strict_pd {
                format!(
                    "Singular zero Schur pivot D[{pivot_index}] = {pivot_value} fails strict positive definiteness."
                )
            } else {
                format!("Refuted at Schur pivot D[{pivot_index}] = {pivot_value}.")
            };
            Ok(format!(
                "{{\"ok\":true,\"command\":\"ldlt\",\"backend\":\"vericore_rust\",\"dimension\":{dim},\"isPsd\":{is_psd},\"isStrictPd\":false,\"lFactor\":[{l_json}],\"dDiag\":[{d_json}],\"violationWitness\":[{w_json}],\"violationQuadraticValue\":\"{q_str}\",\"reason\":\"{}\"}}",
                json_escape(&reason)
            ))
        }
    }
}
