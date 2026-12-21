// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Exact `i128` rational Frechet-Boole probability bounds and joint consistency FFI handler.

use vericore::prob::{
    check_joint_consistency, frechet_complement, frechet_conditional,
    frechet_conditional_posterior, frechet_conjunction, frechet_disjunction, Constraint, Interval,
    Model, ProbInterval, PropagationOutcome, Rational,
};

use crate::domains::DomainCheck;
use crate::json::json_escape;

pub(crate) fn wasm_self_test_prob() -> DomainCheck {
    let mut seed = 0x2026_1219_CAFE_BABEu64;
    let mut checks = 0usize;
    let mut ok = true;

    for _ in 0..128 {
        let mut weights = [0i128; 4];
        let mut total = 0i128;
        for w in &mut weights {
            seed = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = seed;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            *w = i128::from(((z ^ (z >> 31)) % 83) + 1);
            total += *w;
        }

        let Some(p_a) = Rational::new(weights[1] + weights[3], total).ok() else {
            return DomainCheck {
                domain: "prob",
                rule_id: "VC104",
                rust_crate: "vericore-prob",
                passed: false,
                checks,
                detail: "Rational construction failed".into(),
            };
        };
        let p_b = Rational::new(weights[2] + weights[3], total).unwrap_or(Rational::ZERO);
        let p_ab = Rational::new(weights[3], total).unwrap_or(Rational::ZERO);
        let p_aob =
            Rational::new(weights[1] + weights[2] + weights[3], total).unwrap_or(Rational::ZERO);
        let p_na = Rational::new(weights[0] + weights[2], total).unwrap_or(Rational::ZERO);
        let p_b_given_a = p_ab.checked_div(p_a).unwrap_or(Rational::ZERO);

        if let (Ok(iv_a), Ok(iv_b), Ok(iv_cond)) = (
            ProbInterval::point(p_a),
            ProbInterval::point(p_b),
            ProbInterval::point(p_b_given_a),
        ) {
            ok &= frechet_conjunction(iv_a, iv_b).is_ok_and(|iv| iv.contains(p_ab));
            ok &= frechet_disjunction(iv_a, iv_b).is_ok_and(|iv| iv.contains(p_aob));
            ok &= frechet_complement(iv_a).is_ok_and(|iv| iv.contains(p_na));
            ok &= frechet_conditional(iv_a, iv_cond).is_ok_and(|iv| iv.contains(p_ab));
        } else {
            ok = false;
        }
        checks += 4;
    }

    let mut bad = Model::new("contradiction");
    let a = bad.add_node("A", "m1");
    let b = bad.add_node("B", "m1");
    let ab = bad.add_node("AB", "m2");
    let r85 = Rational::new(17, 20).unwrap_or(Rational::ONE);
    let r60 = Rational::new(3, 5).unwrap_or(Rational::ZERO);
    bad.add_constraint(Constraint::Prior {
        module: "m1".into(),
        node: a,
        bounds: Interval::new(r85, Rational::ONE),
    });
    bad.add_constraint(Constraint::Prior {
        module: "m1".into(),
        node: b,
        bounds: Interval::new(r85, Rational::ONE),
    });
    bad.add_constraint(Constraint::Prior {
        module: "m2".into(),
        node: ab,
        bounds: Interval::new(Rational::ZERO, r60),
    });
    bad.add_constraint(Constraint::And {
        module: "m2".into(),
        a,
        b,
        ab,
    });
    ok &= matches!(
        check_joint_consistency(&bad),
        Ok(PropagationOutcome::Inconsistent { .. })
    );
    checks += 1;

    DomainCheck {
        domain: "prob",
        rule_id: "VC104",
        rust_crate: "vericore-prob",
        passed: ok,
        checks,
        detail:
            "128 exact i128 rational joint distributions and modular Frechet contradiction witness verified"
                .into(),
    }
}

fn parse_unit_rational(label: &str, raw: &str) -> Result<Rational, String> {
    let q = Rational::parse(raw).map_err(|e| format!("Invalid {label} rational '{raw}': {e}"))?;
    if q < Rational::ZERO || q > Rational::ONE {
        return Err(format!("{label} = {q} must lie inside [0, 1]."));
    }
    Ok(q)
}

pub(crate) fn handle_prob(args: &[&str]) -> Result<String, String> {
    let (p_a, p_b, p_ab) = if args.len() >= 6 {
        let na: i128 = args[0]
            .trim()
            .parse()
            .map_err(|_| "Invalid num_a".to_string())?;
        let da: i128 = args[1]
            .trim()
            .parse()
            .map_err(|_| "Invalid den_a".to_string())?;
        let nb: i128 = args[2]
            .trim()
            .parse()
            .map_err(|_| "Invalid num_b".to_string())?;
        let db: i128 = args[3]
            .trim()
            .parse()
            .map_err(|_| "Invalid den_b".to_string())?;
        let nab: i128 = args[4]
            .trim()
            .parse()
            .map_err(|_| "Invalid num_ab".to_string())?;
        let dab: i128 = args[5]
            .trim()
            .parse()
            .map_err(|_| "Invalid den_ab".to_string())?;
        let qa = Rational::new(na, da).map_err(|e| format!("P(A): {e}"))?;
        let qb = Rational::new(nb, db).map_err(|e| format!("P(B): {e}"))?;
        let qab = Rational::new(nab, dab).map_err(|e| format!("P(A and B): {e}"))?;
        if qa < Rational::ZERO || qa > Rational::ONE {
            return Err(format!("P(A) = {qa} must lie in [0, 1]."));
        }
        if qb < Rational::ZERO || qb > Rational::ONE {
            return Err(format!("P(B) = {qb} must lie in [0, 1]."));
        }
        if qab < Rational::ZERO || qab > Rational::ONE {
            return Err(format!("P(A and B) = {qab} must lie in [0, 1]."));
        }
        (qa, qb, qab)
    } else {
        let sa = args.first().copied().unwrap_or("17/20");
        let sb = args.get(1).copied().unwrap_or("17/20");
        let sab = args.get(2).copied().unwrap_or("3/5");
        (
            parse_unit_rational("P(A)", sa)?,
            parse_unit_rational("P(B)", sb)?,
            parse_unit_rational("P(A and B)", sab)?,
        )
    };

    let iv_a = ProbInterval::point(p_a).map_err(|e| e.to_string())?;
    let iv_b = ProbInterval::point(p_b).map_err(|e| e.to_string())?;
    let frechet_ab = frechet_conjunction(iv_a, iv_b).map_err(|e| e.to_string())?;
    let frechet_or = frechet_disjunction(iv_a, iv_b).map_err(|e| e.to_string())?;
    let cond_envelope =
        frechet_conditional_posterior(frechet_ab, iv_a).map_err(|e| e.to_string())?;

    let mut model = Model::new("joint_query");
    let node_a = model.add_node("A", "prior_a");
    let node_b = model.add_node("B", "prior_b");
    let node_ab = model.add_node("A_and_B", "candidate_joint");
    model.add_constraint(Constraint::Prior {
        module: "prior_a".into(),
        node: node_a,
        bounds: Interval::point(p_a),
    });
    model.add_constraint(Constraint::Prior {
        module: "prior_b".into(),
        node: node_b,
        bounds: Interval::point(p_b),
    });
    model.add_constraint(Constraint::Prior {
        module: "candidate_joint".into(),
        node: node_ab,
        bounds: Interval::point(p_ab),
    });
    model.add_constraint(Constraint::And {
        module: "frechet_gate".into(),
        a: node_a,
        b: node_b,
        ab: node_ab,
    });

    let propagation = check_joint_consistency(&model).map_err(|e| e.to_string())?;
    let coherent = propagation.is_consistent() && frechet_ab.contains(p_ab);

    let candidate_cond_str = if coherent {
        if p_a.is_zero() {
            "[0, 1]".to_string()
        } else {
            let exact_c = p_ab.checked_div(p_a).map_err(|e| e.to_string())?;
            format!("{exact_c} ({:.4})", exact_c.to_f64())
        }
    } else {
        "impossible (no valid joint distribution)".to_string()
    };

    let naive_indep_f64 = p_a.to_f64() * p_b.to_f64();
    let naive_accepts_unit_float = (0.0..=1.0).contains(&p_ab.to_f64());

    let naive_summary = format!(
        "Float pipeline assumes independence P(A)*P(B) = {naive_indep_f64:.4} (ignoring worst-case correlation ceiling {:.4}) and accepts P(A and B) = {:.4} because 0 <= p <= 1.",
        frechet_ab.hi().to_f64(),
        p_ab.to_f64()
    );

    let verified_summary = match propagation {
        PropagationOutcome::Consistent { sweeps, .. } => format!(
            "Coherent joint assignment ({sweeps} exact sweep(s)): P(A and B) = {p_ab} lies inside Frechet-Boole [{}, {}]; P(B|A) = {candidate_cond_str}, P(A or B) in [{}, {}].",
            frechet_ab.lo(),
            frechet_ab.hi(),
            frechet_or.lo(),
            frechet_or.hi()
        ),
        PropagationOutcome::Inconsistent { witness, .. } => format!(
            "Impossible joint probability refuted on node '{}': candidate P(A and B) = {p_ab} violates exact Frechet-Boole bounds [{}, {}] (empty intersection {}).",
            witness.conflicting_node_name,
            frechet_ab.lo(),
            frechet_ab.hi(),
            witness.empty_interval
        ),
    };

    Ok(format!(
        "{{\"ok\":true,\"command\":\"prob\",\"pA\":\"{}\",\"pB\":\"{}\",\"candidatePAB\":\"{}\",\"frechetLower\":\"{}\",\"frechetUpper\":\"{}\",\"frechetLowerF64\":{:.6},\"frechetUpperF64\":{:.6},\"conditionalEnvelope\":\"[{}, {}]\",\"candidateConditional\":\"{}\",\"coherent\":{},\"naive\":{{\"assumedIndependentProduct\":{:.6},\"acceptedUnchecked\":{},\"summary\":\"{}\"}},\"verified\":{{\"coherent\":{},\"frechetBounds\":\"[{}, {}]\",\"disjunctionBounds\":\"[{}, {}]\",\"summary\":\"{}\"}}}}",
        p_a,
        p_b,
        p_ab,
        frechet_ab.lo(),
        frechet_ab.hi(),
        frechet_ab.lo().to_f64(),
        frechet_ab.hi().to_f64(),
        cond_envelope.lo(),
        cond_envelope.hi(),
        json_escape(&candidate_cond_str),
        coherent,
        naive_indep_f64,
        naive_accepts_unit_float,
        json_escape(&naive_summary),
        coherent,
        frechet_ab.lo(),
        frechet_ab.hi(),
        frechet_or.lo(),
        frechet_or.hi(),
        json_escape(&verified_summary)
    ))
}

fn format_rat_ratio(q: Rational) -> String {
    format!("{}/{}", q.num(), q.den())
}

pub(crate) fn handle_frechet_rpc(args: &[&str]) -> Result<String, String> {
    if args.len() < 4 {
        return Err("Expected 4 rational bounds for frechet: pa_lo, pa_hi, pb_lo, pb_hi.".into());
    }
    let pa_lo = parse_unit_rational("pa_lo", args[0].trim())?;
    let pa_hi = parse_unit_rational("pa_hi", args[1].trim())?;
    let pb_lo = parse_unit_rational("pb_lo", args[2].trim())?;
    let pb_hi = parse_unit_rational("pb_hi", args[3].trim())?;
    let ia = ProbInterval::new(pa_lo, pa_hi).map_err(|e| format!("pa unit interval: {e}"))?;
    let ib = ProbInterval::new(pb_lo, pb_hi).map_err(|e| format!("pb unit interval: {e}"))?;
    let conj = frechet_conjunction(ia, ib).map_err(|e| format!("frechet_conjunction: {e}"))?;
    let disj = frechet_disjunction(ia, ib).map_err(|e| format!("frechet_disjunction: {e}"))?;
    Ok(format!(
        "{{\"ok\":true,\"command\":\"frechet\",\"backend\":\"vericore_rust\",\"conjLo\":\"{}\",\"conjHi\":\"{}\",\"disjLo\":\"{}\",\"disjHi\":\"{}\"}}",
        format_rat_ratio(conj.lo()),
        format_rat_ratio(conj.hi()),
        format_rat_ratio(disj.lo()),
        format_rat_ratio(disj.hi()),
    ))
}
