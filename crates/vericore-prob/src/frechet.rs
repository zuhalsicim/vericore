// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Exact Frechet-Boole probability interval operators without independence assumptions.

use crate::bounds::ProbInterval;
use crate::rational::{ArithError, Rational};

/// Exact Frechet-Boole conjunction bound:
/// `P(A AND B) in [max(0, a.lo + b.lo - 1), min(a.hi, b.hi)]`.
pub fn frechet_conjunction(a: ProbInterval, b: ProbInterval) -> Result<ProbInterval, ArithError> {
    let sum_minus_one = a.lo().checked_add(b.lo())?.checked_sub(Rational::ONE)?;
    let lo = Rational::ZERO.max(sum_minus_one);
    let hi = a.hi().min(b.hi());
    ProbInterval::new(lo, hi)
}

/// Exact Frechet-Boole disjunction bound:
/// `P(A OR B) in [max(a.lo, b.lo), min(1, a.hi + b.hi)]`.
pub fn frechet_disjunction(a: ProbInterval, b: ProbInterval) -> Result<ProbInterval, ArithError> {
    let lo = a.lo().max(b.lo());
    let hi = Rational::ONE.min(a.hi().checked_add(b.hi())?);
    ProbInterval::new(lo, hi)
}

/// Exact probability complement bound:
/// `P(NOT A) in [1 - a.hi, 1 - a.lo]`.
pub fn frechet_complement(a: ProbInterval) -> Result<ProbInterval, ArithError> {
    let lo = Rational::ONE.checked_sub(a.hi())?;
    let hi = Rational::ONE.checked_sub(a.lo())?;
    ProbInterval::new(lo, hi)
}

/// Exact forward conditional joint bound:
/// given `P(A) in condition` and `P(B | A) in cond_given_a`, computes
/// `P(A AND B) in [cond_given_a.lo * condition.lo, min(condition.hi, cond_given_a.hi * condition.hi)]`.
pub fn frechet_conditional(
    condition: ProbInterval,
    cond_given_a: ProbInterval,
) -> Result<ProbInterval, ArithError> {
    let lo = cond_given_a.lo().checked_mul(condition.lo())?;
    let hi = condition
        .hi()
        .min(cond_given_a.hi().checked_mul(condition.hi())?);
    ProbInterval::new(lo, hi)
}

/// Exact posterior conditional bound `P(B | A)` from `P(A AND B) in joint_ab` and
/// `P(A) in condition_a` (provided `joint_ab.lo <= condition_a.hi`).
/// Returns `ProbInterval::UNIT` when `condition_a.hi == 0`, and clamps upper bound to `1`
/// when `condition_a.lo == 0`.
pub fn frechet_conditional_posterior(
    joint_ab: ProbInterval,
    condition_a: ProbInterval,
) -> Result<ProbInterval, ArithError> {
    if joint_ab.lo() > condition_a.hi() {
        return Err(ArithError::InvalidProbabilityBounds);
    }
    if condition_a.hi().is_zero() {
        return Ok(ProbInterval::UNIT);
    }
    let lo = Rational::ONE.min(joint_ab.lo().checked_div(condition_a.hi())?);
    let hi = if condition_a.lo().is_positive() {
        Rational::ONE.min(joint_ab.hi().checked_div(condition_a.lo())?)
    } else {
        Rational::ONE
    };
    ProbInterval::new(lo, hi)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bounds::Interval;
    use crate::model::{Constraint, Model};
    use crate::propagator::{check_joint_consistency, PropagationOutcome};

    fn next_seed(state: &mut u64) -> u64 {
        *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = *state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    #[test]
    fn differential_frechet_enclosure_across_500_random_joint_distributions() {
        let mut seed = 0x2026_1219_CAFE_BABE;

        for _ in 0..500 {
            let mut weights = [0i128; 8];
            let mut total = 0i128;
            for w in &mut weights {
                *w = i128::from((next_seed(&mut seed) % 97) + 1);
                total += *w;
            }

            let prob_of = |pred: fn(usize) -> bool| -> Rational {
                let mut sum = 0i128;
                for (world, &w) in weights.iter().enumerate() {
                    if pred(world) {
                        sum += w;
                    }
                }
                Rational::new(sum, total).expect("total > 0")
            };

            let p_a = prob_of(|w| (w & 1) != 0);
            let p_b = prob_of(|w| (w & 2) != 0);
            let p_not_a = prob_of(|w| (w & 1) == 0);
            let p_ab = prob_of(|w| (w & 3) == 3);
            let p_a_or_b = prob_of(|w| (w & 3) != 0);
            let p_b_given_a = p_ab.checked_div(p_a).expect("p_a > 0");

            let slack = Rational::new(1, 20).expect("1/20");
            let widen = |p: Rational| -> ProbInterval {
                let lo = Rational::ZERO.max(p.checked_sub(slack).expect("sub"));
                let hi = Rational::ONE.min(p.checked_add(slack).expect("add"));
                ProbInterval::new(lo, hi).expect("valid")
            };

            let iv_a = widen(p_a);
            let iv_b = widen(p_b);
            let iv_cond = widen(p_b_given_a);

            assert!(frechet_conjunction(iv_a, iv_b)
                .expect("conj")
                .contains(p_ab));
            assert!(frechet_disjunction(iv_a, iv_b)
                .expect("disj")
                .contains(p_a_or_b));
            assert!(frechet_complement(iv_a).expect("comp").contains(p_not_a));
            assert!(frechet_conditional(iv_a, iv_cond)
                .expect("cond")
                .contains(p_ab));
            assert!(frechet_conditional_posterior(widen(p_ab), iv_a)
                .expect("post")
                .contains(p_b_given_a));

            let mut model = Model::new("random-joint");
            let n_a = model.add_node("A", "m1");
            let n_b = model.add_node("B", "m1");
            let n_ab = model.add_node("A_and_B", "m2");
            let n_aob = model.add_node("A_or_B", "m2");
            let n_na = model.add_node("not_A", "m3");

            model.add_constraint(Constraint::Prior {
                module: "m1".into(),
                node: n_a,
                bounds: iv_a.to_interval(),
            });
            model.add_constraint(Constraint::Prior {
                module: "m1".into(),
                node: n_b,
                bounds: iv_b.to_interval(),
            });
            model.add_constraint(Constraint::And {
                module: "m2".into(),
                a: n_a,
                b: n_b,
                ab: n_ab,
            });
            model.add_constraint(Constraint::Or {
                module: "m2".into(),
                a: n_a,
                b: n_b,
                a_or_b: n_aob,
            });
            model.add_constraint(Constraint::Not {
                module: "m3".into(),
                a: n_a,
                not_a: n_na,
            });
            model.add_constraint(Constraint::Conditional {
                module: "m3".into(),
                condition: n_a,
                target_and: n_ab,
                bounds: iv_cond.to_interval(),
            });

            match check_joint_consistency(&model).expect("propagate") {
                PropagationOutcome::Consistent { bounds, .. } => {
                    assert!(bounds[n_a.0].contains(p_a));
                    assert!(bounds[n_b.0].contains(p_b));
                    assert!(bounds[n_ab.0].contains(p_ab));
                    assert!(bounds[n_aob.0].contains(p_a_or_b));
                    assert!(bounds[n_na.0].contains(p_not_a));
                }
                PropagationOutcome::Inconsistent { .. } => {
                    panic!("realizable joint distribution flagged inconsistent");
                }
            }
        }
    }

    #[test]
    fn detects_modular_frechet_contradiction_with_causal_witness() {
        let mut model = Model::new("contradictory-modules");
        let a = model.add_node("SensorHealthy", "telemetry");
        let b = model.add_node("ActuatorReady", "control");
        let ab = model.add_node("JointSafe", "safety");

        model.add_constraint(Constraint::Prior {
            module: "telemetry".into(),
            node: a,
            bounds: Interval::new(Rational::parse("0.8").expect("0.8"), Rational::ONE),
        });
        model.add_constraint(Constraint::Prior {
            module: "control".into(),
            node: b,
            bounds: Interval::new(Rational::parse("0.8").expect("0.8"), Rational::ONE),
        });
        model.add_constraint(Constraint::Prior {
            module: "safety".into(),
            node: ab,
            bounds: Interval::new(Rational::ZERO, Rational::parse("0.5").expect("0.5")),
        });
        model.add_constraint(Constraint::And {
            module: "safety".into(),
            a,
            b,
            ab,
        });

        match check_joint_consistency(&model).expect("propagate") {
            PropagationOutcome::Inconsistent { witness, .. } => {
                assert!(witness.empty_interval.is_empty());
                assert!(!witness.causal_chain.is_empty());
            }
            PropagationOutcome::Consistent { .. } => {
                panic!("expected Frechet contradiction to be caught");
            }
        }
    }
}
