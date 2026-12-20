//! Exact Frechet-Boole interval operators and fixed-point joint probability consistency checker.

use std::collections::{BTreeMap, BTreeSet};

use crate::model::{Constraint, Model, NodeId};
use crate::rational::{ArithError, Interval, ProbInterval, Rational};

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

/// Single interval-tightening step recorded during propagation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PropagationStep {
    pub sweep: usize,
    pub constraint_index: usize,
    pub module: String,
    pub rule: &'static str,
    pub target: NodeId,
    pub sources: Vec<NodeId>,
    pub before: Interval,
    pub derived: Interval,
    pub after: Interval,
}

/// Certified impossibility witness when propagation derives an empty interval (`lo > hi`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConflictWitness {
    pub conflicting_node: NodeId,
    pub conflicting_node_name: String,
    pub empty_interval: Interval,
    pub trigger_step: PropagationStep,
    pub causal_chain: Vec<PropagationStep>,
}

/// Outcome of exact rational constraint propagation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PropagationOutcome {
    /// Fixed point (or sweep budget) reached with all intervals non-empty.
    Consistent {
        bounds: Vec<Interval>,
        sweeps: usize,
        converged: bool,
        steps: Vec<PropagationStep>,
    },
    /// Certified impossibility: no joint probability distribution satisfies all modules.
    Inconsistent {
        bounds: Vec<Interval>,
        sweeps: usize,
        witness: Box<ConflictWitness>,
    },
}

impl PropagationOutcome {
    #[must_use]
    pub const fn is_consistent(&self) -> bool {
        matches!(self, Self::Consistent { .. })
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

/// Result of `f64` propagation for drift diagnostics.
#[derive(Debug, Clone, PartialEq)]
pub struct FloatPropagationOutcome {
    pub consistent: bool,
    pub conflicting_node: Option<NodeId>,
    pub bounds: Vec<FloatInterval>,
    pub sweeps: usize,
    pub converged: bool,
}

struct ExactCtx<'a> {
    bounds: &'a mut [Interval],
    steps: &'a mut Vec<PropagationStep>,
    sweep: usize,
    constraint_index: usize,
    module: &'a str,
    changed: bool,
}

const CYCLIC_DEN_CAP: i128 = 1_000_000_000_000;

impl ExactCtx<'_> {
    fn get(&self, id: NodeId) -> Interval {
        self.bounds[id.0]
    }

    fn apply(
        &mut self,
        rule: &'static str,
        target: NodeId,
        sources: Vec<NodeId>,
        derived: Interval,
    ) -> Result<Option<NodeId>, ArithError> {
        let derived_bounded = if self.sweep >= 2
            && (derived.lo.den() > CYCLIC_DEN_CAP || derived.hi.den() > CYCLIC_DEN_CAP)
        {
            Interval::new(
                derived.lo.round_down_to(CYCLIC_DEN_CAP)?,
                derived.hi.round_up_to(CYCLIC_DEN_CAP)?,
            )
        } else {
            derived
        };
        let before = self.bounds[target.0];
        let after = before.intersect(derived_bounded);
        if after != before {
            self.bounds[target.0] = after;
            self.changed = true;
            self.steps.push(PropagationStep {
                sweep: self.sweep,
                constraint_index: self.constraint_index,
                module: self.module.to_string(),
                rule,
                target,
                sources,
                before,
                derived: derived_bounded,
                after,
            });
            if after.is_empty() {
                return Ok(Some(target));
            }
        }
        Ok(None)
    }
}

fn build_causal_chain(steps: &[PropagationStep], conflicting_node: NodeId) -> Vec<PropagationStep> {
    let mut relevant_nodes = BTreeSet::new();
    relevant_nodes.insert(conflicting_node);
    let mut selected_rev = Vec::new();
    for step in steps.iter().rev() {
        if relevant_nodes.contains(&step.target) {
            for &src in &step.sources {
                relevant_nodes.insert(src);
            }
            selected_rev.push(step.clone());
        }
    }
    selected_rev.reverse();
    selected_rev
}

fn apply_and_exact(
    ctx: &mut ExactCtx<'_>,
    a: NodeId,
    b: NodeId,
    ab: NodeId,
) -> Result<Option<NodeId>, ArithError> {
    let ia = ctx.get(a);
    let ib = ctx.get(b);
    let frechet_lo = Rational::ZERO.max(ia.lo.checked_add(ib.lo)?.checked_sub(Rational::ONE)?);
    let frechet_hi = ia.hi.min(ib.hi);
    if let Some(c) = ctx.apply(
        "frechet_and",
        ab,
        vec![a, b],
        Interval::new(frechet_lo, frechet_hi),
    )? {
        return Ok(Some(c));
    }

    let iab = ctx.get(ab);
    let ib = ctx.get(b);
    let a_hi = Rational::ONE.min(iab.hi.checked_add(Rational::ONE.checked_sub(ib.lo)?)?);
    if let Some(c) = ctx.apply("back_and_left", a, vec![ab, b], Interval::new(iab.lo, a_hi))? {
        return Ok(Some(c));
    }

    let iab = ctx.get(ab);
    let ia = ctx.get(a);
    let b_hi = Rational::ONE.min(iab.hi.checked_add(Rational::ONE.checked_sub(ia.lo)?)?);
    ctx.apply(
        "back_and_right",
        b,
        vec![ab, a],
        Interval::new(iab.lo, b_hi),
    )
}

fn apply_or_exact(
    ctx: &mut ExactCtx<'_>,
    a: NodeId,
    b: NodeId,
    a_or_b: NodeId,
) -> Result<Option<NodeId>, ArithError> {
    let ia = ctx.get(a);
    let ib = ctx.get(b);
    let frechet_lo = ia.lo.max(ib.lo);
    let frechet_hi = Rational::ONE.min(ia.hi.checked_add(ib.hi)?);
    if let Some(c) = ctx.apply(
        "frechet_or",
        a_or_b,
        vec![a, b],
        Interval::new(frechet_lo, frechet_hi),
    )? {
        return Ok(Some(c));
    }

    let iaob = ctx.get(a_or_b);
    let ib = ctx.get(b);
    let a_lo = Rational::ZERO.max(iaob.lo.checked_sub(ib.hi)?);
    if let Some(c) = ctx.apply(
        "back_or_left",
        a,
        vec![a_or_b, b],
        Interval::new(a_lo, iaob.hi),
    )? {
        return Ok(Some(c));
    }

    let iaob = ctx.get(a_or_b);
    let ia = ctx.get(a);
    let b_lo = Rational::ZERO.max(iaob.lo.checked_sub(ia.hi)?);
    ctx.apply(
        "back_or_right",
        b,
        vec![a_or_b, a],
        Interval::new(b_lo, iaob.hi),
    )
}

fn apply_total_prob_exact(
    ctx: &mut ExactCtx<'_>,
    partition: NodeId,
    target: NodeId,
    given_a: Interval,
    given_not_a: Interval,
) -> Result<Option<NodeId>, ArithError> {
    let ia = ctx.get(partition);
    let one_minus_alo = Rational::ONE.checked_sub(ia.lo)?;
    let one_minus_ahi = Rational::ONE.checked_sub(ia.hi)?;
    let lo0 = given_a
        .lo
        .checked_mul(ia.lo)?
        .checked_add(given_not_a.lo.checked_mul(one_minus_alo)?)?;
    let lo1 = given_a
        .lo
        .checked_mul(ia.hi)?
        .checked_add(given_not_a.lo.checked_mul(one_minus_ahi)?)?;
    let hi0 = given_a
        .hi
        .checked_mul(ia.lo)?
        .checked_add(given_not_a.hi.checked_mul(one_minus_alo)?)?;
    let hi1 = given_a
        .hi
        .checked_mul(ia.hi)?
        .checked_add(given_not_a.hi.checked_mul(one_minus_ahi)?)?;
    let derived_b = Interval::new(lo0.min(lo1), hi0.max(hi1)).clamp_unit();
    if let Some(c) = ctx.apply(
        "total_prob_affine_forward",
        target,
        vec![partition],
        derived_b,
    )? {
        return Ok(Some(c));
    }

    let ib = ctx.get(target);
    let mut a_lo = Rational::ZERO;
    let mut a_hi = Rational::ONE;

    let d_lo = given_a.lo.checked_sub(given_not_a.lo)?;
    let rhs_hi = ib.hi.checked_sub(given_not_a.lo)?;
    if d_lo.is_positive() {
        a_hi = a_hi.min(rhs_hi.checked_div(d_lo)?);
    } else if d_lo.is_negative() {
        a_lo = a_lo.max(rhs_hi.checked_div(d_lo)?);
    } else if rhs_hi.is_negative() {
        a_lo = Rational::ONE;
        a_hi = Rational::ZERO;
    }

    let d_hi = given_a.hi.checked_sub(given_not_a.hi)?;
    let rhs_lo = ib.lo.checked_sub(given_not_a.hi)?;
    if d_hi.is_positive() {
        a_lo = a_lo.max(rhs_lo.checked_div(d_hi)?);
    } else if d_hi.is_negative() {
        a_hi = a_hi.min(rhs_lo.checked_div(d_hi)?);
    } else if rhs_lo.is_positive() {
        a_lo = Rational::ONE;
        a_hi = Rational::ZERO;
    }

    ctx.apply(
        "total_prob_affine_backward",
        partition,
        vec![target],
        Interval::new(a_lo, a_hi),
    )
}

fn apply_linear_exact(
    ctx: &mut ExactCtx<'_>,
    terms: &[(Rational, NodeId)],
    lower: Option<Rational>,
    upper: Option<Rational>,
) -> Result<Option<NodeId>, ArithError> {
    let mut merged: BTreeMap<NodeId, Rational> = BTreeMap::new();
    for &(coeff, node) in terms {
        let entry = merged.entry(node).or_insert(Rational::ZERO);
        *entry = entry.checked_add(coeff)?;
    }
    let active: Vec<(NodeId, Rational)> =
        merged.into_iter().filter(|(_, c)| !c.is_zero()).collect();
    if active.is_empty() {
        return Ok(None);
    }

    for &(target, cj) in &active {
        let mut other_min = Rational::ZERO;
        let mut other_max = Rational::ZERO;
        let mut sources = Vec::with_capacity(active.len().saturating_sub(1));
        for &(node, ci) in &active {
            if node == target {
                continue;
            }
            sources.push(node);
            let iv = ctx.get(node);
            if ci.is_positive() {
                other_min = other_min.checked_add(ci.checked_mul(iv.lo)?)?;
                other_max = other_max.checked_add(ci.checked_mul(iv.hi)?)?;
            } else {
                other_min = other_min.checked_add(ci.checked_mul(iv.hi)?)?;
                other_max = other_max.checked_add(ci.checked_mul(iv.lo)?)?;
            }
        }

        let mut lo = Rational::ZERO;
        let mut hi = Rational::ONE;
        if let Some(low_bound) = lower {
            let q = low_bound.checked_sub(other_max)?.checked_div(cj)?;
            if cj.is_positive() {
                lo = lo.max(q);
            } else {
                hi = hi.min(q);
            }
        }
        if let Some(up_bound) = upper {
            let q = up_bound.checked_sub(other_min)?.checked_div(cj)?;
            if cj.is_positive() {
                hi = hi.min(q);
            } else {
                lo = lo.max(q);
            }
        }

        if let Some(c) = ctx.apply("linear_bound", target, sources, Interval::new(lo, hi))? {
            return Ok(Some(c));
        }
    }

    Ok(None)
}

fn apply_constraint_exact(
    constraint: &Constraint,
    constraint_index: usize,
    sweep: usize,
    bounds: &mut [Interval],
    steps: &mut Vec<PropagationStep>,
) -> Result<(bool, Option<NodeId>), ArithError> {
    let mut ctx = ExactCtx {
        bounds,
        steps,
        sweep,
        constraint_index,
        module: constraint.module_name(),
        changed: false,
    };

    let conflict = match constraint {
        Constraint::Prior {
            node, bounds: b, ..
        } => ctx.apply("prior", *node, Vec::new(), b.clamp_unit())?,
        Constraint::And { a, b, ab, .. } => apply_and_exact(&mut ctx, *a, *b, *ab)?,
        Constraint::Or { a, b, a_or_b, .. } => apply_or_exact(&mut ctx, *a, *b, *a_or_b)?,
        Constraint::Not { a, not_a, .. } => {
            let ia = ctx.get(*a);
            let derived_not = Interval::new(
                Rational::ONE.checked_sub(ia.hi)?,
                Rational::ONE.checked_sub(ia.lo)?,
            );
            if let Some(c) = ctx.apply("neg_forward", *not_a, vec![*a], derived_not)? {
                Some(c)
            } else {
                let ina = ctx.get(*not_a);
                let derived_a = Interval::new(
                    Rational::ONE.checked_sub(ina.hi)?,
                    Rational::ONE.checked_sub(ina.lo)?,
                );
                ctx.apply("neg_backward", *a, vec![*not_a], derived_a)?
            }
        }
        Constraint::Conditional {
            condition,
            target_and,
            bounds: c,
            ..
        } => {
            let mut found = None;
            let ia = ctx.get(*condition);
            if !c.lo.is_negative() && !c.hi.is_negative() {
                let derived_ab =
                    Interval::new(c.lo.checked_mul(ia.lo)?, c.hi.checked_mul(ia.hi)?).clamp_unit();
                found = ctx.apply("cond_forward", *target_and, vec![*condition], derived_ab)?;
            }
            if found.is_none() {
                let iab = ctx.get(*target_and);
                let a_lo = if c.hi.is_positive() {
                    iab.lo.checked_div(c.hi)?
                } else {
                    Rational::ZERO
                };
                let a_hi = if c.lo.is_positive() {
                    iab.hi.checked_div(c.lo)?
                } else {
                    Rational::ONE
                };
                let derived_a = Interval::new(a_lo, a_hi).clamp_unit();
                found = ctx.apply("cond_backward", *condition, vec![*target_and], derived_a)?;
            }
            found
        }
        Constraint::TotalProbability {
            partition,
            target,
            given_a,
            given_not_a,
            ..
        } => apply_total_prob_exact(&mut ctx, *partition, *target, *given_a, *given_not_a)?,
        Constraint::LinearBound {
            terms,
            lower,
            upper,
            ..
        } => apply_linear_exact(&mut ctx, terms, *lower, *upper)?,
    };

    Ok((ctx.changed, conflict))
}

fn validate_model_nodes(model: &Model) -> Result<(), ArithError> {
    let n = model.nodes.len();
    let ok = model.constraints.iter().all(|c| match c {
        Constraint::Prior { node, .. } => node.0 < n,
        Constraint::And { a, b, ab, .. } => a.0 < n && b.0 < n && ab.0 < n,
        Constraint::Or { a, b, a_or_b, .. } => a.0 < n && b.0 < n && a_or_b.0 < n,
        Constraint::Not { a, not_a, .. } => a.0 < n && not_a.0 < n,
        Constraint::Conditional {
            condition,
            target_and,
            ..
        } => condition.0 < n && target_and.0 < n,
        Constraint::TotalProbability {
            partition, target, ..
        } => partition.0 < n && target.0 < n,
        Constraint::LinearBound { terms, .. } => terms.iter().all(|&(_, id)| id.0 < n),
    });
    if ok {
        Ok(())
    } else {
        Err(ArithError::InvalidProbabilityBounds)
    }
}

/// Run exact rational fixed-point constraint propagation on `model` up to `max_sweeps`.
pub fn propagate(model: &Model, max_sweeps: usize) -> Result<PropagationOutcome, ArithError> {
    validate_model_nodes(model)?;
    let mut bounds = vec![Interval::UNIT; model.nodes.len()];
    let mut steps = Vec::new();
    let mut sweeps_run = 0;

    for sweep in 1..=max_sweeps {
        sweeps_run = sweep;
        let mut sweep_changed = false;
        for (idx, constraint) in model.constraints.iter().enumerate() {
            let (changed, conflict) =
                apply_constraint_exact(constraint, idx, sweep, &mut bounds, &mut steps)?;
            if changed {
                sweep_changed = true;
            }
            if let Some(conflicting_node) = conflict {
                let trigger_step = steps
                    .last()
                    .cloned()
                    .expect("conflict implies a recorded tightening step");
                let causal_chain = build_causal_chain(&steps, conflicting_node);
                return Ok(PropagationOutcome::Inconsistent {
                    bounds,
                    sweeps: sweeps_run,
                    witness: Box::new(ConflictWitness {
                        conflicting_node,
                        conflicting_node_name: model.node_name(conflicting_node).to_string(),
                        empty_interval: trigger_step.after,
                        trigger_step,
                        causal_chain,
                    }),
                });
            }
        }
        if !sweep_changed {
            return Ok(PropagationOutcome::Consistent {
                bounds,
                sweeps: sweeps_run,
                converged: true,
                steps,
            });
        }
    }

    Ok(PropagationOutcome::Consistent {
        bounds,
        sweeps: sweeps_run,
        converged: false,
        steps,
    })
}

/// Convenience modular joint probability consistency check running 64 exact sweeps.
pub fn check_joint_consistency(model: &Model) -> Result<PropagationOutcome, ArithError> {
    propagate(model, 64)
}

struct FloatCtx<'a> {
    bounds: &'a mut [FloatInterval],
    changed: bool,
}

impl FloatCtx<'_> {
    fn get(&self, id: NodeId) -> FloatInterval {
        self.bounds[id.0]
    }

    fn apply(&mut self, target: NodeId, derived: FloatInterval) -> Option<NodeId> {
        let before = self.bounds[target.0];
        let after = before.intersect(derived);
        if after.lo.to_bits() != before.lo.to_bits() || after.hi.to_bits() != before.hi.to_bits() {
            self.bounds[target.0] = after;
            self.changed = true;
            if after.is_empty() {
                return Some(target);
            }
        }
        None
    }
}

fn apply_constraint_f64(constraint: &Constraint, ctx: &mut FloatCtx<'_>) -> Option<NodeId> {
    match constraint {
        Constraint::Prior {
            node, bounds: b, ..
        } => ctx.apply(
            *node,
            FloatInterval {
                lo: b.lo.to_f64().max(0.0),
                hi: b.hi.to_f64().min(1.0),
            },
        ),
        Constraint::And { a, b, ab, .. } => {
            let ia = ctx.get(*a);
            let ib = ctx.get(*b);
            if let Some(c) = ctx.apply(
                *ab,
                FloatInterval {
                    lo: 0.0_f64.max(ia.lo + ib.lo - 1.0),
                    hi: ia.hi.min(ib.hi),
                },
            ) {
                return Some(c);
            }
            let iab = ctx.get(*ab);
            if let Some(c) = ctx.apply(
                *a,
                FloatInterval {
                    lo: iab.lo,
                    hi: 1.0_f64.min(iab.hi + (1.0 - ib.lo)),
                },
            ) {
                return Some(c);
            }
            let ia = ctx.get(*a);
            ctx.apply(
                *b,
                FloatInterval {
                    lo: iab.lo,
                    hi: 1.0_f64.min(iab.hi + (1.0 - ia.lo)),
                },
            )
        }
        Constraint::Or { a, b, a_or_b, .. } => {
            let ia = ctx.get(*a);
            let ib = ctx.get(*b);
            if let Some(c) = ctx.apply(
                *a_or_b,
                FloatInterval {
                    lo: ia.lo.max(ib.lo),
                    hi: 1.0_f64.min(ia.hi + ib.hi),
                },
            ) {
                return Some(c);
            }
            let iaob = ctx.get(*a_or_b);
            if let Some(c) = ctx.apply(
                *a,
                FloatInterval {
                    lo: 0.0_f64.max(iaob.lo - ib.hi),
                    hi: iaob.hi,
                },
            ) {
                return Some(c);
            }
            let ia = ctx.get(*a);
            ctx.apply(
                *b,
                FloatInterval {
                    lo: 0.0_f64.max(iaob.lo - ia.hi),
                    hi: iaob.hi,
                },
            )
        }
        Constraint::Not { a, not_a, .. } => {
            let ia = ctx.get(*a);
            if let Some(c) = ctx.apply(
                *not_a,
                FloatInterval {
                    lo: 1.0 - ia.hi,
                    hi: 1.0 - ia.lo,
                },
            ) {
                return Some(c);
            }
            let ina = ctx.get(*not_a);
            ctx.apply(
                *a,
                FloatInterval {
                    lo: 1.0 - ina.hi,
                    hi: 1.0 - ina.lo,
                },
            )
        }
        Constraint::Conditional {
            condition,
            target_and,
            bounds: c,
            ..
        } => {
            let clo = c.lo.to_f64();
            let chi = c.hi.to_f64();
            let ia = ctx.get(*condition);
            if let Some(conflict) = ctx.apply(
                *target_and,
                FloatInterval {
                    lo: (clo * ia.lo).max(0.0),
                    hi: (chi * ia.hi).min(1.0),
                },
            ) {
                return Some(conflict);
            }
            let iab = ctx.get(*target_and);
            let alo = if chi > 0.0 { iab.lo / chi } else { 0.0 };
            let ahi = if clo > 0.0 { iab.hi / clo } else { 1.0 };
            ctx.apply(
                *condition,
                FloatInterval {
                    lo: alo.max(0.0),
                    hi: ahi.min(1.0),
                },
            )
        }
        Constraint::TotalProbability {
            partition,
            target,
            given_a,
            given_not_a,
            ..
        } => {
            let ia = ctx.get(*partition);
            let c1lo = given_a.lo.to_f64();
            let c1hi = given_a.hi.to_f64();
            let c0lo = given_not_a.lo.to_f64();
            let c0hi = given_not_a.hi.to_f64();
            let lo0 = c1lo * ia.lo + c0lo * (1.0 - ia.lo);
            let lo1 = c1lo * ia.hi + c0lo * (1.0 - ia.hi);
            let hi0 = c1hi * ia.lo + c0hi * (1.0 - ia.lo);
            let hi1 = c1hi * ia.hi + c0hi * (1.0 - ia.hi);
            ctx.apply(
                *target,
                FloatInterval {
                    lo: lo0.min(lo1).max(0.0),
                    hi: hi0.max(hi1).min(1.0),
                },
            )
        }
        Constraint::LinearBound {
            terms,
            lower,
            upper,
            ..
        } => {
            let mut merged: BTreeMap<NodeId, f64> = BTreeMap::new();
            for &(coeff, node) in terms {
                *merged.entry(node).or_insert(0.0) += coeff.to_f64();
            }
            let active: Vec<(NodeId, f64)> =
                merged.into_iter().filter(|(_, c)| *c != 0.0).collect();
            for &(target, cj) in &active {
                let mut other_min = 0.0;
                let mut other_max = 0.0;
                for &(node, ci) in &active {
                    if node == target {
                        continue;
                    }
                    let iv = ctx.get(node);
                    if ci > 0.0 {
                        other_min += ci * iv.lo;
                        other_max += ci * iv.hi;
                    } else {
                        other_min += ci * iv.hi;
                        other_max += ci * iv.lo;
                    }
                }
                let mut lo = 0.0_f64;
                let mut hi = 1.0_f64;
                if let Some(lb) = lower {
                    let q = (lb.to_f64() - other_max) / cj;
                    if cj > 0.0 {
                        lo = lo.max(q);
                    } else {
                        hi = hi.min(q);
                    }
                }
                if let Some(ub) = upper {
                    let q = (ub.to_f64() - other_min) / cj;
                    if cj > 0.0 {
                        hi = hi.min(q);
                    } else {
                        lo = lo.max(q);
                    }
                }
                if let Some(c) = ctx.apply(target, FloatInterval { lo, hi }) {
                    return Some(c);
                }
            }
            None
        }
    }
}

/// Diagnostic IEEE-754 `f64` propagator for comparison against exact rationals.
#[must_use]
pub fn propagate_f64(model: &Model, max_sweeps: usize) -> FloatPropagationOutcome {
    let mut bounds = vec![FloatInterval::UNIT; model.nodes.len()];
    let mut sweeps_run = 0;

    for sweep in 1..=max_sweeps {
        sweeps_run = sweep;
        let mut sweep_changed = false;

        for constraint in &model.constraints {
            let mut ctx = FloatCtx {
                bounds: &mut bounds,
                changed: false,
            };
            let conflict = apply_constraint_f64(constraint, &mut ctx);
            if ctx.changed {
                sweep_changed = true;
            }
            if let Some(node) = conflict {
                return FloatPropagationOutcome {
                    consistent: false,
                    conflicting_node: Some(node),
                    bounds,
                    sweeps: sweeps_run,
                    converged: false,
                };
            }
        }

        if !sweep_changed {
            return FloatPropagationOutcome {
                consistent: true,
                conflicting_node: None,
                bounds,
                sweeps: sweeps_run,
                converged: true,
            };
        }
    }

    FloatPropagationOutcome {
        consistent: true,
        conflicting_node: None,
        bounds,
        sweeps: sweeps_run,
        converged: false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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

            // Events A (bit 0), B (bit 1), C (bit 2) over 8 atomic worlds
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

        // P(A) >= 0.8 and P(B) >= 0.8 forces P(A AND B) >= 0.6, contradicting P(A AND B) <= 0.5.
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
