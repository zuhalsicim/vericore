// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Fixed-point exact rational joint probability consistency checker.

use std::collections::BTreeSet;

pub use crate::bounds::FloatInterval;
pub use crate::float_diag::{propagate_f64, FloatPropagationOutcome};
pub use crate::frechet::{
    frechet_complement, frechet_conditional, frechet_conditional_posterior, frechet_conjunction,
    frechet_disjunction,
};

use crate::bounds::Interval;
use crate::model::{Constraint, Model, NodeId};
use crate::rational::{ArithError, Rational};
use crate::rules::{apply_and_exact, apply_linear_exact, apply_or_exact, apply_total_prob_exact};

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

pub(crate) struct ExactCtx<'a> {
    bounds: &'a mut [Interval],
    steps: &'a mut Vec<PropagationStep>,
    sweep: usize,
    constraint_index: usize,
    module: &'a str,
    changed: bool,
}

const CYCLIC_DEN_CAP: i128 = 1_000_000_000_000;

impl ExactCtx<'_> {
    pub(crate) fn get(&self, id: NodeId) -> Interval {
        self.bounds[id.0]
    }

    pub(crate) fn apply(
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
