// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Diagnostic IEEE-754 `f64` interval propagator for drift comparison against exact rationals.

use std::collections::BTreeMap;

use crate::bounds::FloatInterval;
use crate::model::{Constraint, Model, NodeId};

/// Result of `f64` propagation for drift diagnostics.
#[derive(Debug, Clone, PartialEq)]
pub struct FloatPropagationOutcome {
    pub consistent: bool,
    pub conflicting_node: Option<NodeId>,
    pub bounds: Vec<FloatInterval>,
    pub sweeps: usize,
    pub converged: bool,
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
