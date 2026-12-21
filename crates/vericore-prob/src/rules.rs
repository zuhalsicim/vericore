// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Exact rational forward/backward interval-tightening rules for Frechet, TotalProbability, and LinearBound.

use std::collections::BTreeMap;

use crate::bounds::Interval;
use crate::model::NodeId;
use crate::propagator::ExactCtx;
use crate::rational::{ArithError, Rational};

pub(crate) fn apply_and_exact(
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

pub(crate) fn apply_or_exact(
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

pub(crate) fn apply_total_prob_exact(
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

pub(crate) fn apply_linear_exact(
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
