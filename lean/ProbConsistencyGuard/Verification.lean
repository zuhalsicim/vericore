-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

import ProbConsistencyGuard.Propagation

/-!
# Axiom Verification Audit

Audits the axiom footprint of every core theorem to guarantee complete
constructive proofs and zero non-standard axioms.
-/

#print axioms ProbConsistencyGuard.Interval.valid_iff_nonempty
#print axioms ProbConsistencyGuard.Interval.empty_no_witness
#print axioms ProbConsistencyGuard.Interval.inter_contains
#print axioms ProbConsistencyGuard.Interval.inter_tightens
#print axioms ProbConsistencyGuard.FinDist.prob_in_unit
#print axioms ProbConsistencyGuard.FinDist.prob_not_equiv
#print axioms ProbConsistencyGuard.FinDist.prob_inclusion_exclusion
#print axioms ProbConsistencyGuard.FinDist.prob_total_binary
#print axioms ProbConsistencyGuard.frechet_and_sound
#print axioms ProbConsistencyGuard.frechet_or_sound
#print axioms ProbConsistencyGuard.neg_interval_sound
#print axioms ProbConsistencyGuard.back_and_left_sound
#print axioms ProbConsistencyGuard.back_or_left_sound
#print axioms ProbConsistencyGuard.cond_joint_sound
#print axioms ProbConsistencyGuard.total_prob_affine_sound
#print axioms ProbConsistencyGuard.naive_independence_pitfall
#print axioms ProbConsistencyGuard.applyConstraint_monotone
#print axioms ProbConsistencyGuard.applyConstraint_sound
#print axioms ProbConsistencyGuard.propagate_monotone
#print axioms ProbConsistencyGuard.propagate_sound
#print axioms ProbConsistencyGuard.inconsistency_refutation_sound
#print axioms ProbConsistencyGuard.conflicting_conjunction_unsat
