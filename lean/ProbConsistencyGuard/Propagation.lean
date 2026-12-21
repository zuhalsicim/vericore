-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

import ProbConsistencyGuard.Bounds

/-!
# Modular Constraint Network and Inconsistency Refutation Soundness

Defines a composable probabilistic constraint graph, iterative fixed-point
interval propagation with forward and backward tightening, monotonicity of
propagation, and the flagship Inconsistency Refutation Soundness theorem.
-/

namespace ProbConsistencyGuard

/-- Per-node probability interval assignment for a `k`-variable network. -/
abbrev State (k : Nat) := Fin k → Interval

/-- Initial uninformative state assigning `[0, 1]` to every node. -/
def initState (k : Nat) : State k := fun _ => Interval.unit

/-- Tighten node `i` by intersecting with `bounds`. -/
def updateNode {k : Nat} (st : State k) (i : Fin k) (bounds : Interval) : State k :=
  fun j => if j = i then (st j).inter bounds else st j

/-- Monotonicity ordering on states: `st2` is at least as tight as `st1` on every node. -/
def StateTighter {k : Nat} (st1 st2 : State k) : Prop :=
  ∀ i : Fin k, (st1 i).lo ≤ (st2 i).lo ∧ (st2 i).hi ≤ (st1 i).hi

theorem stateTighter_refl {k : Nat} (st : State k) : StateTighter st st :=
  fun _ => ⟨Frac.le_refl _, Frac.le_refl _⟩

theorem stateTighter_trans {k : Nat} {s1 s2 s3 : State k}
    (h12 : StateTighter s1 s2) (h23 : StateTighter s2 s3) : StateTighter s1 s3 :=
  fun i => ⟨Frac.le_trans (h12 i).1 (h23 i).1, Frac.le_trans (h23 i).2 (h12 i).2⟩

theorem updateNode_tighter {k : Nat} (st : State k) (i : Fin k) (bounds : Interval) :
    StateTighter st (updateNode st i bounds) := by
  intro j
  unfold updateNode
  split
  · exact Interval.inter_tightens (st j) bounds
  · exact ⟨Frac.le_refl _, Frac.le_refl _⟩

/-- Soundness invariant: every node's interval contains the true event probability. -/
def StateSound {n k : Nat} (μ : FinDist n) (env : Fin k → Event n) (st : State k) : Prop :=
  ∀ i : Fin k, (st i).Contains (μ.prob (env i))

theorem updateNode_sound {n k : Nat} (μ : FinDist n) (env : Fin k → Event n)
    {st : State k} {i : Fin k} {bounds : Interval}
    (hst : StateSound μ env st) (hb : bounds.Contains (μ.prob (env i))) :
    StateSound μ env (updateNode st i bounds) := by
  intro j
  unfold updateNode
  split
  · next hji =>
    subst hji
    exact Interval.inter_contains (hst j) hb
  · exact hst j

/-- Composable modular probabilistic constraints over `k` event nodes. -/
inductive Constraint (k : Nat) where
  | prior (i : Fin k) (bounds : Interval)
  | conj (a b ab : Fin k)
  | disj (a b ab : Fin k)
  | neg (a na : Fin k)
  | cond (a b ab : Fin k) (bounds : Interval)
      (hlo : Frac.zero ≤ bounds.lo) (hhi : Frac.zero ≤ bounds.hi)
  | totalProb (a b : Fin k) (cGivenA cGivenNotA : Interval)

/-- Semantics of a single constraint under a finite probability space `μ` and
    event interpretation `env`. -/
def ConstraintSatisfied {n k : Nat} (μ : FinDist n) (env : Fin k → Event n) :
    Constraint k → Prop
  | .prior i bounds => bounds.Contains (μ.prob (env i))
  | .conj a b ab => env ab = evAnd (env a) (env b)
  | .disj a b ab => env ab = evOr (env a) (env b)
  | .neg a na => env na = evNot (env a)
  | .cond a b ab bounds _ _ =>
      env ab = evAnd (env a) (env b) ∧ CondSatisfied μ (env a) (env b) bounds
  | .totalProb a b c1 c0 =>
      CondSatisfied μ (env a) (env b) c1 ∧ CondSatisfied μ (evNot (env a)) (env b) c0

/-- A model `(μ, env)` satisfies a composed network when it satisfies every module constraint. -/
def ModelSatisfies {n k : Nat} (μ : FinDist n) (env : Fin k → Event n)
    (cs : List (Constraint k)) : Prop :=
  ∀ c, c ∈ cs → ConstraintSatisfied μ env c

/-- Apply one constraint's forward and backward interval tightening rules. -/
def applyConstraint {k : Nat} (c : Constraint k) (st : State k) : State k :=
  match c with
  | .prior i bounds =>
      updateNode st i bounds
  | .conj a b ab =>
      let s1 := updateNode st ab (frechetAnd (st a) (st b))
      let s2 := updateNode s1 a (backAndLeft (s1 ab) (s1 b))
      updateNode s2 b (backAndLeft (s2 ab) (s2 a))
  | .disj a b ab =>
      let s1 := updateNode st ab (frechetOr (st a) (st b))
      let s2 := updateNode s1 a (backOrLeft (s1 ab) (s1 b))
      updateNode s2 b (backOrLeft (s2 ab) (s2 a))
  | .neg a na =>
      let s1 := updateNode st na (negInterval (st a))
      updateNode s1 a (negInterval (s1 na))
  | .cond a _ ab bounds _ _ =>
      updateNode st ab (condJointInterval (st a) bounds)
  | .totalProb a b c1 c0 =>
      updateNode st b (totalProbAffineInterval (st a) c1 c0)

/-- Single sweep applying all constraints in order. -/
def stepAll {k : Nat} (cs : List (Constraint k)) (st : State k) : State k :=
  cs.foldl (fun acc c => applyConstraint c acc) st

/-- Iterate constraint propagation for `steps` sweeps. -/
def propagate {k : Nat} : Nat → List (Constraint k) → State k → State k
  | 0, _, st => st
  | n + 1, cs, st => propagate n cs (stepAll cs st)

/-- Any node having an empty interval (`hi < lo`) flags a certified contradiction. -/
def HasEmptyNode {k : Nat} (st : State k) : Prop :=
  ∃ i : Fin k, (st i).Empty

private theorem evAnd_comm {n : Nat} (A B : Event n) : evAnd A B = evAnd B A := by
  funext i
  unfold evAnd
  exact Bool.and_comm (A i) (B i)

private theorem evOr_comm {n : Nat} (A B : Event n) : evOr A B = evOr B A := by
  funext i
  unfold evOr
  exact Bool.or_comm (A i) (B i)

private theorem evNot_not {n : Nat} (A : Event n) : evNot (evNot A) = A := by
  funext i
  unfold evNot
  exact Bool.not_not (A i)

/-- Theorem 21: The initial unit-interval state is sound for every probability space. -/
theorem initState_sound {n k : Nat} (μ : FinDist n) (env : Fin k → Event n) :
    StateSound μ env (initState k) :=
  fun i => μ.prob_in_unit (env i)

/-- Theorem 22: Applying any constraint monotonically tightens (or preserves) every interval. -/
theorem applyConstraint_monotone {k : Nat} (c : Constraint k) (st : State k) :
    StateTighter st (applyConstraint c st) := by
  cases c with
  | prior i bounds =>
      exact updateNode_tighter st i bounds
  | conj a b ab =>
      dsimp [applyConstraint]
      exact stateTighter_trans (updateNode_tighter _ _ _)
        (stateTighter_trans (updateNode_tighter _ _ _) (updateNode_tighter _ _ _))
  | disj a b ab =>
      dsimp [applyConstraint]
      exact stateTighter_trans (updateNode_tighter _ _ _)
        (stateTighter_trans (updateNode_tighter _ _ _) (updateNode_tighter _ _ _))
  | neg a na =>
      dsimp [applyConstraint]
      exact stateTighter_trans (updateNode_tighter _ _ _) (updateNode_tighter _ _ _)
  | cond a b ab bounds hlo hhi =>
      exact updateNode_tighter st ab _
  | totalProb a b c1 c0 =>
      exact updateNode_tighter st b _

/-- Theorem 23: A single constraint update preserves soundness for every satisfying model. -/
theorem applyConstraint_sound {n k : Nat} (μ : FinDist n) (env : Fin k → Event n)
    {c : Constraint k} {st : State k}
    (hst : StateSound μ env st) (hc : ConstraintSatisfied μ env c) :
    StateSound μ env (applyConstraint c st) := by
  cases c with
  | prior i bounds =>
      exact updateNode_sound μ env hst hc
  | conj a b ab =>
      dsimp [applyConstraint]
      have hab_eq : env ab = evAnd (env a) (env b) := hc
      have hs1 : StateSound μ env (updateNode st ab (frechetAnd (st a) (st b))) := by
        apply updateNode_sound μ env hst
        rw [hab_eq]
        exact frechet_and_sound μ (env a) (env b) (hst a) (hst b)
      have hs2 : StateSound μ env
          (updateNode (updateNode st ab (frechetAnd (st a) (st b))) a
            (backAndLeft (updateNode st ab (frechetAnd (st a) (st b)) ab)
                         (updateNode st ab (frechetAnd (st a) (st b)) b))) := by
        apply updateNode_sound μ env hs1
        have h_ab := hs1 ab
        rw [hab_eq] at h_ab
        exact back_and_left_sound μ (env a) (env b) h_ab (hs1 b)
      apply updateNode_sound μ env hs2
      have h_ab := hs2 ab
      rw [hab_eq, evAnd_comm] at h_ab
      exact back_and_left_sound μ (env b) (env a) h_ab (hs2 a)
  | disj a b ab =>
      dsimp [applyConstraint]
      have hab_eq : env ab = evOr (env a) (env b) := hc
      have hs1 : StateSound μ env (updateNode st ab (frechetOr (st a) (st b))) := by
        apply updateNode_sound μ env hst
        rw [hab_eq]
        exact frechet_or_sound μ (env a) (env b) (hst a) (hst b)
      have hs2 : StateSound μ env
          (updateNode (updateNode st ab (frechetOr (st a) (st b))) a
            (backOrLeft (updateNode st ab (frechetOr (st a) (st b)) ab)
                        (updateNode st ab (frechetOr (st a) (st b)) b))) := by
        apply updateNode_sound μ env hs1
        have h_ab := hs1 ab
        rw [hab_eq] at h_ab
        exact back_or_left_sound μ (env a) (env b) h_ab (hs1 b)
      apply updateNode_sound μ env hs2
      have h_ab := hs2 ab
      rw [hab_eq, evOr_comm] at h_ab
      exact back_or_left_sound μ (env b) (env a) h_ab (hs2 a)
  | neg a na =>
      dsimp [applyConstraint]
      have hna_eq : env na = evNot (env a) := hc
      have hs1 : StateSound μ env (updateNode st na (negInterval (st a))) := by
        apply updateNode_sound μ env hst
        rw [hna_eq]
        exact neg_interval_sound μ (env a) (hst a)
      apply updateNode_sound μ env hs1
      have h_na := hs1 na
      have ha_eq : env a = evNot (env na) := by
        rw [hna_eq, evNot_not]
      rw [ha_eq]
      exact neg_interval_sound μ (env na) h_na
  | cond a b ab bounds hlo hhi =>
      dsimp [applyConstraint]
      apply updateNode_sound μ env hst
      rw [hc.1]
      exact cond_joint_sound μ (env a) (env b) (hst a) hlo hhi hc.2
  | totalProb a b c1 c0 =>
      dsimp [applyConstraint]
      apply updateNode_sound μ env hst
      exact total_prob_affine_sound μ (env a) (env b) (hst a) hc.1 hc.2

private theorem foldl_monotone {k : Nat} (cs : List (Constraint k)) :
    ∀ st : State k, StateTighter st (cs.foldl (fun acc c => applyConstraint c acc) st) := by
  induction cs with
  | nil => intro st; exact stateTighter_refl st
  | cons c rest ih =>
      intro st
      simp only [List.foldl]
      exact stateTighter_trans (applyConstraint_monotone c st) (ih (applyConstraint c st))

private theorem foldl_sound {n k : Nat} (μ : FinDist n) (env : Fin k → Event n)
    (cs : List (Constraint k)) :
    ∀ st : State k, StateSound μ env st → ModelSatisfies μ env cs →
      StateSound μ env (cs.foldl (fun acc c => applyConstraint c acc) st) := by
  induction cs with
  | nil => intro st hst _; exact hst
  | cons c rest ih =>
      intro st hst hmod
      simp only [List.foldl]
      have hc : ConstraintSatisfied μ env c := hmod c (List.Mem.head rest)
      have hrest : ModelSatisfies μ env rest :=
        fun c' hc' => hmod c' (List.Mem.tail c hc')
      exact ih (applyConstraint c st) (applyConstraint_sound μ env hst hc) hrest

/-- Theorem 24: Multi-step iterative propagation is monotone in the number of sweeps. -/
theorem propagate_monotone {k : Nat} (steps : Nat) (cs : List (Constraint k)) :
    ∀ st : State k, StateTighter st (propagate steps cs st) := by
  induction steps with
  | zero => intro st; exact stateTighter_refl st
  | succ m ih =>
      intro st
      dsimp [propagate]
      exact stateTighter_trans (foldl_monotone cs st) (ih (stepAll cs st))

/-- Theorem 25: Multi-step iterative propagation preserves soundness for every satisfying model. -/
theorem propagate_sound {n k : Nat} (μ : FinDist n) (env : Fin k → Event n)
    (steps : Nat) (cs : List (Constraint k)) :
    ∀ st : State k, StateSound μ env st → ModelSatisfies μ env cs →
      StateSound μ env (propagate steps cs st) := by
  induction steps with
  | zero => intro st hst _; exact hst
  | succ m ih =>
      intro st hst hmod
      dsimp [propagate]
      exact ih (stepAll cs st) (foldl_sound μ env cs st hst hmod) hmod

/-- Theorem 26 (Flagship): Inconsistency Refutation Soundness.
    If iterative constraint propagation from `[0, 1]^k` produces an empty interval
    (`hi < lo`) on any node after any number of sweeps `steps`, then no finite
    joint probability space `(μ, env)` of any size `n` can simultaneously satisfy
    all constraints in `cs`. Certified impossibility with zero false positives. -/
theorem inconsistency_refutation_sound {k : Nat} (steps : Nat) (cs : List (Constraint k))
    (hEmpty : HasEmptyNode (propagate steps cs (initState k))) :
    ∀ (n : Nat) (μ : FinDist n) (env : Fin k → Event n), ¬ ModelSatisfies μ env cs := by
  intro n μ env hMod
  have hSound := propagate_sound μ env steps cs (initState k) (initState_sound μ env) hMod
  rcases hEmpty with ⟨i, hiEmpty⟩
  exact Interval.empty_no_witness hiEmpty ⟨μ.prob (env i), hSound i⟩

/-- Concrete inconsistent 3-node composed model:
    `P(A) ∈ [4/5, 1]`, `P(B) ∈ [4/5, 1]`, `P(A ∧ B) ∈ [0, 1/2]`.
    Fréchet conjunction forces `P(A ∧ B) ≥ 3/5 > 1/2`. -/
def conflictingConjunctionModel : List (Constraint 3) :=
  let fourFifths := Frac.ofNatRatio 4 5 (by decide)
  [ .prior ⟨0, by decide⟩ ⟨fourFifths, Frac.one⟩
  , .prior ⟨1, by decide⟩ ⟨fourFifths, Frac.one⟩
  , .prior ⟨2, by decide⟩ ⟨Frac.zero, half⟩
  , .conj ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
  ]

/-- Theorem 27: End-to-end certified impossibility witness for `conflictingConjunctionModel`. -/
theorem conflicting_conjunction_unsat :
    ∀ (n : Nat) (μ : FinDist n) (env : Fin 3 → Event n),
      ¬ ModelSatisfies μ env conflictingConjunctionModel := by
  apply inconsistency_refutation_sound 1 conflictingConjunctionModel
  exact ⟨⟨2, by decide⟩, by decide⟩

end ProbConsistencyGuard
