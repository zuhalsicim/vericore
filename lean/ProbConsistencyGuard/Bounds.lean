-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

import ProbConsistencyGuard.Distribution

/-!
# Sound Probabilistic Interval Operators

Proves soundness of Fréchet-Hoeffding conjunction/disjunction bounds,
negation, backward marginal tightening, conditional joint bounds, tight
dependency-free Law of Total Probability propagation, and a constructive
counterexample to naive independence.
-/

namespace ProbConsistencyGuard

/-- Fréchet-Hoeffding conjunction enclosure:
    `[max(0, I.lo + J.lo - 1), min(I.hi, J.hi)]`. -/
def frechetAnd (I J : Interval) : Interval :=
  ⟨Frac.max Frac.zero (I.lo + J.lo - Frac.one), Frac.min I.hi J.hi⟩

/-- Fréchet-Hoeffding disjunction enclosure:
    `[max(I.lo, J.lo), min(1, I.hi + J.hi)]`. -/
def frechetOr (I J : Interval) : Interval :=
  ⟨Frac.max I.lo J.lo, Frac.min Frac.one (I.hi + J.hi)⟩

/-- Exact complement enclosure `[1 - I.hi, 1 - I.lo]`. -/
def negInterval (I : Interval) : Interval :=
  ⟨Frac.one - I.hi, Frac.one - I.lo⟩

/-- Backward marginal enclosure for `A` from `P(A ∧ B) ∈ AB` and `P(B) ∈ B`:
    `[AB.lo, min(1, AB.hi + (1 - B.lo))]`. -/
def backAndLeft (AB B : Interval) : Interval :=
  ⟨AB.lo, Frac.min Frac.one (AB.hi + (Frac.one - B.lo))⟩

/-- Backward marginal enclosure for `A` from `P(A ∨ B) ∈ AoB` and `P(B) ∈ B`:
    `[max(0, AoB.lo - B.hi), AoB.hi]`. -/
def backOrLeft (AoB B : Interval) : Interval :=
  ⟨Frac.max Frac.zero (AoB.lo - B.hi), AoB.hi⟩

/-- Conditional joint enclosure `P(A ∧ B) ∈ [C.lo * A.lo, C.hi * A.hi]`
    assuming `P(B | A) ∈ C` and non-negative conditional bounds. -/
def condJointInterval (A C : Interval) : Interval :=
  ⟨C.lo * A.lo, C.hi * A.hi⟩

/-- Tight affine Law of Total Probability enclosure for `P(B)` given
    `P(A) ∈ A`, `P(B | A) ∈ C1`, and `P(B | ¬A) ∈ C0`.
    Evaluating the affine combination at the endpoints of `A` eliminates
    the dependency bloat between `P(A)` and `1 - P(A)`. -/
def totalProbAffineInterval (A C1 C0 : Interval) : Interval :=
  let lo0 := C1.lo * A.lo + C0.lo * (Frac.one - A.lo)
  let lo1 := C1.lo * A.hi + C0.lo * (Frac.one - A.hi)
  let hi0 := C1.hi * A.lo + C0.hi * (Frac.one - A.lo)
  let hi1 := C1.hi * A.hi + C0.hi * (Frac.one - A.hi)
  ⟨Frac.min lo0 lo1, Frac.max hi0 hi1⟩

/-- Bilinear (division-free) conditional probability satisfaction predicate:
    `C.lo * P(A) ≤ P(A ∧ B) ≤ C.hi * P(A)`. Valid even when `P(A) = 0`. -/
def CondSatisfied {n : Nat} (μ : FinDist n) (A B : Event n) (C : Interval) : Prop :=
  C.lo * μ.prob A ≤ μ.prob (evAnd A B) ∧ μ.prob (evAnd A B) ≤ C.hi * μ.prob A

/-- Theorem 13: Soundness of Fréchet-Hoeffding conjunction bounds. -/
theorem frechet_and_sound {n : Nat} (μ : FinDist n) (A B : Event n) {I J : Interval}
    (hA : I.Contains (μ.prob A)) (hB : J.Contains (μ.prob B)) :
    (frechetAnd I J).Contains (μ.prob (evAnd A B)) := by
  constructor
  · apply Frac.max_le
    · exact (μ.prob_in_unit (evAnd A B)).1
    · have hsum : I.lo + J.lo ≤ μ.prob A + μ.prob B := Frac.add_le_add hA.1 hB.1
      have hsub : I.lo + J.lo - Frac.one ≤ μ.prob A + μ.prob B - Frac.one :=
        Frac.sub_le_sub hsum (Frac.le_refl Frac.one)
      exact Frac.le_trans hsub (μ.prob_and_lower A B)
  · apply Frac.le_min
    · exact Frac.le_trans (μ.prob_and_le_left A B) hA.2
    · exact Frac.le_trans (μ.prob_and_le_right A B) hB.2

/-- Theorem 14: Soundness of Fréchet-Hoeffding disjunction bounds. -/
theorem frechet_or_sound {n : Nat} (μ : FinDist n) (A B : Event n) {I J : Interval}
    (hA : I.Contains (μ.prob A)) (hB : J.Contains (μ.prob B)) :
    (frechetOr I J).Contains (μ.prob (evOr A B)) := by
  constructor
  · apply Frac.max_le
    · exact Frac.le_trans hA.1 (μ.prob_le_or_left A B)
    · exact Frac.le_trans hB.1 (μ.prob_le_or_right A B)
  · apply Frac.le_min
    · exact (μ.prob_in_unit (evOr A B)).2
    · have hsum : μ.prob A + μ.prob B ≤ I.hi + J.hi := Frac.add_le_add hA.2 hB.2
      exact Frac.le_trans (μ.prob_or_upper A B) hsum

/-- Theorem 15: Soundness of complement interval propagation. -/
theorem neg_interval_sound {n : Nat} (μ : FinDist n) (A : Event n) {I : Interval}
    (hA : I.Contains (μ.prob A)) :
    (negInterval I).Contains (μ.prob (evNot A)) := by
  have heq := μ.prob_not_equiv A
  constructor
  · have h1 : Frac.one - I.hi ≤ Frac.one - μ.prob A :=
      Frac.sub_le_sub (Frac.le_refl Frac.one) hA.2
    exact Frac.le_trans h1 (Frac.le_of_equiv (Frac.equiv_symm heq))
  · have h2 : Frac.one - μ.prob A ≤ Frac.one - I.lo :=
      Frac.sub_le_sub (Frac.le_refl Frac.one) hA.1
    exact Frac.le_trans (Frac.le_of_equiv heq) h2

/-- Theorem 16: Soundness of backward conjunction marginal tightening. -/
theorem back_and_left_sound {n : Nat} (μ : FinDist n) (A B : Event n) {AB IB : Interval}
    (hAB : AB.Contains (μ.prob (evAnd A B))) (hB : IB.Contains (μ.prob B)) :
    (backAndLeft AB IB).Contains (μ.prob A) := by
  constructor
  · exact Frac.le_trans hAB.1 (μ.prob_and_le_left A B)
  · apply Frac.le_min
    · exact (μ.prob_in_unit A).2
    · have h1 : Frac.one - μ.prob B ≤ Frac.one - IB.lo :=
        Frac.sub_le_sub (Frac.le_refl Frac.one) hB.1
      have h2 : μ.prob (evAnd A B) + (Frac.one - μ.prob B) ≤ AB.hi + (Frac.one - IB.lo) :=
        Frac.add_le_add hAB.2 h1
      exact Frac.le_trans (μ.prob_left_le_and_add_one_sub_right A B) h2

/-- Theorem 17: Soundness of backward disjunction marginal tightening. -/
theorem back_or_left_sound {n : Nat} (μ : FinDist n) (A B : Event n) {AoB IB : Interval}
    (hAoB : AoB.Contains (μ.prob (evOr A B))) (hB : IB.Contains (μ.prob B)) :
    (backOrLeft AoB IB).Contains (μ.prob A) := by
  constructor
  · apply Frac.max_le
    · exact (μ.prob_in_unit A).1
    · have h1 : AoB.lo - IB.hi ≤ μ.prob (evOr A B) - μ.prob B :=
        Frac.sub_le_sub hAoB.1 hB.2
      exact Frac.le_trans h1 (μ.prob_or_sub_right_le_left A B)
  · exact Frac.le_trans (μ.prob_le_or_left A B) hAoB.2

/-- Theorem 18: Soundness of modular conditional joint propagation. -/
theorem cond_joint_sound {n : Nat} (μ : FinDist n) (A B : Event n) {IA IC : Interval}
    (hA : IA.Contains (μ.prob A))
    (hIC_lo : Frac.zero ≤ IC.lo)
    (hIC_hi : Frac.zero ≤ IC.hi)
    (hC : CondSatisfied μ A B IC) :
    (condJointInterval IA IC).Contains (μ.prob (evAnd A B)) := by
  constructor
  · have h1 : IC.lo * IA.lo ≤ IC.lo * μ.prob A :=
      Frac.mul_le_mul_of_nonneg_left hIC_lo hA.1
    exact Frac.le_trans h1 hC.1
  · have h2 : IC.hi * μ.prob A ≤ IC.hi * IA.hi :=
      Frac.mul_le_mul_of_nonneg_left hIC_hi hA.2
    exact Frac.le_trans hC.2 h2

/-- Theorem 19: Soundness of tight affine Law of Total Probability propagation. -/
theorem total_prob_affine_sound {n : Nat} (μ : FinDist n) (A B : Event n) {IA C1 C0 : Interval}
    (hA : IA.Contains (μ.prob A))
    (hC1 : CondSatisfied μ A B C1)
    (hC0 : CondSatisfied μ (evNot A) B C0) :
    (totalProbAffineInterval IA C1 C0).Contains (μ.prob B) := by
  have hnot := μ.prob_not_equiv A
  have htot := μ.prob_total_binary A B
  constructor
  · have hlo_aff := Frac.affine_convex_lower (c1 := C1.lo) (c0 := C0.lo) hA.1 hA.2
    have h0_eq : Frac.equiv (C0.lo * μ.prob (evNot A)) (C0.lo * (Frac.one - μ.prob A)) :=
      Frac.equiv_mul_left C0.lo hnot
    have h0_le : C0.lo * (Frac.one - μ.prob A) ≤ μ.prob (evAnd (evNot A) B) :=
      Frac.le_trans (Frac.le_of_equiv (Frac.equiv_symm h0_eq)) hC0.1
    have hsum :
        C1.lo * μ.prob A + C0.lo * (Frac.one - μ.prob A) ≤
        μ.prob (evAnd A B) + μ.prob (evAnd (evNot A) B) :=
      Frac.add_le_add hC1.1 h0_le
    exact Frac.le_trans hlo_aff (Frac.le_trans hsum (Frac.le_of_equiv (Frac.equiv_symm htot)))
  · have hhi_aff := Frac.affine_convex_upper (c1 := C1.hi) (c0 := C0.hi) hA.1 hA.2
    have h0_eq : Frac.equiv (C0.hi * μ.prob (evNot A)) (C0.hi * (Frac.one - μ.prob A)) :=
      Frac.equiv_mul_left C0.hi hnot
    have h0_le : μ.prob (evAnd (evNot A) B) ≤ C0.hi * (Frac.one - μ.prob A) :=
      Frac.le_trans hC0.2 (Frac.le_of_equiv h0_eq)
    have hsum :
        μ.prob (evAnd A B) + μ.prob (evAnd (evNot A) B) ≤
        C1.hi * μ.prob A + C0.hi * (Frac.one - μ.prob A) :=
      Frac.add_le_add hC1.2 h0_le
    exact Frac.le_trans (Frac.le_of_equiv htot) (Frac.le_trans hsum hhi_aff)

/-- Constructive 2-outcome uniform distribution on `{0, 1}`. -/
def uniformTwo : FinDist 2 where
  weight := fun _ => 1
  total_pos := by decide

/-- Event `{0}` on `Fin 2`. -/
def evZero : Event 2 := fun i => i.val == 0

/-- Event `{1}` on `Fin 2` (complement of `evZero`). -/
def evOne : Event 2 := fun i => i.val == 1

/-- Rational constant `1/2`. -/
def half : Frac := Frac.ofNatRatio 1 2 (by decide)

/-- Rational constant `1/4` (naive independence prediction for `1/2 * 1/2`). -/
def quarter : Frac := Frac.ofNatRatio 1 4 (by decide)

/-- Theorem 20: Constructive naive-independence pitfall witness.
    There exist two joint models with exact marginals `P(A) = 1/2` and `P(B) = 1/2`:
    - anti-correlated (`B = ¬A`), where `P(A ∧ B) = 0 ≠ 1/4`,
    - fully correlated (`B = A`), where `P(A ∧ B) = 1/2 ≠ 1/4`.
    Both violate the independence point estimate `1/4`, yet both are enclosed by
    the Fréchet-Hoeffding conjunction interval `frechetAnd [1/2, 1/2] [1/2, 1/2] = [0, 1/2]`. -/
theorem naive_independence_pitfall :
    let Ihalf := Interval.point half
    (Frac.equiv (uniformTwo.prob evZero) half) ∧
    (Frac.equiv (uniformTwo.prob evOne) half) ∧
    (Frac.equiv (uniformTwo.prob (evAnd evZero evOne)) Frac.zero) ∧
    (¬ Frac.equiv (uniformTwo.prob (evAnd evZero evOne)) quarter) ∧
    ((frechetAnd Ihalf Ihalf).Contains (uniformTwo.prob (evAnd evZero evOne))) ∧
    (Frac.equiv (uniformTwo.prob (evAnd evZero evZero)) half) ∧
    (¬ Frac.equiv (uniformTwo.prob (evAnd evZero evZero)) quarter) ∧
    ((frechetAnd Ihalf Ihalf).Contains (uniformTwo.prob (evAnd evZero evZero))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · exact frechet_and_sound uniformTwo evZero evOne
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  · decide
  · decide
  · exact frechet_and_sound uniformTwo evZero evZero
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩

end ProbConsistencyGuard
