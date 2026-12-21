-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

import ProbConsistencyGuard.Rational

/-!
# Finite Probability Distributions and Event Algebra

Models arbitrary finite discrete probability spaces via positive integer weights
over `Fin n` and proves exact probability identities (unit bounds, complement,
inclusion-exclusion, monotonicity, and law of total probability).
-/

namespace ProbConsistencyGuard

/-- Recursive sum of a natural-valued function on `Fin n`. -/
def sumFin : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + sumFin (fun i => f i.succ)

theorem sumFin_add : ∀ {n : Nat} (f g : Fin n → Nat),
    sumFin (fun i => f i + g i) = sumFin f + sumFin g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [sumFin]
    rw [sumFin_add (fun i : Fin n => f i.succ) (fun i : Fin n => g i.succ)]
    ac_rfl

theorem sumFin_le : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i ≤ g i) → sumFin f ≤ sumFin g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, f, g, h => by
    simp only [sumFin]
    exact Nat.add_le_add (h ⟨0, Nat.zero_lt_succ n⟩) (sumFin_le (fun i : Fin n => h i.succ))

theorem sumFin_congr : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i = g i) → sumFin f = sumFin g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [sumFin]
    rw [h ⟨0, Nat.zero_lt_succ n⟩, sumFin_congr (fun i : Fin n => h i.succ)]

/-- A finite probability space over `Fin n` with non-negative integer weights
    summing to a strictly positive total mass. Any finite rational distribution
    can be represented exactly by clearing denominators. -/
structure FinDist (n : Nat) where
  weight : Fin n → Nat
  total_pos : 0 < sumFin weight

/-- Boolean event over `Fin n`. -/
abbrev Event (n : Nat) := Fin n → Bool

def evAnd {n : Nat} (A B : Event n) : Event n := fun i => A i && B i
def evOr {n : Nat} (A B : Event n) : Event n := fun i => A i || B i
def evNot {n : Nat} (A : Event n) : Event n := fun i => !(A i)

namespace FinDist

/-- Total probability mass (common positive denominator). -/
def total {n : Nat} (μ : FinDist n) : Nat := sumFin μ.weight

/-- Indicator-weighted mass of an event at outcome `i`. -/
def indicator {n : Nat} (μ : FinDist n) (E : Event n) (i : Fin n) : Nat :=
  if E i then μ.weight i else 0

/-- Total mass of an event `E`. -/
def mass {n : Nat} (μ : FinDist n) (E : Event n) : Nat :=
  sumFin (μ.indicator E)

/-- Exact rational probability `P_μ(E) = mass(E) / total`. -/
def prob {n : Nat} (μ : FinDist n) (E : Event n) : Frac :=
  Frac.ofNatRatio (μ.mass E) μ.total μ.total_pos

theorem mass_le_total {n : Nat} (μ : FinDist n) (E : Event n) : μ.mass E ≤ μ.total := by
  unfold mass total indicator
  apply sumFin_le
  intro i
  cases E i <;> simp

theorem mass_not_add {n : Nat} (μ : FinDist n) (A : Event n) :
    μ.mass (evNot A) + μ.mass A = μ.total := by
  unfold mass total
  rw [← sumFin_add]
  apply sumFin_congr
  intro i
  unfold indicator evNot
  cases A i <;> simp

theorem mass_and_add_or {n : Nat} (μ : FinDist n) (A B : Event n) :
    μ.mass (evAnd A B) + μ.mass (evOr A B) = μ.mass A + μ.mass B := by
  unfold mass
  rw [← sumFin_add, ← sumFin_add]
  apply sumFin_congr
  intro i
  unfold indicator evAnd evOr
  cases A i <;> cases B i <;> simp

theorem mass_total_binary {n : Nat} (μ : FinDist n) (A B : Event n) :
    μ.mass (evAnd A B) + μ.mass (evAnd (evNot A) B) = μ.mass B := by
  unfold mass
  rw [← sumFin_add]
  apply sumFin_congr
  intro i
  unfold indicator evAnd evNot
  cases A i <;> cases B i <;> simp

theorem mass_and_le_left {n : Nat} (μ : FinDist n) (A B : Event n) :
    μ.mass (evAnd A B) ≤ μ.mass A := by
  unfold mass
  apply sumFin_le
  intro i
  unfold indicator evAnd
  cases A i <;> cases B i <;> simp

theorem mass_and_le_right {n : Nat} (μ : FinDist n) (A B : Event n) :
    μ.mass (evAnd A B) ≤ μ.mass B := by
  unfold mass
  apply sumFin_le
  intro i
  unfold indicator evAnd
  cases A i <;> cases B i <;> simp

theorem mass_le_or_left {n : Nat} (μ : FinDist n) (A B : Event n) :
    μ.mass A ≤ μ.mass (evOr A B) := by
  unfold mass
  apply sumFin_le
  intro i
  unfold indicator evOr
  cases A i <;> cases B i <;> simp

theorem mass_le_or_right {n : Nat} (μ : FinDist n) (A B : Event n) :
    μ.mass B ≤ μ.mass (evOr A B) := by
  unfold mass
  apply sumFin_le
  intro i
  unfold indicator evOr
  cases A i <;> cases B i <;> simp

/-- Theorem 9: Every event probability lies in `[0, 1]`. -/
theorem prob_in_unit {n : Nat} (μ : FinDist n) (E : Event n) :
    Interval.unit.Contains (μ.prob E) := by
  constructor
  · change Frac.zero ≤ μ.prob E
    rw [Frac.zero_le_iff]
    change (0 : Int) ≤ (μ.mass E : Int)
    exact Int.natCast_nonneg _
  · change μ.prob E ≤ Frac.one
    rw [Frac.le_one_iff]
    change (μ.mass E : Int) ≤ (μ.total : Int)
    exact Int.ofNat_le.mpr (mass_le_total μ E)

/-- Theorem 10: Exact complement law `P(¬A) ≈ 1 - P(A)`. -/
theorem prob_not_equiv {n : Nat} (μ : FinDist n) (A : Event n) :
    Frac.equiv (μ.prob (evNot A)) (Frac.one - μ.prob A) := by
  unfold Frac.equiv prob Frac.ofNatRatio Frac.one
  change (μ.mass (evNot A) : Int) * ((1 * μ.total : Nat) : Int) =
         ((1 : Int) * (μ.total : Int) - (μ.mass A : Int) * (1 : Int)) * (μ.total : Int)
  have h := mass_not_add μ A
  have hi : (μ.mass (evNot A) : Int) + (μ.mass A : Int) = (μ.total : Int) := by
    exact_mod_cast h
  simp only [Nat.one_mul, Int.one_mul, Int.mul_one]
  have hsub : (μ.mass (evNot A) : Int) = (μ.total : Int) - (μ.mass A : Int) := by
    rw [← hi, Int.add_sub_cancel]
  rw [hsub]

/-- Theorem 11: Exact inclusion-exclusion law `P(A ∧ B) + P(A ∨ B) ≈ P(A) + P(B)`. -/
theorem prob_inclusion_exclusion {n : Nat} (μ : FinDist n) (A B : Event n) :
    Frac.equiv (μ.prob (evAnd A B) + μ.prob (evOr A B)) (μ.prob A + μ.prob B) := by
  unfold Frac.equiv prob Frac.ofNatRatio
  change ((μ.mass (evAnd A B) : Int) * (μ.total : Int) +
          (μ.mass (evOr A B) : Int) * (μ.total : Int)) * ((μ.total * μ.total : Nat) : Int) =
         ((μ.mass A : Int) * (μ.total : Int) +
          (μ.mass B : Int) * (μ.total : Int)) * ((μ.total * μ.total : Nat) : Int)
  have h : (μ.mass (evAnd A B) : Int) + (μ.mass (evOr A B) : Int) =
           (μ.mass A : Int) + (μ.mass B : Int) := by
    exact_mod_cast mass_and_add_or μ A B
  rw [← Int.add_mul, ← Int.add_mul, h]

/-- Theorem 12: Exact binary law of total probability `P(B) ≈ P(A ∧ B) + P(¬A ∧ B)`. -/
theorem prob_total_binary {n : Nat} (μ : FinDist n) (A B : Event n) :
    Frac.equiv (μ.prob B) (μ.prob (evAnd A B) + μ.prob (evAnd (evNot A) B)) := by
  unfold Frac.equiv prob Frac.ofNatRatio
  change (μ.mass B : Int) * ((μ.total * μ.total : Nat) : Int) =
         ((μ.mass (evAnd A B) : Int) * (μ.total : Int) +
          (μ.mass (evAnd (evNot A) B) : Int) * (μ.total : Int)) * (μ.total : Int)
  have h : (μ.mass (evAnd A B) : Int) + (μ.mass (evAnd (evNot A) B) : Int) = (μ.mass B : Int) := by
    exact_mod_cast mass_total_binary μ A B
  rw [← Int.add_mul, h, Int.natCast_mul, Int.mul_assoc]

theorem prob_and_le_left {n : Nat} (μ : FinDist n) (A B : Event n) :
    μ.prob (evAnd A B) ≤ μ.prob A := by
  change (μ.mass (evAnd A B) : Int) * (μ.total : Int) ≤ (μ.mass A : Int) * (μ.total : Int)
  exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (mass_and_le_left μ A B))
    (Int.natCast_nonneg _)

theorem prob_and_le_right {n : Nat} (μ : FinDist n) (A B : Event n) :
    μ.prob (evAnd A B) ≤ μ.prob B := by
  change (μ.mass (evAnd A B) : Int) * (μ.total : Int) ≤ (μ.mass B : Int) * (μ.total : Int)
  exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (mass_and_le_right μ A B))
    (Int.natCast_nonneg _)

theorem prob_le_or_left {n : Nat} (μ : FinDist n) (A B : Event n) :
    μ.prob A ≤ μ.prob (evOr A B) := by
  change (μ.mass A : Int) * (μ.total : Int) ≤ (μ.mass (evOr A B) : Int) * (μ.total : Int)
  exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (mass_le_or_left μ A B))
    (Int.natCast_nonneg _)

theorem prob_le_or_right {n : Nat} (μ : FinDist n) (A B : Event n) :
    μ.prob B ≤ μ.prob (evOr A B) := by
  change (μ.mass B : Int) * (μ.total : Int) ≤ (μ.mass (evOr A B) : Int) * (μ.total : Int)
  exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (mass_le_or_right μ A B))
    (Int.natCast_nonneg _)

/-- Exact lower bound `P(A) + P(B) - 1 ≤ P(A ∧ B)`. -/
theorem prob_and_lower {n : Nat} (μ : FinDist n) (A B : Event n) :
    μ.prob A + μ.prob B - Frac.one ≤ μ.prob (evAnd A B) := by
  have h1 : (μ.mass (evAnd A B) : Int) + (μ.mass (evOr A B) : Int) =
            (μ.mass A : Int) + (μ.mass B : Int) := by
    exact_mod_cast mass_and_add_or μ A B
  have h2 : (μ.mass (evOr A B) : Int) ≤ (μ.total : Int) :=
    Int.ofNat_le.mpr (mass_le_total μ (evOr A B))
  have hmass : (μ.mass A : Int) + (μ.mass B : Int) - (μ.total : Int) ≤ (μ.mass (evAnd A B) : Int) := by
    rw [← h1]
    have h := Int.sub_le_sub_left h2 ((μ.mass (evAnd A B) : Int) + (μ.mass (evOr A B) : Int))
    rw [Int.add_sub_cancel] at h
    exact h
  change (((μ.mass A : Int) * (μ.total : Int) + (μ.mass B : Int) * (μ.total : Int)) * (1 : Int) -
          (1 : Int) * ((μ.total * μ.total : Nat) : Int)) * (μ.total : Int)
      ≤ (μ.mass (evAnd A B) : Int) * (((μ.total * μ.total) * 1 : Nat) : Int)
  simp only [Nat.mul_one, Int.mul_one, Int.one_mul, Int.natCast_mul]
  have htt : (0 : Int) ≤ (μ.total : Int) * (μ.total : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hmul := Int.mul_le_mul_of_nonneg_right hmass htt
  have hl :
      ((μ.mass A : Int) * (μ.total : Int) + (μ.mass B : Int) * (μ.total : Int) -
       (μ.total : Int) * (μ.total : Int)) * (μ.total : Int) =
      ((μ.mass A : Int) + (μ.mass B : Int) - (μ.total : Int)) *
      ((μ.total : Int) * (μ.total : Int)) := by
    rw [← Int.add_mul, ← Int.sub_mul, Int.mul_assoc]
  rw [hl]
  exact hmul

/-- Exact upper bound `P(A ∨ B) ≤ P(A) + P(B)`. -/
theorem prob_or_upper {n : Nat} (μ : FinDist n) (A B : Event n) :
    μ.prob (evOr A B) ≤ μ.prob A + μ.prob B := by
  have h1 : (μ.mass (evAnd A B) : Int) + (μ.mass (evOr A B) : Int) =
            (μ.mass A : Int) + (μ.mass B : Int) := by
    exact_mod_cast mass_and_add_or μ A B
  have hnn : (0 : Int) ≤ (μ.mass (evAnd A B) : Int) := Int.natCast_nonneg _
  have hmass : (μ.mass (evOr A B) : Int) ≤ (μ.mass A : Int) + (μ.mass B : Int) := by
    rw [← h1]
    have h := Int.add_le_add_right hnn (μ.mass (evOr A B) : Int)
    rw [Int.zero_add] at h
    exact h
  change (μ.mass (evOr A B) : Int) * ((μ.total * μ.total : Nat) : Int)
      ≤ ((μ.mass A : Int) * (μ.total : Int) + (μ.mass B : Int) * (μ.total : Int)) * (μ.total : Int)
  simp only [Int.natCast_mul]
  have htt : (0 : Int) ≤ (μ.total : Int) * (μ.total : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hmul := Int.mul_le_mul_of_nonneg_right hmass htt
  have hr :
      ((μ.mass A : Int) * (μ.total : Int) + (μ.mass B : Int) * (μ.total : Int)) * (μ.total : Int) =
      ((μ.mass A : Int) + (μ.mass B : Int)) * ((μ.total : Int) * (μ.total : Int)) := by
    rw [← Int.add_mul, Int.mul_assoc]
  rw [hr]
  exact hmul

/-- Reverse conjunction bound `P(A) ≤ P(A ∧ B) + 1 - P(B)`. -/
theorem prob_left_le_and_add_one_sub_right {n : Nat} (μ : FinDist n) (A B : Event n) :
    μ.prob A ≤ μ.prob (evAnd A B) + (Frac.one - μ.prob B) := by
  have h1 : (μ.mass (evAnd A B) : Int) + (μ.mass (evOr A B) : Int) =
            (μ.mass A : Int) + (μ.mass B : Int) := by
    exact_mod_cast mass_and_add_or μ A B
  have h2 : (μ.mass (evOr A B) : Int) ≤ (μ.total : Int) :=
    Int.ofNat_le.mpr (mass_le_total μ (evOr A B))
  have hmass : (μ.mass A : Int) ≤ (μ.mass (evAnd A B) : Int) + ((μ.total : Int) - (μ.mass B : Int)) := by
    have ha : (μ.mass A : Int) + (μ.mass B : Int) ≤ (μ.mass (evAnd A B) : Int) + (μ.total : Int) := by
      rw [← h1]
      exact Int.add_le_add_left h2 _
    have hb := Int.sub_le_sub_right ha (μ.mass B : Int)
    rw [Int.add_sub_cancel, Int.add_sub_assoc] at hb
    exact hb
  change (μ.mass A : Int) * ((μ.total * (1 * μ.total) : Nat) : Int)
      ≤ ((μ.mass (evAnd A B) : Int) * ((1 * μ.total : Nat) : Int) +
         ((1 : Int) * (μ.total : Int) - (μ.mass B : Int) * (1 : Int)) * (μ.total : Int)) * (μ.total : Int)
  simp only [Nat.one_mul, Int.one_mul, Int.mul_one, Int.natCast_mul]
  have htt : (0 : Int) ≤ (μ.total : Int) * (μ.total : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hmul := Int.mul_le_mul_of_nonneg_right hmass htt
  have hr :
      ((μ.mass (evAnd A B) : Int) * (μ.total : Int) +
       ((μ.total : Int) - (μ.mass B : Int)) * (μ.total : Int)) * (μ.total : Int) =
      ((μ.mass (evAnd A B) : Int) + ((μ.total : Int) - (μ.mass B : Int))) *
      ((μ.total : Int) * (μ.total : Int)) := by
    rw [← Int.add_mul, Int.mul_assoc]
  rw [hr]
  exact hmul

/-- Reverse disjunction bound `P(A ∨ B) - P(B) ≤ P(A)`. -/
theorem prob_or_sub_right_le_left {n : Nat} (μ : FinDist n) (A B : Event n) :
    μ.prob (evOr A B) - μ.prob B ≤ μ.prob A := by
  have h1 : (μ.mass (evAnd A B) : Int) + (μ.mass (evOr A B) : Int) =
            (μ.mass A : Int) + (μ.mass B : Int) := by
    exact_mod_cast mass_and_add_or μ A B
  have hnn : (0 : Int) ≤ (μ.mass (evAnd A B) : Int) := Int.natCast_nonneg _
  have hmass : (μ.mass (evOr A B) : Int) - (μ.mass B : Int) ≤ (μ.mass A : Int) := by
    have ha : (μ.mass (evOr A B) : Int) ≤ (μ.mass A : Int) + (μ.mass B : Int) := by
      rw [← h1]
      have h := Int.add_le_add_right hnn (μ.mass (evOr A B) : Int)
      rw [Int.zero_add] at h
      exact h
    have hb := Int.sub_le_sub_right ha (μ.mass B : Int)
    rw [Int.add_sub_cancel] at hb
    exact hb
  change ((μ.mass (evOr A B) : Int) * (μ.total : Int) - (μ.mass B : Int) * (μ.total : Int)) * (μ.total : Int)
      ≤ (μ.mass A : Int) * ((μ.total * μ.total : Nat) : Int)
  simp only [Int.natCast_mul]
  have htt : (0 : Int) ≤ (μ.total : Int) * (μ.total : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hmul := Int.mul_le_mul_of_nonneg_right hmass htt
  have hl :
      ((μ.mass (evOr A B) : Int) * (μ.total : Int) - (μ.mass B : Int) * (μ.total : Int)) * (μ.total : Int) =
      ((μ.mass (evOr A B) : Int) - (μ.mass B : Int)) * ((μ.total : Int) * (μ.total : Int)) := by
    rw [← Int.sub_mul, Int.mul_assoc]
  rw [hl]
  exact hmul

end FinDist
end ProbConsistencyGuard
