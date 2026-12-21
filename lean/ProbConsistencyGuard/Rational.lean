-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

/-!
# Exact Rational Probability Arithmetic and Interval Primitives

Zero-dependency constructive rational arithmetic (`Frac`) and closed rational
intervals (`Interval`) for verified probability bound propagation.
-/

namespace ProbConsistencyGuard

/-- Exact unreduced rational number `num / den` with strictly positive denominator. -/
structure Frac where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving DecidableEq

namespace Frac

/-- Cast positive denominator into `Int` with positivity proof. -/
theorem den_int_pos (q : Frac) : (0 : Int) < (q.den : Int) :=
  Int.ofNat_lt.mpr q.den_pos

theorem den_int_nonneg (q : Frac) : (0 : Int) ≤ (q.den : Int) :=
  Int.le_of_lt (den_int_pos q)

/-- Exact zero `0 / 1`. -/
def zero : Frac := ⟨0, 1, Nat.zero_lt_one⟩

/-- Exact one `1 / 1`. -/
def one : Frac := ⟨1, 1, Nat.zero_lt_one⟩

/-- Construct a rational from integer numerator and positive natural denominator. -/
def ofInt (n : Int) : Frac := ⟨n, 1, Nat.zero_lt_one⟩

/-- Construct a non-negative rational `num / den` given `0 < den`. -/
def ofNatRatio (n d : Nat) (hd : 0 < d) : Frac := ⟨(n : Int), d, hd⟩

/-- Rational equivalence via cross-multiplication. -/
def equiv (a b : Frac) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

/-- Rational ordering `a ≤ b` via cross-multiplication. -/
def le (a b : Frac) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

/-- Strict rational ordering `a < b` via cross-multiplication. -/
def lt (a b : Frac) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

instance : LE Frac := ⟨le⟩
instance : LT Frac := ⟨lt⟩

instance (a b : Frac) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

instance (a b : Frac) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

instance (a b : Frac) : Decidable (equiv a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

def add (a b : Frac) : Frac :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : Frac) : Frac :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : Frac) : Frac :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

instance : Add Frac := ⟨add⟩
instance : Sub Frac := ⟨sub⟩
instance : Mul Frac := ⟨mul⟩

def max (a b : Frac) : Frac :=
  if a ≤ b then b else a

def min (a b : Frac) : Frac :=
  if a ≤ b then a else b

/-- Theorem 1: Reflexivity of rational ordering. -/
theorem le_refl (a : Frac) : a ≤ a := by
  change a.num * (a.den : Int) ≤ a.num * (a.den : Int)
  exact Int.le_refl _

/-- Theorem 2: Transitivity of rational ordering. -/
theorem le_trans {a b c : Frac} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at hab
  change b.num * (c.den : Int) ≤ c.num * (b.den : Int) at hbc
  change a.num * (c.den : Int) ≤ c.num * (a.den : Int)
  have hb : (0 : Int) < (b.den : Int) := den_int_pos b
  have ha : (0 : Int) ≤ (a.den : Int) := den_int_nonneg a
  have hc : (0 : Int) ≤ (c.den : Int) := den_int_nonneg c
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab hc
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc ha
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have hcomb : a.num * (b.den : Int) * (c.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.le_trans h1 (hmid ▸ h2)
  have hrewrite : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    have hl : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    have hr : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
    rw [hl, hr]
    exact hcomb
  exact Int.le_of_mul_le_mul_right hrewrite hb

/-- Theorem 3: Totality of rational ordering. -/
theorem le_total (a b : Frac) : a ≤ b ∨ b ≤ a := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) ∨ b.num * (a.den : Int) ≤ a.num * (b.den : Int)
  exact Int.le_total _ _

theorem lt_iff_not_le (a b : Frac) : a < b ↔ ¬ (b ≤ a) := by
  change a.num * (b.den : Int) < b.num * (a.den : Int) ↔ ¬ (b.num * (a.den : Int) ≤ a.num * (b.den : Int))
  exact Int.not_le.symm

theorem le_of_equiv {a b : Frac} (h : equiv a b) : a ≤ b := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  exact Int.le_of_eq h

theorem equiv_symm {a b : Frac} (h : equiv a b) : equiv b a := h.symm

theorem equiv_mul_left (c : Frac) {a b : Frac} (h : equiv a b) : equiv (c * a) (c * b) := by
  unfold equiv at h ⊢
  change (c.num * a.num) * ((c.den * b.den : Nat) : Int) =
         (c.num * b.num) * ((c.den * a.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  have hl : (c.num * a.num) * ((c.den : Int) * (b.den : Int)) =
            (c.num * (c.den : Int)) * (a.num * (b.den : Int)) := by
    simp only [Int.mul_assoc]
    congr 1
    rw [Int.mul_left_comm]
  have hr : (c.num * b.num) * ((c.den : Int) * (a.den : Int)) =
            (c.num * (c.den : Int)) * (b.num * (a.den : Int)) := by
    simp only [Int.mul_assoc]
    congr 1
    rw [Int.mul_left_comm]
  rw [hl, hr, h]

theorem le_max_left (a b : Frac) : a ≤ max a b := by
  unfold max
  split
  · assumption
  · exact le_refl a

theorem le_max_right (a b : Frac) : b ≤ max a b := by
  unfold max
  split
  · exact le_refl b
  · next h =>
    cases le_total a b with
    | inl hab => exact False.elim (h hab)
    | inr hba => exact hba

theorem max_le {a b c : Frac} (hac : a ≤ c) (hbc : b ≤ c) : max a b ≤ c := by
  unfold max
  split
  · exact hbc
  · exact hac

theorem min_le_left (a b : Frac) : min a b ≤ a := by
  unfold min
  split
  · exact le_refl a
  · next h =>
    cases le_total a b with
    | inl hab => exact False.elim (h hab)
    | inr hba => exact hba

theorem min_le_right (a b : Frac) : min a b ≤ b := by
  unfold min
  split
  · assumption
  · exact le_refl b

theorem le_min {a b c : Frac} (hca : c ≤ a) (hcb : c ≤ b) : c ≤ min a b := by
  unfold min
  split
  · exact hca
  · exact hcb

theorem zero_le_iff (a : Frac) : zero ≤ a ↔ 0 ≤ a.num := by
  change (0 : Int) * (a.den : Int) ≤ a.num * (1 : Int) ↔ 0 ≤ a.num
  rw [Int.zero_mul, Int.mul_one]

theorem le_one_iff (a : Frac) : a ≤ one ↔ a.num ≤ (a.den : Int) := by
  change a.num * (1 : Int) ≤ (1 : Int) * (a.den : Int) ↔ a.num ≤ (a.den : Int)
  rw [Int.mul_one, Int.one_mul]

theorem add_le_add {a b c d : Frac} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at hab
  change c.num * (d.den : Int) ≤ d.num * (c.den : Int) at hcd
  change (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int)
      ≤ (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  have hha : (0 : Int) ≤ (a.den : Int) := den_int_nonneg a
  have hhb : (0 : Int) ≤ (b.den : Int) := den_int_nonneg b
  have hhc : (0 : Int) ≤ (c.den : Int) := den_int_nonneg c
  have hhd : (0 : Int) ≤ (d.den : Int) := den_int_nonneg d
  have hcd_nn : (0 : Int) ≤ (c.den : Int) * (d.den : Int) := Int.mul_nonneg hhc hhd
  have hab_nn : (0 : Int) ≤ (a.den : Int) * (b.den : Int) := Int.mul_nonneg hha hhb
  have h1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int))
          ≤ b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hab hcd_nn
  have h2 : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int))
          ≤ d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hcd hab_nn
  have hsum := Int.add_le_add h1 h2
  have hlhs :
      (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) =
      a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) +
      c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.natCast_mul, Int.add_mul]
    have t1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
              a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) := by
      simp only [Int.mul_assoc]
      congr 1
      rw [Int.mul_left_comm]
    have t2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
              c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
      ac_rfl
    rw [t1, t2]
  have hrhs :
      (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int) =
      b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) +
      d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.natCast_mul, Int.add_mul]
    have t1 : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) =
              b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) := by
      simp only [Int.mul_assoc]
      congr 1
      rw [Int.mul_left_comm, Int.mul_comm (d.den : Int) (c.den : Int)]
    have t2 : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
              d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
      simp only [Int.mul_assoc]
      congr 1
      rw [Int.mul_comm (a.den : Int) (c.den : Int), Int.mul_left_comm, Int.mul_comm (b.den : Int) (a.den : Int)]
    rw [t1, t2]
  rw [hlhs, hrhs]
  exact hsum

theorem sub_le_sub {a b c d : Frac} (hab : a ≤ b) (hdc : d ≤ c) : a - c ≤ b - d := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at hab
  change d.num * (c.den : Int) ≤ c.num * (d.den : Int) at hdc
  change (a.num * (c.den : Int) - c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int)
      ≤ (b.num * (d.den : Int) - d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  have hha : (0 : Int) ≤ (a.den : Int) := den_int_nonneg a
  have hhb : (0 : Int) ≤ (b.den : Int) := den_int_nonneg b
  have hhc : (0 : Int) ≤ (c.den : Int) := den_int_nonneg c
  have hhd : (0 : Int) ≤ (d.den : Int) := den_int_nonneg d
  have hcd_nn : (0 : Int) ≤ (c.den : Int) * (d.den : Int) := Int.mul_nonneg hhc hhd
  have hab_nn : (0 : Int) ≤ (a.den : Int) * (b.den : Int) := Int.mul_nonneg hha hhb
  have h1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int))
          ≤ b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hab hcd_nn
  have h2 : d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int))
          ≤ c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hdc hab_nn
  have hdiff :
      a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) -
      c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int))
      ≤
      b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) -
      d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    exact Int.sub_le_sub h1 h2
  have hlhs :
      (a.num * (c.den : Int) - c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) =
      a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) -
      c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.natCast_mul, Int.sub_mul]
    have t1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
              a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) := by
      simp only [Int.mul_assoc]
      congr 1
      rw [Int.mul_left_comm]
    have t2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
              c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
      simp only [Int.mul_assoc]
      congr 1
      rw [Int.mul_comm (b.den : Int) (d.den : Int), Int.mul_left_comm]
    rw [t1, t2]
  have hrhs :
      (b.num * (d.den : Int) - d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int) =
      b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) -
      d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.natCast_mul, Int.sub_mul]
    have t1 : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) =
              b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) := by
      simp only [Int.mul_assoc]
      congr 1
      rw [Int.mul_left_comm, Int.mul_comm (d.den : Int) (c.den : Int)]
    have t2 : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
              d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
      simp only [Int.mul_assoc]
      congr 1
      rw [Int.mul_comm (a.den : Int) (c.den : Int), Int.mul_left_comm, Int.mul_comm (b.den : Int) (a.den : Int)]
    rw [t1, t2]
  rw [hlhs, hrhs]
  exact hdiff

theorem mul_le_mul_of_nonneg_left {a b c : Frac} (hc : zero ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  rw [zero_le_iff] at hc
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at hab
  change (c.num * a.num) * ((c.den * b.den : Nat) : Int)
      ≤ (c.num * b.num) * ((c.den * a.den : Nat) : Int)
  have hcd : (0 : Int) ≤ (c.den : Int) := den_int_nonneg c
  have hmul : (0 : Int) ≤ c.num * (c.den : Int) := Int.mul_nonneg hc hcd
  have h := Int.mul_le_mul_of_nonneg_left hab hmul
  have hl : (c.num * a.num) * ((c.den * b.den : Nat) : Int) =
            (c.num * (c.den : Int)) * (a.num * (b.den : Int)) := by
    rw [Int.natCast_mul]
    simp only [Int.mul_assoc]
    congr 1
    rw [Int.mul_left_comm]
  have hr : (c.num * b.num) * ((c.den * a.den : Nat) : Int) =
            (c.num * (c.den : Int)) * (b.num * (a.den : Int)) := by
    rw [Int.natCast_mul]
    simp only [Int.mul_assoc]
    congr 1
    rw [Int.mul_left_comm]
  rw [hl, hr]
  exact h

theorem mul_le_mul_of_nonneg_right {a b c : Frac} (hc : zero ≤ c) (hab : a ≤ b) :
    a * c ≤ b * c := by
  rw [zero_le_iff] at hc
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at hab
  change (a.num * c.num) * ((b.den * c.den : Nat) : Int)
      ≤ (b.num * c.num) * ((a.den * c.den : Nat) : Int)
  have hcd : (0 : Int) ≤ (c.den : Int) := den_int_nonneg c
  have hmul : (0 : Int) ≤ c.num * (c.den : Int) := Int.mul_nonneg hc hcd
  have h := Int.mul_le_mul_of_nonneg_right hab hmul
  have hl : (a.num * c.num) * ((b.den * c.den : Nat) : Int) =
            (a.num * (b.den : Int)) * (c.num * (c.den : Int)) := by
    rw [Int.natCast_mul]
    simp only [Int.mul_assoc]
    congr 1
    rw [Int.mul_left_comm]
  have hr : (b.num * c.num) * ((a.den * c.den : Nat) : Int) =
            (b.num * (a.den : Int)) * (c.num * (c.den : Int)) := by
    rw [Int.natCast_mul]
    simp only [Int.mul_assoc]
    congr 1
    rw [Int.mul_left_comm]
  rw [hl, hr]
  exact h

theorem mul_le_mul_nonneg {a b c d : Frac}
    (ha : zero ≤ a) (hd : zero ≤ d) (hab : a ≤ b) (hcd : c ≤ d) :
    a * c ≤ b * d := by
  have hb : zero ≤ b := le_trans ha hab
  have hc_to_d := mul_le_mul_of_nonneg_left ha hcd
  have ha_to_b := mul_le_mul_of_nonneg_right hd hab
  exact le_trans hc_to_d ha_to_b

private theorem int_cancel5 (A B C D E : Int) :
    (A + B - C) - (D + B - E) = (A - C) - (D - E) := by
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  calc A + B + -C + (-D + -B + E)
      = (A + -C) + (-D + E) + (B + -B) := by ac_rfl
    _ = (A + -C) + (-D + E) + 0 := by rw [Int.add_right_neg]
    _ = (A + -C) + (-D + E) := by rw [Int.add_zero]

/-- Constructive algebraic identity factoring the difference of two affine
    rational combinations `(c1 * x + c0 * (1 - x)) - (c1 * p + c0 * (1 - p))`. -/
private theorem affine_cross_diff_id (c1n c1d c0n c0d xn xd pn pd : Int) :
    (c1n * xn * (c0d * xd) + c0n * (xd - xn) * (c1d * xd)) * (c1d * pd * (c0d * pd)) -
    (c1n * pn * (c0d * pd) + c0n * (pd - pn) * (c1d * pd)) * (c1d * xd * (c0d * xd)) =
    ((c1n * c0d - c0n * c1d) * (xn * pd - pn * xd)) * (c1d * c0d * (xd * pd)) := by
  have step1 :
      (c1n * xn * (c0d * xd) + c0n * (xd - xn) * (c1d * xd)) * (c1d * pd * (c0d * pd)) =
      (c1n * c0d * xn * pd + c0n * c1d * (xd * pd) - c0n * c1d * xn * pd) *
      (c1d * c0d * (xd * pd)) := by
    rw [Int.add_mul, Int.sub_mul, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.sub_mul]
    have a1 : c1n * xn * (c0d * xd) * (c1d * pd * (c0d * pd)) =
              c1n * c0d * xn * pd * (c1d * c0d * (xd * pd)) := by ac_rfl
    have a2 : c0n * xd * (c1d * xd) * (c1d * pd * (c0d * pd)) =
              c0n * c1d * (xd * pd) * (c1d * c0d * (xd * pd)) := by ac_rfl
    have a3 : c0n * xn * (c1d * xd) * (c1d * pd * (c0d * pd)) =
              c0n * c1d * xn * pd * (c1d * c0d * (xd * pd)) := by ac_rfl
    rw [a1, a2, a3, Int.add_sub_assoc]
  have step2 :
      (c1n * pn * (c0d * pd) + c0n * (pd - pn) * (c1d * pd)) * (c1d * xd * (c0d * xd)) =
      (c1n * c0d * pn * xd + c0n * c1d * (xd * pd) - c0n * c1d * pn * xd) *
      (c1d * c0d * (xd * pd)) := by
    rw [Int.add_mul, Int.sub_mul, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.sub_mul]
    have a1 : c1n * pn * (c0d * pd) * (c1d * xd * (c0d * xd)) =
              c1n * c0d * pn * xd * (c1d * c0d * (xd * pd)) := by ac_rfl
    have a2 : c0n * pd * (c1d * pd) * (c1d * xd * (c0d * xd)) =
              c0n * c1d * (xd * pd) * (c1d * c0d * (xd * pd)) := by ac_rfl
    have a3 : c0n * pn * (c1d * pd) * (c1d * xd * (c0d * xd)) =
              c0n * c1d * pn * xd * (c1d * c0d * (xd * pd)) := by ac_rfl
    rw [a1, a2, a3, Int.add_sub_assoc]
  rw [step1, step2, ← Int.sub_mul]
  congr 1
  rw [Int.mul_sub, Int.sub_mul, Int.sub_mul]
  have e1 : c1n * c0d * (xn * pd) = c1n * c0d * xn * pd := by ac_rfl
  have e2 : c0n * c1d * (xn * pd) = c0n * c1d * xn * pd := by ac_rfl
  have e3 : c1n * c0d * (pn * xd) = c1n * c0d * pn * xd := by ac_rfl
  have e4 : c0n * c1d * (pn * xd) = c0n * c1d * pn * xd := by ac_rfl
  rw [e1, e2, e3, e4]
  exact int_cancel5 _ _ _ _ _

private theorem int_sub_le_zero_iff (a b : Int) : a - b ≤ 0 ↔ a ≤ b := by
  constructor
  · intro h
    have h2 := Int.add_le_add_right h b
    rw [Int.sub_add_cancel, Int.zero_add] at h2
    exact h2
  · intro h
    have h2 := Int.sub_le_sub_right h b
    rw [Int.sub_self] at h2
    exact h2

private theorem int_zero_le_sub_iff (a b : Int) : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h2 := Int.add_le_add_right h b
    rw [Int.zero_add, Int.sub_add_cancel] at h2
    exact h2
  · intro h
    have h2 := Int.sub_le_sub_right h b
    rw [Int.sub_self] at h2
    exact h2

/-- Affine combination `c1 * p + c0 * (1 - p)` is bounded below by the minimum of its
    endpoints when `p ∈ [lo, hi]`. This eliminates interval dependency bloat. -/
theorem affine_convex_lower {c1 c0 lo p hi : Frac} (hlo : lo ≤ p) (hhi : p ≤ hi) :
    min (c1 * lo + c0 * (one - lo)) (c1 * hi + c0 * (one - hi)) ≤
    c1 * p + c0 * (one - p) := by
  have key : ∀ x : Frac,
      (c1 * x + c0 * (one - x)) ≤ (c1 * p + c0 * (one - p)) ↔
      (c1.num * (c0.den : Int) - c0.num * (c1.den : Int)) *
      (x.num * (p.den : Int) - p.num * (x.den : Int)) ≤ 0 := by
    intro x
    change
      ((c1.num * x.num) * ((c0.den * (1 * x.den) : Nat) : Int) +
       (c0.num * ((1 : Int) * (x.den : Int) - x.num * (1 : Int))) * ((c1.den * x.den : Nat) : Int)) *
      (((c1.den * p.den) * (c0.den * (1 * p.den)) : Nat) : Int)
      ≤
      ((c1.num * p.num) * ((c0.den * (1 * p.den) : Nat) : Int) +
       (c0.num * ((1 : Int) * (p.den : Int) - p.num * (1 : Int))) * ((c1.den * p.den : Nat) : Int)) *
      (((c1.den * x.den) * (c0.den * (1 * x.den)) : Nat) : Int)
      ↔
      (c1.num * (c0.den : Int) - c0.num * (c1.den : Int)) *
      (x.num * (p.den : Int) - p.num * (x.den : Int)) ≤ 0
    have hscale_pos :
        (0 : Int) < ((c1.den : Int) * (c0.den : Int)) * ((x.den : Int) * (p.den : Int)) := by
      have h1 := den_int_pos c1
      have h2 := den_int_pos c0
      have h3 := den_int_pos x
      have h4 := den_int_pos p
      exact Int.mul_pos (Int.mul_pos h1 h2) (Int.mul_pos h3 h4)
    have hdiff_id :
        ((c1.num * x.num) * ((c0.den * (1 * x.den) : Nat) : Int) +
         (c0.num * ((1 : Int) * (x.den : Int) - x.num * (1 : Int))) * ((c1.den * x.den : Nat) : Int)) *
        (((c1.den * p.den) * (c0.den * (1 * p.den)) : Nat) : Int)
        -
        ((c1.num * p.num) * ((c0.den * (1 * p.den) : Nat) : Int) +
         (c0.num * ((1 : Int) * (p.den : Int) - p.num * (1 : Int))) * ((c1.den * p.den : Nat) : Int)) *
        (((c1.den * x.den) * (c0.den * (1 * x.den)) : Nat) : Int)
        =
        ((c1.num * (c0.den : Int) - c0.num * (c1.den : Int)) *
         (x.num * (p.den : Int) - p.num * (x.den : Int))) *
        (((c1.den : Int) * (c0.den : Int)) * ((x.den : Int) * (p.den : Int))) := by
      simp only [Nat.one_mul, Int.natCast_mul, Int.one_mul, Int.mul_one]
      exact affine_cross_diff_id c1.num c1.den c0.num c0.den x.num x.den p.num p.den
    constructor
    · intro hle
      have hsub : ((c1.num * (c0.den : Int) - c0.num * (c1.den : Int)) *
                   (x.num * (p.den : Int) - p.num * (x.den : Int))) *
                  (((c1.den : Int) * (c0.den : Int)) * ((x.den : Int) * (p.den : Int))) ≤ 0 *
                  (((c1.den : Int) * (c0.den : Int)) * ((x.den : Int) * (p.den : Int))) := by
        rw [Int.zero_mul, ← hdiff_id]
        exact (int_sub_le_zero_iff _ _).mpr hle
      exact Int.le_of_mul_le_mul_right hsub hscale_pos
    · intro hneg
      have hmul : ((c1.num * (c0.den : Int) - c0.num * (c1.den : Int)) *
                   (x.num * (p.den : Int) - p.num * (x.den : Int))) *
                  (((c1.den : Int) * (c0.den : Int)) * ((x.den : Int) * (p.den : Int))) ≤ 0 := by
        have h := Int.mul_le_mul_of_nonneg_right hneg (Int.le_of_lt hscale_pos)
        simpa using h
      rw [← hdiff_id] at hmul
      exact (int_sub_le_zero_iff _ _).mp hmul
  cases le_total c0 c1 with
  | inl hc01 =>
    have h1 : c1 * lo + c0 * (one - lo) ≤ c1 * p + c0 * (one - p) := by
      rw [key lo]
      change c0.num * (c1.den : Int) ≤ c1.num * (c0.den : Int) at hc01
      change lo.num * (p.den : Int) ≤ p.num * (lo.den : Int) at hlo
      have ha : 0 ≤ c1.num * (c0.den : Int) - c0.num * (c1.den : Int) :=
        (int_zero_le_sub_iff _ _).mpr hc01
      have hb : lo.num * (p.den : Int) - p.num * (lo.den : Int) ≤ 0 :=
        (int_sub_le_zero_iff _ _).mpr hlo
      have h := Int.mul_le_mul_of_nonneg_left hb ha
      simpa using h
    exact le_trans (min_le_left _ _) h1
  | inr hc10 =>
    have h2 : c1 * hi + c0 * (one - hi) ≤ c1 * p + c0 * (one - p) := by
      rw [key hi]
      change c1.num * (c0.den : Int) ≤ c0.num * (c1.den : Int) at hc10
      change p.num * (hi.den : Int) ≤ hi.num * (p.den : Int) at hhi
      have ha : c1.num * (c0.den : Int) - c0.num * (c1.den : Int) ≤ 0 :=
        (int_sub_le_zero_iff _ _).mpr hc10
      have hb : 0 ≤ hi.num * (p.den : Int) - p.num * (hi.den : Int) :=
        (int_zero_le_sub_iff _ _).mpr hhi
      have h := Int.mul_le_mul_of_nonneg_right ha hb
      simpa using h
    exact le_trans (min_le_right _ _) h2

/-- Affine combination `c1 * p + c0 * (1 - p)` is bounded above by the maximum of its
    endpoints when `p ∈ [lo, hi]`. -/
theorem affine_convex_upper {c1 c0 lo p hi : Frac} (hlo : lo ≤ p) (hhi : p ≤ hi) :
    c1 * p + c0 * (one - p) ≤
    max (c1 * lo + c0 * (one - lo)) (c1 * hi + c0 * (one - hi)) := by
  have key : ∀ x : Frac,
      (c1 * p + c0 * (one - p)) ≤ (c1 * x + c0 * (one - x)) ↔
      0 ≤ (c1.num * (c0.den : Int) - c0.num * (c1.den : Int)) *
          (x.num * (p.den : Int) - p.num * (x.den : Int)) := by
    intro x
    change
      ((c1.num * p.num) * ((c0.den * (1 * p.den) : Nat) : Int) +
       (c0.num * ((1 : Int) * (p.den : Int) - p.num * (1 : Int))) * ((c1.den * p.den : Nat) : Int)) *
      (((c1.den * x.den) * (c0.den * (1 * x.den)) : Nat) : Int)
      ≤
      ((c1.num * x.num) * ((c0.den * (1 * x.den) : Nat) : Int) +
       (c0.num * ((1 : Int) * (x.den : Int) - x.num * (1 : Int))) * ((c1.den * x.den : Nat) : Int)) *
      (((c1.den * p.den) * (c0.den * (1 * p.den)) : Nat) : Int)
      ↔
      0 ≤ (c1.num * (c0.den : Int) - c0.num * (c1.den : Int)) *
          (x.num * (p.den : Int) - p.num * (x.den : Int))
    have hscale_pos :
        (0 : Int) < ((c1.den : Int) * (c0.den : Int)) * ((x.den : Int) * (p.den : Int)) := by
      have h1 := den_int_pos c1
      have h2 := den_int_pos c0
      have h3 := den_int_pos x
      have h4 := den_int_pos p
      exact Int.mul_pos (Int.mul_pos h1 h2) (Int.mul_pos h3 h4)
    have hdiff_id :
        ((c1.num * x.num) * ((c0.den * (1 * x.den) : Nat) : Int) +
         (c0.num * ((1 : Int) * (x.den : Int) - x.num * (1 : Int))) * ((c1.den * x.den : Nat) : Int)) *
        (((c1.den * p.den) * (c0.den * (1 * p.den)) : Nat) : Int)
        -
        ((c1.num * p.num) * ((c0.den * (1 * p.den) : Nat) : Int) +
         (c0.num * ((1 : Int) * (p.den : Int) - p.num * (1 : Int))) * ((c1.den * p.den : Nat) : Int)) *
        (((c1.den * x.den) * (c0.den * (1 * x.den)) : Nat) : Int)
        =
        ((c1.num * (c0.den : Int) - c0.num * (c1.den : Int)) *
         (x.num * (p.den : Int) - p.num * (x.den : Int))) *
        (((c1.den : Int) * (c0.den : Int)) * ((x.den : Int) * (p.den : Int))) := by
      simp only [Nat.one_mul, Int.natCast_mul, Int.one_mul, Int.mul_one]
      exact affine_cross_diff_id c1.num c1.den c0.num c0.den x.num x.den p.num p.den
    constructor
    · intro hle
      have hsub : 0 * (((c1.den : Int) * (c0.den : Int)) * ((x.den : Int) * (p.den : Int))) ≤
                  ((c1.num * (c0.den : Int) - c0.num * (c1.den : Int)) *
                   (x.num * (p.den : Int) - p.num * (x.den : Int))) *
                  (((c1.den : Int) * (c0.den : Int)) * ((x.den : Int) * (p.den : Int))) := by
        rw [Int.zero_mul, ← hdiff_id]
        exact (int_zero_le_sub_iff _ _).mpr hle
      exact Int.le_of_mul_le_mul_right hsub hscale_pos
    · intro hpos
      have hmul : 0 ≤ ((c1.num * (c0.den : Int) - c0.num * (c1.den : Int)) *
                       (x.num * (p.den : Int) - p.num * (x.den : Int))) *
                      (((c1.den : Int) * (c0.den : Int)) * ((x.den : Int) * (p.den : Int))) :=
        Int.mul_nonneg hpos (Int.le_of_lt hscale_pos)
      rw [← hdiff_id] at hmul
      exact (int_zero_le_sub_iff _ _).mp hmul
  cases le_total c0 c1 with
  | inl hc01 =>
    have h1 : c1 * p + c0 * (one - p) ≤ c1 * hi + c0 * (one - hi) := by
      rw [key hi]
      change c0.num * (c1.den : Int) ≤ c1.num * (c0.den : Int) at hc01
      change p.num * (hi.den : Int) ≤ hi.num * (p.den : Int) at hhi
      exact Int.mul_nonneg ((int_zero_le_sub_iff _ _).mpr hc01) ((int_zero_le_sub_iff _ _).mpr hhi)
    exact le_trans h1 (le_max_right _ _)
  | inr hc10 =>
    have h2 : c1 * p + c0 * (one - p) ≤ c1 * lo + c0 * (one - lo) := by
      rw [key lo]
      change c1.num * (c0.den : Int) ≤ c0.num * (c1.den : Int) at hc10
      change lo.num * (p.den : Int) ≤ p.num * (lo.den : Int) at hlo
      have ha : 0 ≤ -(c1.num * (c0.den : Int) - c0.num * (c1.den : Int)) := by
        rw [Int.neg_sub]
        exact (int_zero_le_sub_iff _ _).mpr hc10
      have hb : 0 ≤ -(lo.num * (p.den : Int) - p.num * (lo.den : Int)) := by
        rw [Int.neg_sub]
        exact (int_zero_le_sub_iff _ _).mpr hlo
      have hprod := Int.mul_nonneg ha hb
      rw [Int.neg_mul_neg] at hprod
      exact hprod
    exact le_trans h2 (le_max_left _ _)

end Frac

/-- Closed rational probability interval `[lo, hi]`. -/
structure Interval where
  lo : Frac
  hi : Frac
  deriving DecidableEq

namespace Interval

/-- The unit probability interval `[0, 1]`. -/
def unit : Interval := ⟨Frac.zero, Frac.one⟩

/-- Exact point interval `[q, q]`. -/
def point (q : Frac) : Interval := ⟨q, q⟩

/-- Membership predicate `lo ≤ q ≤ hi`. -/
def Contains (I : Interval) (q : Frac) : Prop :=
  I.lo ≤ q ∧ q ≤ I.hi

/-- Non-empty interval invariant `lo ≤ hi`. -/
def Valid (I : Interval) : Prop :=
  I.lo ≤ I.hi

/-- Valid probability interval invariant `0 ≤ lo ≤ hi ≤ 1`. -/
def ValidProb (I : Interval) : Prop :=
  Frac.zero ≤ I.lo ∧ I.lo ≤ I.hi ∧ I.hi ≤ Frac.one

/-- Empty interval refutation predicate `hi < lo`. -/
def Empty (I : Interval) : Prop :=
  I.hi < I.lo

instance (I : Interval) : Decidable I.Valid :=
  inferInstanceAs (Decidable (I.lo ≤ I.hi))

instance (I : Interval) : Decidable I.Empty :=
  inferInstanceAs (Decidable (I.hi < I.lo))

/-- Interval intersection `[max(I.lo, J.lo), min(I.hi, J.hi)]`. -/
def inter (I J : Interval) : Interval :=
  ⟨Frac.max I.lo J.lo, Frac.min I.hi J.hi⟩

/-- Clamp an interval into `[0, 1]`. -/
def clampUnit (I : Interval) : Interval :=
  I.inter unit

/-- Theorem 4: An interval is valid if and only if it admits a rational witness. -/
theorem valid_iff_nonempty (I : Interval) : I.Valid ↔ ∃ q : Frac, I.Contains q := by
  constructor
  · intro h
    exact ⟨I.lo, Frac.le_refl I.lo, h⟩
  · rintro ⟨q, hlo, hhi⟩
    exact Frac.le_trans hlo hhi

/-- Theorem 5: An empty interval admits no rational witness. -/
theorem empty_no_witness {I : Interval} (he : I.Empty) : ¬ ∃ q : Frac, I.Contains q := by
  rintro ⟨q, hlo, hhi⟩
  have hle : I.lo ≤ I.hi := Frac.le_trans hlo hhi
  exact (Frac.lt_iff_not_le I.hi I.lo).mp he hle

/-- Theorem 6: Interval intersection preserves every shared witness. -/
theorem inter_contains {I J : Interval} {q : Frac}
    (hI : I.Contains q) (hJ : J.Contains q) : (I.inter J).Contains q := by
  exact ⟨Frac.max_le hI.1 hJ.1, Frac.le_min hI.2 hJ.2⟩

/-- Theorem 7: Interval intersection monotonically tightens lower and upper bounds. -/
theorem inter_tightens (I J : Interval) :
    I.lo ≤ (I.inter J).lo ∧ (I.inter J).hi ≤ I.hi := by
  exact ⟨Frac.le_max_left I.lo J.lo, Frac.min_le_left I.hi J.hi⟩

/-- Theorem 8: Clamping into `[0, 1]` preserves any probability witness in `[0, 1]`. -/
theorem clampUnit_contains {I : Interval} {q : Frac}
    (hI : I.Contains q) (h0 : Frac.zero ≤ q) (h1 : q ≤ Frac.one) :
    I.clampUnit.Contains q := by
  exact inter_contains hI ⟨h0, h1⟩

end Interval
end ProbConsistencyGuard
