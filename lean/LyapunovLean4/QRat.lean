-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

/-!
# Constructive Exact Rational Arithmetic (`QRat`)

Zero-dependency constructive rational arithmetic for Sum-of-Squares (SOS)
Lyapunov certificate verification in Lean 4.36.0. Every definition and proof
avoids `Classical.choice` and `sorryAx`.
-/

namespace LyapunovLean4

/-- Exact rational number `num / den` with strictly positive natural denominator. -/
structure QRat where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving DecidableEq, Repr

/-- Construct an exact rational `n / d` from a decidable positive denominator. -/
def qmk (n : Int) (d : Nat) (hd : 0 < d := by decide) : QRat :=
  ⟨n, d, hd⟩

namespace QRat

theorem den_int_pos (q : QRat) : (0 : Int) < (q.den : Int) :=
  Int.ofNat_lt.mpr q.den_pos

theorem den_int_nonneg (q : QRat) : (0 : Int) ≤ (q.den : Int) :=
  Int.le_of_lt (den_int_pos q)

theorem den_int_ne_zero (q : QRat) : (q.den : Int) ≠ 0 := by
  have h := den_int_pos q
  omega

def zero : QRat := ⟨0, 1, Nat.zero_lt_one⟩

def one : QRat := ⟨1, 1, Nat.zero_lt_one⟩

def ofInt (n : Int) : QRat := ⟨n, 1, Nat.zero_lt_one⟩

instance : Inhabited QRat := ⟨zero⟩

/-- Rational equivalence via cross-multiplication. -/
def Eqv (a b : QRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

/-- Rational ordering `a <= b` via cross-multiplication. -/
def le (a b : QRat) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

/-- Strict rational ordering `a < b` via cross-multiplication. -/
def lt (a b : QRat) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

instance : LE QRat := ⟨le⟩
instance : LT QRat := ⟨lt⟩

instance (a b : QRat) : Decidable (Eqv a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

instance (a b : QRat) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

instance (a b : QRat) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

def add (a b : QRat) : QRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : QRat) : QRat :=
  ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : QRat) : QRat :=
  add a (neg b)

def mul (a b : QRat) : QRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def abs (a : QRat) : QRat :=
  ⟨Int.natAbs a.num, a.den, a.den_pos⟩

instance : Add QRat := ⟨add⟩
instance : Neg QRat := ⟨neg⟩
instance : Sub QRat := ⟨sub⟩
instance : Mul QRat := ⟨mul⟩

def pow (a : QRat) : Nat → QRat
  | 0 => one
  | k + 1 => mul a (pow a k)

/--
Self-certifying GCD fraction reduction. Checks the division identity decidably
so equivalence `Eqv (reduce q) q` holds constructively without classical GCD lemmas.
-/
def reduce (q : QRat) : QRat :=
  if q.den ≤ 65536 then
    q
  else
    let g := Nat.gcd q.num.natAbs q.den
    if h : 0 < g ∧ (q.num / (g : Int)) * (g : Int) = q.num ∧ (q.den / g) * g = q.den ∧ 0 < q.den / g then
      ⟨q.num / (g : Int), q.den / g, h.2.2.2⟩
    else
      q

theorem eqv_refl (a : QRat) : Eqv a a := rfl

theorem eqv_symm {a b : QRat} (h : Eqv a b) : Eqv b a := h.symm

private theorem cancel_pos_right {x y c : Int} (hc : 0 < c) (h : x * c = y * c) : x = y := by
  cases Int.lt_trichotomy x y with
  | inl hlt =>
    have hm : x * c < y * c := Int.mul_lt_mul_of_pos_right hlt hc
    omega
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      have hm : y * c < x * c := Int.mul_lt_mul_of_pos_right hgt hc
      omega

theorem eqv_trans {a b c : QRat} (hab : Eqv a b) (hbc : Eqv b c) : Eqv a c := by
  unfold Eqv at *
  have hb : (0 : Int) < (b.den : Int) := den_int_pos b
  apply cancel_pos_right hb
  have h1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
    ac_rfl
  have h2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    ac_rfl
  have h3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    ac_rfl
  rw [h1, hab, h2, hbc, h3]

theorem reduce_eqv (q : QRat) : Eqv (reduce q) q := by
  unfold reduce
  split
  · exact eqv_refl q
  · dsimp only []
    split
    · next h =>
      unfold Eqv
      dsimp only []
      have hnum : (q.num / (Nat.gcd q.num.natAbs q.den : Int)) * (Nat.gcd q.num.natAbs q.den : Int) = q.num := h.2.1
      have hden_nat : (q.den / Nat.gcd q.num.natAbs q.den) * Nat.gcd q.num.natAbs q.den = q.den := h.2.2.1
      have hden : ((q.den / Nat.gcd q.num.natAbs q.den : Nat) : Int) * (Nat.gcd q.num.natAbs q.den : Int) = (q.den : Int) := by
        exact_mod_cast hden_nat
      calc
        (q.num / (Nat.gcd q.num.natAbs q.den : Int)) * (q.den : Int)
            = (q.num / (Nat.gcd q.num.natAbs q.den : Int)) *
                (((q.den / Nat.gcd q.num.natAbs q.den : Nat) : Int) * (Nat.gcd q.num.natAbs q.den : Int)) := by
              rw [hden]
        _ = ((q.num / (Nat.gcd q.num.natAbs q.den : Int)) * (Nat.gcd q.num.natAbs q.den : Int)) *
              ((q.den / Nat.gcd q.num.natAbs q.den : Nat) : Int) := by
              ac_rfl
        _ = q.num * ((q.den / Nat.gcd q.num.natAbs q.den : Nat) : Int) := by
              rw [hnum]
    · exact eqv_refl q

theorem eqv_zero_iff (a : QRat) : Eqv a zero ↔ a.num = 0 := by
  change a.num * (1 : Int) = (0 : Int) * (a.den : Int) ↔ a.num = 0
  simp only [Int.mul_one, Int.zero_mul]

theorem zero_le_iff (a : QRat) : zero ≤ a ↔ 0 ≤ a.num := by
  change (0 : Int) * (a.den : Int) ≤ a.num * (1 : Int) ↔ 0 ≤ a.num
  simp only [Int.zero_mul, Int.mul_one]

theorem zero_lt_iff (a : QRat) : zero < a ↔ 0 < a.num := by
  change (0 : Int) * (a.den : Int) < a.num * (1 : Int) ↔ 0 < a.num
  simp only [Int.zero_mul, Int.mul_one]

theorem lt_zero_iff (a : QRat) : a < zero ↔ a.num < 0 := by
  change a.num * (1 : Int) < (0 : Int) * (a.den : Int) ↔ a.num < 0
  simp only [Int.mul_one, Int.zero_mul]

theorem add_congr {a₁ a₂ b₁ b₂ : QRat} (ha : Eqv a₁ a₂) (hb : Eqv b₁ b₂) :
    Eqv (a₁ + b₁) (a₂ + b₂) := by
  change (a₁.num * (b₁.den : Int) + b₁.num * (a₁.den : Int)) * ((a₂.den * b₂.den : Nat) : Int) =
    (a₂.num * (b₂.den : Int) + b₂.num * (a₂.den : Int)) * ((a₁.den * b₁.den : Nat) : Int)
  unfold Eqv at ha hb
  simp only [Int.natCast_mul, Int.add_mul]
  have hL1 : a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
      (a₁.num * (a₂.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by ac_rfl
  have hR1 : a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) =
      (a₂.num * (a₁.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by ac_rfl
  have hL2 : b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
      (b₁.num * (b₂.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by ac_rfl
  have hR2 : b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) =
      (b₂.num * (b₁.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by ac_rfl
  rw [hL1, hR1, ha, hL2, hR2, hb]

theorem neg_congr {a₁ a₂ : QRat} (ha : Eqv a₁ a₂) : Eqv (-a₁) (-a₂) := by
  change (-a₁.num) * (a₂.den : Int) = (-a₂.num) * (a₁.den : Int)
  unfold Eqv at ha
  simp only [Int.neg_mul, ha]

theorem sub_congr {a₁ a₂ b₁ b₂ : QRat} (ha : Eqv a₁ a₂) (hb : Eqv b₁ b₂) :
    Eqv (a₁ - b₁) (a₂ - b₂) :=
  add_congr ha (neg_congr hb)

theorem mul_congr {a₁ a₂ b₁ b₂ : QRat} (ha : Eqv a₁ a₂) (hb : Eqv b₁ b₂) :
    Eqv (a₁ * b₁) (a₂ * b₂) := by
  change (a₁.num * b₁.num) * ((a₂.den * b₂.den : Nat) : Int) =
    (a₂.num * b₂.num) * ((a₁.den * b₁.den : Nat) : Int)
  unfold Eqv at ha hb
  simp only [Int.natCast_mul]
  have hL : (a₁.num * b₁.num) * ((a₂.den : Int) * (b₂.den : Int)) =
      (a₁.num * (a₂.den : Int)) * (b₁.num * (b₂.den : Int)) := by ac_rfl
  have hR : (a₂.num * b₂.num) * ((a₁.den : Int) * (b₁.den : Int)) =
      (a₂.num * (a₁.den : Int)) * (b₂.num * (b₁.den : Int)) := by ac_rfl
  rw [hL, hR, ha, hb]

theorem pow_congr {a₁ a₂ : QRat} (ha : Eqv a₁ a₂) : ∀ k : Nat, Eqv (pow a₁ k) (pow a₂ k)
  | 0 => eqv_refl one
  | k + 1 => mul_congr ha (pow_congr ha k)

theorem add_comm_eqv (a b : QRat) : Eqv (a + b) (b + a) := by
  change (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((b.den * a.den : Nat) : Int) =
    (b.num * (a.den : Int) + a.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.add_mul]
  ac_rfl

theorem add_assoc_eqv (a b c : QRat) : Eqv ((a + b) + c) (a + (b + c)) := by
  change ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
      c.num * ((a.den * b.den : Nat) : Int)) * ((a.den * (b.den * c.den) : Nat) : Int) =
    (a.num * ((b.den * c.den : Nat) : Int) +
      (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)) *
      (((a.den * b.den) * c.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.add_mul]
  ac_rfl

theorem zero_add_eqv (a : QRat) : Eqv (zero + a) a := by
  change ((0 : Int) * (a.den : Int) + a.num * (1 : Int)) * (a.den : Int) =
    a.num * ((1 * a.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.natCast_one, Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]

theorem add_zero_eqv (a : QRat) : Eqv (a + zero) a :=
  eqv_trans (add_comm_eqv a zero) (zero_add_eqv a)

theorem add_neg_eqv (a : QRat) : Eqv (a + (-a)) zero := by
  change (a.num * (a.den : Int) + (-a.num) * (a.den : Int)) * (1 : Int) =
    (0 : Int) * ((a.den * a.den : Nat) : Int)
  simp only [Int.neg_mul, Int.mul_one, Int.zero_mul]
  omega

theorem neg_zero_eqv : Eqv (-zero) zero := rfl

theorem neg_add_eqv (a b : QRat) : Eqv (-(a + b)) ((-a) + (-b)) := by
  change (-(a.num * (b.den : Int) + b.num * (a.den : Int))) * ((a.den * b.den : Nat) : Int) =
    ((-a.num) * (b.den : Int) + (-b.num) * (a.den : Int)) * ((a.den * b.den : Nat) : Int)
  simp only [Int.neg_add, Int.neg_mul]

theorem sub_eq_add_neg_eqv (a b : QRat) : Eqv (a - b) (a + (-b)) :=
  eqv_refl (a - b)

theorem mul_comm_eqv (a b : QRat) : Eqv (a * b) (b * a) := by
  change (a.num * b.num) * ((b.den * a.den : Nat) : Int) =
    (b.num * a.num) * ((a.den * b.den : Nat) : Int)
  simp only [Int.natCast_mul]
  ac_rfl

theorem mul_assoc_eqv (a b c : QRat) : Eqv ((a * b) * c) (a * (b * c)) := by
  change ((a.num * b.num) * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
    (a.num * (b.num * c.num)) * (((a.den * b.den) * c.den : Nat) : Int)
  simp only [Int.natCast_mul]
  ac_rfl

theorem one_mul_eqv (a : QRat) : Eqv (one * a) a := by
  change ((1 : Int) * a.num) * (a.den : Int) = a.num * ((1 * a.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul]

theorem mul_one_eqv (a : QRat) : Eqv (a * one) a :=
  eqv_trans (mul_comm_eqv a one) (one_mul_eqv a)

theorem zero_mul_eqv (a : QRat) : Eqv (zero * a) zero := by
  change ((0 : Int) * a.num) * (1 : Int) = (0 : Int) * ((1 * a.den : Nat) : Int)
  simp only [Int.zero_mul]

theorem mul_zero_eqv (a : QRat) : Eqv (a * zero) zero :=
  eqv_trans (mul_comm_eqv a zero) (zero_mul_eqv a)

theorem neg_mul_eqv (a b : QRat) : Eqv ((-a) * b) (-(a * b)) := by
  change ((-a.num) * b.num) * ((a.den * b.den : Nat) : Int) =
    (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
  simp only [Int.neg_mul]

theorem mul_neg_eqv (a b : QRat) : Eqv (a * (-b)) (-(a * b)) := by
  change (a.num * (-b.num)) * ((a.den * b.den : Nat) : Int) =
    (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
  simp only [Int.mul_neg]

theorem left_distrib_eqv (a b c : QRat) : Eqv (a * (b + c)) (a * b + a * c) := by
  change (a.num * (b.num * (c.den : Int) + c.num * (b.den : Int))) *
      (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
    ((a.num * b.num) * ((a.den * c.den : Nat) : Int) +
      (a.num * c.num) * ((a.den * b.den : Nat) : Int)) *
      ((a.den * (b.den * c.den) : Nat) : Int)
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  ac_rfl

theorem right_distrib_eqv (a b c : QRat) : Eqv ((a + b) * c) (a * c + b * c) := by
  have h1 : Eqv ((a + b) * c) (c * (a + b)) := mul_comm_eqv (a + b) c
  have h2 : Eqv (c * (a + b)) (c * a + c * b) := left_distrib_eqv c a b
  have h3 : Eqv (c * a + c * b) (a * c + b * c) :=
    add_congr (mul_comm_eqv c a) (mul_comm_eqv c b)
  exact eqv_trans h1 (eqv_trans h2 h3)

theorem le_refl (a : QRat) : a ≤ a := Int.le_refl _

theorem le_of_lt {a b : QRat} (h : a < b) : a ≤ b := Int.le_of_lt h

theorem le_of_eqv {a b : QRat} (h : Eqv a b) : a ≤ b := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  unfold Eqv at h
  omega

theorem le_trans {a b c : QRat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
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
    ac_rfl
  have hcomb : a.num * (b.den : Int) * (c.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.le_trans h1 (hmid ▸ h2)
  have hl : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
    ac_rfl
  have hr : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by
    ac_rfl
  have hrew : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    rw [hl, hr]
    exact hcomb
  exact Int.le_of_mul_le_mul_right hrew hb

theorem lt_of_lt_of_le {a b c : QRat} (hab : a < b) (hbc : b ≤ c) : a < c := by
  change a.num * (b.den : Int) < b.num * (a.den : Int) at hab
  change b.num * (c.den : Int) ≤ c.num * (b.den : Int) at hbc
  change a.num * (c.den : Int) < c.num * (a.den : Int)
  have hb : (0 : Int) < (b.den : Int) := den_int_pos b
  have ha : (0 : Int) ≤ (a.den : Int) := den_int_nonneg a
  have hc : (0 : Int) < (c.den : Int) := den_int_pos c
  have h1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right hab hc
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc ha
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    ac_rfl
  have hcomb : a.num * (b.den : Int) * (c.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.lt_of_lt_of_le h1 (hmid ▸ h2)
  have hl : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
    ac_rfl
  have hr : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by
    ac_rfl
  have hrew : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    rw [hl, hr]
    exact hcomb
  cases Int.lt_trichotomy (a.num * (c.den : Int)) (c.num * (a.den : Int)) with
  | inl hlt => exact hlt
  | inr hrest =>
    cases hrest with
    | inl heq =>
      rw [heq] at hrew
      omega
    | inr hgt =>
      have hbad : c.num * (a.den : Int) * (b.den : Int) < a.num * (c.den : Int) * (b.den : Int) :=
        Int.mul_lt_mul_of_pos_right hgt hb
      omega

theorem lt_of_le_of_lt {a b c : QRat} (hab : a ≤ b) (hbc : b < c) : a < c := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at hab
  change b.num * (c.den : Int) < c.num * (b.den : Int) at hbc
  change a.num * (c.den : Int) < c.num * (a.den : Int)
  have hb : (0 : Int) < (b.den : Int) := den_int_pos b
  have ha : (0 : Int) < (a.den : Int) := den_int_pos a
  have hc : (0 : Int) ≤ (c.den : Int) := den_int_nonneg c
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab hc
  have h2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right hbc ha
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    ac_rfl
  have hcomb : a.num * (b.den : Int) * (c.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.lt_of_le_of_lt h1 (hmid ▸ h2)
  have hl : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
    ac_rfl
  have hr : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by
    ac_rfl
  have hrew : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    rw [hl, hr]
    exact hcomb
  cases Int.lt_trichotomy (a.num * (c.den : Int)) (c.num * (a.den : Int)) with
  | inl hlt => exact hlt
  | inr hrest =>
    cases hrest with
    | inl heq =>
      rw [heq] at hrew
      omega
    | inr hgt =>
      have hbad : c.num * (a.den : Int) * (b.den : Int) < a.num * (c.den : Int) * (b.den : Int) :=
        Int.mul_lt_mul_of_pos_right hgt hb
      omega

theorem le_congr {a₁ a₂ b₁ b₂ : QRat} (ha : Eqv a₁ a₂) (hb : Eqv b₁ b₂) (h : a₁ ≤ b₁) :
    a₂ ≤ b₂ :=
  le_trans (le_of_eqv (eqv_symm ha)) (le_trans h (le_of_eqv hb))

theorem lt_congr {a₁ a₂ b₁ b₂ : QRat} (ha : Eqv a₁ a₂) (hb : Eqv b₁ b₂) (h : a₁ < b₁) :
    a₂ < b₂ :=
  lt_of_le_of_lt (le_of_eqv (eqv_symm ha)) (lt_of_lt_of_le h (le_of_eqv hb))

theorem lt_zero_of_neg_pos {a : QRat} (h : zero < -a) : a < zero := by
  rw [zero_lt_iff] at h
  rw [lt_zero_iff]
  change 0 < -a.num at h
  omega

theorem sq_nonneg (x : QRat) : zero ≤ x * x := by
  rw [zero_le_iff]
  change 0 ≤ x.num * x.num
  cases Int.le_total 0 x.num with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h1 : (0 : Int) ≤ -x.num := by omega
    have h2 : (-x.num) * (-x.num) = x.num * x.num := Int.neg_mul_neg x.num x.num
    rw [← h2]
    exact Int.mul_nonneg h1 h1

theorem sq_pos_of_not_eqv_zero {x : QRat} (hx : ¬ Eqv x zero) : zero < x * x := by
  rw [eqv_zero_iff] at hx
  rw [zero_lt_iff]
  change 0 < x.num * x.num
  cases Int.lt_trichotomy 0 x.num with
  | inl hpos => exact Int.mul_pos hpos hpos
  | inr hrest =>
    cases hrest with
    | inl heq => exact absurd heq.symm hx
    | inr hneg =>
      have hpos : (0 : Int) < -x.num := by omega
      have h2 : (-x.num) * (-x.num) = x.num * x.num := Int.neg_mul_neg x.num x.num
      rw [← h2]
      exact Int.mul_pos hpos hpos

theorem mul_nonneg {a b : QRat} (ha : zero ≤ a) (hb : zero ≤ b) : zero ≤ a * b := by
  rw [zero_le_iff] at ha hb ⊢
  exact Int.mul_nonneg ha hb

theorem mul_pos {a b : QRat} (ha : zero < a) (hb : zero < b) : zero < a * b := by
  rw [zero_lt_iff] at ha hb ⊢
  exact Int.mul_pos ha hb

theorem add_nonneg {a b : QRat} (ha : zero ≤ a) (hb : zero ≤ b) : zero ≤ a + b := by
  rw [zero_le_iff] at ha hb ⊢
  change 0 ≤ a.num * (b.den : Int) + b.num * (a.den : Int)
  have h1 : (0 : Int) ≤ a.num * (b.den : Int) := Int.mul_nonneg ha (den_int_nonneg b)
  have h2 : (0 : Int) ≤ b.num * (a.den : Int) := Int.mul_nonneg hb (den_int_nonneg a)
  omega

theorem add_pos_of_pos_of_nonneg {a b : QRat} (ha : zero < a) (hb : zero ≤ b) : zero < a + b := by
  rw [zero_lt_iff] at ha ⊢
  rw [zero_le_iff] at hb
  change 0 < a.num * (b.den : Int) + b.num * (a.den : Int)
  have h1 : (0 : Int) < a.num * (b.den : Int) := Int.mul_pos ha (den_int_pos b)
  have h2 : (0 : Int) ≤ b.num * (a.den : Int) := Int.mul_nonneg hb (den_int_nonneg a)
  omega

theorem add_pos_of_nonneg_of_pos {a b : QRat} (ha : zero ≤ a) (hb : zero < b) : zero < a + b := by
  rw [zero_le_iff] at ha
  rw [zero_lt_iff] at hb ⊢
  change 0 < a.num * (b.den : Int) + b.num * (a.den : Int)
  have h1 : (0 : Int) ≤ a.num * (b.den : Int) := Int.mul_nonneg ha (den_int_nonneg b)
  have h2 : (0 : Int) < b.num * (a.den : Int) := Int.mul_pos hb (den_int_pos a)
  omega

theorem le_add_of_nonneg_right {a b : QRat} (hb : zero ≤ b) : a ≤ a + b := by
  have hz : a + zero ≤ a + b := by
    rw [zero_le_iff] at hb
    change (a.num * (1 : Int) + (0 : Int) * (a.den : Int)) * ((a.den * b.den : Nat) : Int) ≤
      (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a.den * 1 : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.zero_mul, Int.add_zero, Int.add_mul]
    have hpos : (0 : Int) ≤ b.num * (a.den : Int) * (a.den : Int) :=
      Int.mul_nonneg (Int.mul_nonneg hb (den_int_nonneg a)) (den_int_nonneg a)
    have hrew : a.num * ((a.den : Int) * (b.den : Int)) = a.num * (b.den : Int) * (a.den : Int) := by
      ac_rfl
    rw [hrew]
    omega
  exact le_trans (le_of_eqv (eqv_symm (add_zero_eqv a))) hz

end QRat

infix:50 " ≈ℚ " => QRat.Eqv

end LyapunovLean4
