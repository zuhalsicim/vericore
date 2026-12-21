-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

import LyapunovLean4.QRat

/-!
# Constructive Bivariate Polynomial Reflection and Symbolic Lie Derivatives

Formalizes bivariate polynomials over `QRat`, canonical dense-list polynomial
normalization (`BiPoly := List (List QRat)`), symbolic partial derivatives, and
continuous-time Lie derivatives `∇V(x) · f(x)` with zero `Classical.choice`.
-/

namespace LyapunovLean4

/-- Univariate polynomial in `y` stored low-degree first: `[c₀, c₁, ...]` represents `∑ cᵢ yⁱ`. -/
abbrev UniPoly := List QRat

/-- Evaluate a univariate polynomial at `y` via Horner's rule. -/
def evalUni : UniPoly → QRat → QRat
  | [], _ => QRat.zero
  | c :: cs, y => c + y * evalUni cs y

def addUni : UniPoly → UniPoly → UniPoly
  | [], qs => qs
  | ps, [] => ps
  | p :: ps, q :: qs => QRat.reduce (p + q) :: addUni ps qs

def negUni : UniPoly → UniPoly
  | [] => []
  | p :: ps => QRat.reduce (-p) :: negUni ps

def scaleUni (c : QRat) : UniPoly → UniPoly
  | [] => []
  | p :: ps => QRat.reduce (c * p) :: scaleUni c ps

def mulUni : UniPoly → UniPoly → UniPoly
  | [], _ => []
  | p :: ps, qs => addUni (scaleUni p qs) (QRat.zero :: mulUni ps qs)

def isZeroUni : UniPoly → Bool
  | [] => true
  | c :: cs => decide (c ≈ℚ QRat.zero) && isZeroUni cs

def coeffEqvUni : UniPoly → UniPoly → Bool
  | [], qs => isZeroUni qs
  | ps, [] => isZeroUni ps
  | p :: ps, q :: qs => decide (p ≈ℚ q) && coeffEqvUni ps qs

theorem add_four_swap (a b c d : QRat) : (a + b) + (c + d) ≈ℚ (a + c) + (b + d) := by
  have h1 := QRat.add_assoc_eqv a b (c + d)
  have h2 : b + (c + d) ≈ℚ c + (b + d) := by
    have ha := QRat.eqv_symm (QRat.add_assoc_eqv b c d)
    have hb := QRat.add_congr (QRat.add_comm_eqv b c) (QRat.eqv_refl d)
    have hc := QRat.add_assoc_eqv c b d
    exact QRat.eqv_trans ha (QRat.eqv_trans hb hc)
  have h3 := QRat.add_congr (QRat.eqv_refl a) h2
  have h4 := QRat.eqv_symm (QRat.add_assoc_eqv a c (b + d))
  exact QRat.eqv_trans h1 (QRat.eqv_trans h3 h4)

theorem mul_left_comm_eqv (a b c : QRat) : a * (b * c) ≈ℚ b * (a * c) := by
  have ha := QRat.eqv_symm (QRat.mul_assoc_eqv a b c)
  have hb := QRat.mul_congr (QRat.mul_comm_eqv a b) (QRat.eqv_refl c)
  have hc := QRat.mul_assoc_eqv b a c
  exact QRat.eqv_trans ha (QRat.eqv_trans hb hc)

theorem evalUni_addUni : ∀ (ps qs : UniPoly) (y : QRat),
    evalUni (addUni ps qs) y ≈ℚ evalUni ps y + evalUni qs y
  | [], qs, y => QRat.eqv_symm (QRat.zero_add_eqv (evalUni qs y))
  | p :: ps, [], y => QRat.eqv_symm (QRat.add_zero_eqv (p + y * evalUni ps y))
  | p :: ps, q :: qs, y => by
    simp only [addUni, evalUni]
    have ih := evalUni_addUni ps qs y
    have hred : QRat.reduce (p + q) ≈ℚ p + q := QRat.reduce_eqv (p + q)
    have hmul : y * evalUni (addUni ps qs) y ≈ℚ y * (evalUni ps y + evalUni qs y) :=
      QRat.mul_congr (QRat.eqv_refl y) ih
    have hdist : y * (evalUni ps y + evalUni qs y) ≈ℚ y * evalUni ps y + y * evalUni qs y :=
      QRat.left_distrib_eqv y (evalUni ps y) (evalUni qs y)
    have hleft : QRat.reduce (p + q) + y * evalUni (addUni ps qs) y ≈ℚ
        (p + q) + (y * evalUni ps y + y * evalUni qs y) :=
      QRat.add_congr hred (QRat.eqv_trans hmul hdist)
    exact QRat.eqv_trans hleft (add_four_swap p q (y * evalUni ps y) (y * evalUni qs y))

theorem evalUni_negUni : ∀ (ps : UniPoly) (y : QRat),
    evalUni (negUni ps) y ≈ℚ -(evalUni ps y)
  | [], _ => QRat.eqv_symm QRat.neg_zero_eqv
  | p :: ps, y => by
    simp only [negUni, evalUni]
    have ih := evalUni_negUni ps y
    have hred : QRat.reduce (-p) ≈ℚ -p := QRat.reduce_eqv (-p)
    have hmul : y * evalUni (negUni ps) y ≈ℚ -(y * evalUni ps y) :=
      QRat.eqv_trans (QRat.mul_congr (QRat.eqv_refl y) ih) (QRat.mul_neg_eqv y (evalUni ps y))
    have hsum : QRat.reduce (-p) + y * evalUni (negUni ps) y ≈ℚ (-p) + (-(y * evalUni ps y)) :=
      QRat.add_congr hred hmul
    exact QRat.eqv_trans hsum (QRat.eqv_symm (QRat.neg_add_eqv p (y * evalUni ps y)))

theorem evalUni_scaleUni (c : QRat) : ∀ (ps : UniPoly) (y : QRat),
    evalUni (scaleUni c ps) y ≈ℚ c * evalUni ps y
  | [], _ => QRat.eqv_symm (QRat.mul_zero_eqv c)
  | p :: ps, y => by
    simp only [scaleUni, evalUni]
    have ih := evalUni_scaleUni c ps y
    have hred : QRat.reduce (c * p) ≈ℚ c * p := QRat.reduce_eqv (c * p)
    have hmul1 : y * evalUni (scaleUni c ps) y ≈ℚ y * (c * evalUni ps y) :=
      QRat.mul_congr (QRat.eqv_refl y) ih
    have hmul2 : y * (c * evalUni ps y) ≈ℚ c * (y * evalUni ps y) := by
      have ha := QRat.eqv_symm (QRat.mul_assoc_eqv y c (evalUni ps y))
      have hb := QRat.mul_congr (QRat.mul_comm_eqv y c) (QRat.eqv_refl (evalUni ps y))
      have hc := QRat.mul_assoc_eqv c y (evalUni ps y)
      exact QRat.eqv_trans ha (QRat.eqv_trans hb hc)
    have hsum : QRat.reduce (c * p) + y * evalUni (scaleUni c ps) y ≈ℚ
        c * p + c * (y * evalUni ps y) :=
      QRat.add_congr hred (QRat.eqv_trans hmul1 hmul2)
    exact QRat.eqv_trans hsum (QRat.eqv_symm (QRat.left_distrib_eqv c p (y * evalUni ps y)))

theorem evalUni_mulUni : ∀ (ps qs : UniPoly) (y : QRat),
    evalUni (mulUni ps qs) y ≈ℚ evalUni ps y * evalUni qs y
  | [], qs, y => QRat.eqv_symm (QRat.zero_mul_eqv (evalUni qs y))
  | p :: ps, qs, y => by
    simp only [mulUni, evalUni]
    have ih := evalUni_mulUni ps qs y
    have hadd := evalUni_addUni (scaleUni p qs) (QRat.zero :: mulUni ps qs) y
    have hsc := evalUni_scaleUni p qs y
    have hshift : evalUni (QRat.zero :: mulUni ps qs) y ≈ℚ (y * evalUni ps y) * evalUni qs y := by
      simp only [evalUni]
      have hz := QRat.zero_add_eqv (y * evalUni (mulUni ps qs) y)
      have hm := QRat.mul_congr (QRat.eqv_refl y) ih
      have ha := QRat.eqv_symm (QRat.mul_assoc_eqv y (evalUni ps y) (evalUni qs y))
      exact QRat.eqv_trans hz (QRat.eqv_trans hm ha)
    have hcomb := QRat.add_congr hsc hshift
    have hdist := QRat.eqv_symm (QRat.right_distrib_eqv p (y * evalUni ps y) (evalUni qs y))
    exact QRat.eqv_trans hadd (QRat.eqv_trans hcomb hdist)

theorem evalUni_of_isZeroUni : ∀ {ps : UniPoly}, isZeroUni ps = true → ∀ y : QRat,
    evalUni ps y ≈ℚ QRat.zero
  | [], _, _ => QRat.eqv_refl QRat.zero
  | c :: cs, h, y => by
    simp only [isZeroUni, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [evalUni]
    have ih := evalUni_of_isZeroUni h.2 y
    have hmul : y * evalUni cs y ≈ℚ QRat.zero :=
      QRat.eqv_trans (QRat.mul_congr (QRat.eqv_refl y) ih) (QRat.mul_zero_eqv y)
    exact QRat.eqv_trans (QRat.add_congr h.1 hmul) (QRat.zero_add_eqv QRat.zero)

theorem evalUni_of_coeffEqvUni : ∀ {ps qs : UniPoly}, coeffEqvUni ps qs = true → ∀ y : QRat,
    evalUni ps y ≈ℚ evalUni qs y
  | [], qs, h, y => QRat.eqv_symm (evalUni_of_isZeroUni h y)
  | p :: ps, [], h, y => evalUni_of_isZeroUni h y
  | p :: ps, q :: qs, h, y => by
    simp only [coeffEqvUni, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [evalUni]
    have ih := evalUni_of_coeffEqvUni h.2 y
    exact QRat.add_congr h.1 (QRat.mul_congr (QRat.eqv_refl y) ih)

/-- Bivariate polynomial in `(x₁, x₂)` represented as `List UniPoly` (`ℚ[x₂][x₁]`). -/
abbrev BiPoly := List UniPoly

/-- Evaluate a canonical bivariate polynomial at `(x₁, x₂)`. -/
def evalBi : BiPoly → QRat → QRat → QRat
  | [], _, _ => QRat.zero
  | row :: rows, x₁, x₂ => evalUni row x₂ + x₁ * evalBi rows x₁ x₂

def addBi : BiPoly → BiPoly → BiPoly
  | [], qs => qs
  | ps, [] => ps
  | p :: ps, q :: qs => addUni p q :: addBi ps qs

def negBi : BiPoly → BiPoly
  | [] => []
  | p :: ps => negUni p :: negBi ps

def scaleRowBi (row : UniPoly) : BiPoly → BiPoly
  | [] => []
  | p :: ps => mulUni row p :: scaleRowBi row ps

def mulBi : BiPoly → BiPoly → BiPoly
  | [], _ => []
  | p :: ps, qs => addBi (scaleRowBi p qs) ([] :: mulBi ps qs)

def powBi (p : BiPoly) : Nat → BiPoly
  | 0 => [[QRat.one]]
  | k + 1 => mulBi p (powBi p k)

def isZeroBi : BiPoly → Bool
  | [] => true
  | row :: rows => isZeroUni row && isZeroBi rows

def coeffEqvBi : BiPoly → BiPoly → Bool
  | [], qs => isZeroBi qs
  | ps, [] => isZeroBi ps
  | p :: ps, q :: qs => coeffEqvUni p q && coeffEqvBi ps qs

theorem evalBi_addBi : ∀ (ps qs : BiPoly) (x₁ x₂ : QRat),
    evalBi (addBi ps qs) x₁ x₂ ≈ℚ evalBi ps x₁ x₂ + evalBi qs x₁ x₂
  | [], qs, x₁, x₂ => QRat.eqv_symm (QRat.zero_add_eqv (evalBi qs x₁ x₂))
  | p :: ps, [], x₁, x₂ => QRat.eqv_symm (QRat.add_zero_eqv (evalUni p x₂ + x₁ * evalBi ps x₁ x₂))
  | p :: ps, q :: qs, x₁, x₂ => by
    simp only [addBi, evalBi]
    have hrow := evalUni_addUni p q x₂
    have ih := evalBi_addBi ps qs x₁ x₂
    have hmul : x₁ * evalBi (addBi ps qs) x₁ x₂ ≈ℚ x₁ * evalBi ps x₁ x₂ + x₁ * evalBi qs x₁ x₂ :=
      QRat.eqv_trans (QRat.mul_congr (QRat.eqv_refl x₁) ih)
        (QRat.left_distrib_eqv x₁ (evalBi ps x₁ x₂) (evalBi qs x₁ x₂))
    have hleft := QRat.add_congr hrow hmul
    exact QRat.eqv_trans hleft
      (add_four_swap (evalUni p x₂) (evalUni q x₂) (x₁ * evalBi ps x₁ x₂) (x₁ * evalBi qs x₁ x₂))

theorem evalBi_negBi : ∀ (ps : BiPoly) (x₁ x₂ : QRat),
    evalBi (negBi ps) x₁ x₂ ≈ℚ -(evalBi ps x₁ x₂)
  | [], _, _ => QRat.eqv_symm QRat.neg_zero_eqv
  | p :: ps, x₁, x₂ => by
    simp only [negBi, evalBi]
    have hrow := evalUni_negUni p x₂
    have ih := evalBi_negBi ps x₁ x₂
    have hmul : x₁ * evalBi (negBi ps) x₁ x₂ ≈ℚ -(x₁ * evalBi ps x₁ x₂) :=
      QRat.eqv_trans (QRat.mul_congr (QRat.eqv_refl x₁) ih)
        (QRat.mul_neg_eqv x₁ (evalBi ps x₁ x₂))
    exact QRat.eqv_trans (QRat.add_congr hrow hmul)
      (QRat.eqv_symm (QRat.neg_add_eqv (evalUni p x₂) (x₁ * evalBi ps x₁ x₂)))

theorem evalBi_scaleRowBi (row : UniPoly) : ∀ (ps : BiPoly) (x₁ x₂ : QRat),
    evalBi (scaleRowBi row ps) x₁ x₂ ≈ℚ evalUni row x₂ * evalBi ps x₁ x₂
  | [], _, x₂ => QRat.eqv_symm (QRat.mul_zero_eqv (evalUni row x₂))
  | p :: ps, x₁, x₂ => by
    simp only [scaleRowBi, evalBi]
    have hrow := evalUni_mulUni row p x₂
    have ih := evalBi_scaleRowBi row ps x₁ x₂
    have hmul1 : x₁ * evalBi (scaleRowBi row ps) x₁ x₂ ≈ℚ x₁ * (evalUni row x₂ * evalBi ps x₁ x₂) :=
      QRat.mul_congr (QRat.eqv_refl x₁) ih
    have hmul2 := mul_left_comm_eqv x₁ (evalUni row x₂) (evalBi ps x₁ x₂)
    have hsum := QRat.add_congr hrow (QRat.eqv_trans hmul1 hmul2)
    exact QRat.eqv_trans hsum
      (QRat.eqv_symm (QRat.left_distrib_eqv (evalUni row x₂) (evalUni p x₂) (x₁ * evalBi ps x₁ x₂)))

theorem evalBi_mulBi : ∀ (ps qs : BiPoly) (x₁ x₂ : QRat),
    evalBi (mulBi ps qs) x₁ x₂ ≈ℚ evalBi ps x₁ x₂ * evalBi qs x₁ x₂
  | [], qs, x₁, x₂ => QRat.eqv_symm (QRat.zero_mul_eqv (evalBi qs x₁ x₂))
  | p :: ps, qs, x₁, x₂ => by
    simp only [mulBi, evalBi]
    have ih := evalBi_mulBi ps qs x₁ x₂
    have hadd := evalBi_addBi (scaleRowBi p qs) ([] :: mulBi ps qs) x₁ x₂
    have hsc := evalBi_scaleRowBi p qs x₁ x₂
    have hshift : evalBi ([] :: mulBi ps qs) x₁ x₂ ≈ℚ
        (x₁ * evalBi ps x₁ x₂) * evalBi qs x₁ x₂ := by
      simp only [evalBi, evalUni]
      have hz := QRat.zero_add_eqv (x₁ * evalBi (mulBi ps qs) x₁ x₂)
      have hm := QRat.mul_congr (QRat.eqv_refl x₁) ih
      have ha := QRat.eqv_symm (QRat.mul_assoc_eqv x₁ (evalBi ps x₁ x₂) (evalBi qs x₁ x₂))
      exact QRat.eqv_trans hz (QRat.eqv_trans hm ha)
    have hcomb := QRat.add_congr hsc hshift
    have hdist := QRat.eqv_symm
      (QRat.right_distrib_eqv (evalUni p x₂) (x₁ * evalBi ps x₁ x₂) (evalBi qs x₁ x₂))
    exact QRat.eqv_trans hadd (QRat.eqv_trans hcomb hdist)

theorem evalBi_powBi (p : BiPoly) : ∀ (k : Nat) (x₁ x₂ : QRat),
    evalBi (powBi p k) x₁ x₂ ≈ℚ QRat.pow (evalBi p x₁ x₂) k
  | 0, x₁, x₂ => by
    simp only [powBi, evalBi, evalUni, QRat.pow]
    have h1 : QRat.one + x₂ * QRat.zero ≈ℚ QRat.one :=
      QRat.eqv_trans (QRat.add_congr (QRat.eqv_refl QRat.one) (QRat.mul_zero_eqv x₂))
        (QRat.add_zero_eqv QRat.one)
    exact QRat.eqv_trans (QRat.add_congr h1 (QRat.mul_zero_eqv x₁)) (QRat.add_zero_eqv QRat.one)
  | k + 1, x₁, x₂ => by
    simp only [powBi, QRat.pow]
    exact QRat.eqv_trans (evalBi_mulBi p (powBi p k) x₁ x₂)
      (QRat.mul_congr (QRat.eqv_refl (evalBi p x₁ x₂)) (evalBi_powBi p k x₁ x₂))

theorem evalBi_of_isZeroBi : ∀ {ps : BiPoly}, isZeroBi ps = true → ∀ x₁ x₂ : QRat,
    evalBi ps x₁ x₂ ≈ℚ QRat.zero
  | [], _, _, _ => QRat.eqv_refl QRat.zero
  | row :: rows, h, x₁, x₂ => by
    simp only [isZeroBi, Bool.and_eq_true] at h
    simp only [evalBi]
    have hr := evalUni_of_isZeroUni h.1 x₂
    have ih := evalBi_of_isZeroBi h.2 x₁ x₂
    have hmul : x₁ * evalBi rows x₁ x₂ ≈ℚ QRat.zero :=
      QRat.eqv_trans (QRat.mul_congr (QRat.eqv_refl x₁) ih) (QRat.mul_zero_eqv x₁)
    exact QRat.eqv_trans (QRat.add_congr hr hmul) (QRat.zero_add_eqv QRat.zero)

theorem evalBi_of_coeffEqvBi : ∀ {ps qs : BiPoly}, coeffEqvBi ps qs = true → ∀ x₁ x₂ : QRat,
    evalBi ps x₁ x₂ ≈ℚ evalBi qs x₁ x₂
  | [], qs, h, x₁, x₂ => QRat.eqv_symm (evalBi_of_isZeroBi h x₁ x₂)
  | p :: ps, [], h, x₁, x₂ => evalBi_of_isZeroBi h x₁ x₂
  | p :: ps, q :: qs, h, x₁, x₂ => by
    simp only [coeffEqvBi, Bool.and_eq_true] at h
    simp only [evalBi]
    exact QRat.add_congr (evalUni_of_coeffEqvUni h.1 x₂)
      (QRat.mul_congr (QRat.eqv_refl x₁) (evalBi_of_coeffEqvBi h.2 x₁ x₂))

/-- Symbolic bivariate polynomial AST over `QRat`. -/
inductive PolyExpr where
  | const (c : QRat)
  | var1
  | var2
  | add (p q : PolyExpr)
  | neg (p : PolyExpr)
  | sub (p q : PolyExpr)
  | mul (p q : PolyExpr)
  | pow (p : PolyExpr) (k : Nat)
  deriving DecidableEq, Repr

namespace PolyExpr

/-- Evaluate a polynomial expression at `(x₁, x₂) : QRat × QRat`. -/
def eval : PolyExpr → QRat → QRat → QRat
  | .const c, _, _ => c
  | .var1, x₁, _ => x₁
  | .var2, _, x₂ => x₂
  | .add p q, x₁, x₂ => p.eval x₁ x₂ + q.eval x₁ x₂
  | .neg p, x₁, x₂ => -(p.eval x₁ x₂)
  | .sub p q, x₁, x₂ => p.eval x₁ x₂ - q.eval x₁ x₂
  | .mul p q, x₁, x₂ => p.eval x₁ x₂ * q.eval x₁ x₂
  | .pow p k, x₁, x₂ => QRat.pow (p.eval x₁ x₂) k

/-- Well-definedness of polynomial evaluation under rational equivalence. -/
theorem eval_congr {x₁ x₁' x₂ x₂' : QRat} (h₁ : x₁ ≈ℚ x₁') (h₂ : x₂ ≈ℚ x₂') :
    ∀ p : PolyExpr, p.eval x₁ x₂ ≈ℚ p.eval x₁' x₂'
  | .const c => QRat.eqv_refl c
  | .var1 => h₁
  | .var2 => h₂
  | .add p q => QRat.add_congr (eval_congr h₁ h₂ p) (eval_congr h₁ h₂ q)
  | .neg p => QRat.neg_congr (eval_congr h₁ h₂ p)
  | .sub p q => QRat.sub_congr (eval_congr h₁ h₂ p) (eval_congr h₁ h₂ q)
  | .mul p q => QRat.mul_congr (eval_congr h₁ h₂ p) (eval_congr h₁ h₂ q)
  | .pow p k => QRat.pow_congr (eval_congr h₁ h₂ p) k

/-- Normalize a `PolyExpr` into canonical `BiPoly` coefficient form. -/
def toBiPoly : PolyExpr → BiPoly
  | .const c => [[c]]
  | .var1 => [[], [QRat.one]]
  | .var2 => [[QRat.zero, QRat.one]]
  | .add p q => addBi p.toBiPoly q.toBiPoly
  | .neg p => negBi p.toBiPoly
  | .sub p q => addBi p.toBiPoly (negBi q.toBiPoly)
  | .mul p q => mulBi p.toBiPoly q.toBiPoly
  | .pow p k => powBi p.toBiPoly k

theorem eval_toBiPoly : ∀ (p : PolyExpr) (x₁ x₂ : QRat),
    evalBi p.toBiPoly x₁ x₂ ≈ℚ p.eval x₁ x₂
  | .const c, x₁, x₂ => by
    simp only [toBiPoly, evalBi, evalUni, eval]
    have h1 : c + x₂ * QRat.zero ≈ℚ c :=
      QRat.eqv_trans (QRat.add_congr (QRat.eqv_refl c) (QRat.mul_zero_eqv x₂)) (QRat.add_zero_eqv c)
    exact QRat.eqv_trans (QRat.add_congr h1 (QRat.mul_zero_eqv x₁)) (QRat.add_zero_eqv c)
  | .var1, x₁, x₂ => by
    simp only [toBiPoly, evalBi, evalUni, eval]
    have hrow1 : QRat.one + x₂ * QRat.zero ≈ℚ QRat.one :=
      QRat.eqv_trans (QRat.add_congr (QRat.eqv_refl _) (QRat.mul_zero_eqv x₂))
        (QRat.add_zero_eqv QRat.one)
    have htail : (QRat.one + x₂ * QRat.zero) + x₁ * QRat.zero ≈ℚ QRat.one :=
      QRat.eqv_trans (QRat.add_congr hrow1 (QRat.mul_zero_eqv x₁)) (QRat.add_zero_eqv QRat.one)
    have hmul : x₁ * ((QRat.one + x₂ * QRat.zero) + x₁ * QRat.zero) ≈ℚ x₁ :=
      QRat.eqv_trans (QRat.mul_congr (QRat.eqv_refl x₁) htail) (QRat.mul_one_eqv x₁)
    exact QRat.eqv_trans (QRat.zero_add_eqv _) hmul
  | .var2, x₁, x₂ => by
    simp only [toBiPoly, evalBi, evalUni, eval]
    have h1 : QRat.one + x₂ * QRat.zero ≈ℚ QRat.one :=
      QRat.eqv_trans (QRat.add_congr (QRat.eqv_refl _) (QRat.mul_zero_eqv x₂))
        (QRat.add_zero_eqv QRat.one)
    have h2 : x₂ * (QRat.one + x₂ * QRat.zero) ≈ℚ x₂ :=
      QRat.eqv_trans (QRat.mul_congr (QRat.eqv_refl x₂) h1) (QRat.mul_one_eqv x₂)
    have h3 : QRat.zero + x₂ * (QRat.one + x₂ * QRat.zero) ≈ℚ x₂ :=
      QRat.eqv_trans (QRat.zero_add_eqv _) h2
    exact QRat.eqv_trans (QRat.add_congr h3 (QRat.mul_zero_eqv x₁)) (QRat.add_zero_eqv x₂)
  | .add p q, x₁, x₂ =>
    QRat.eqv_trans (evalBi_addBi p.toBiPoly q.toBiPoly x₁ x₂)
      (QRat.add_congr (eval_toBiPoly p x₁ x₂) (eval_toBiPoly q x₁ x₂))
  | .neg p, x₁, x₂ =>
    QRat.eqv_trans (evalBi_negBi p.toBiPoly x₁ x₂) (QRat.neg_congr (eval_toBiPoly p x₁ x₂))
  | .sub p q, x₁, x₂ => by
    simp only [toBiPoly, eval]
    have hadd := evalBi_addBi p.toBiPoly (negBi q.toBiPoly) x₁ x₂
    have hneg := evalBi_negBi q.toBiPoly x₁ x₂
    have hcomb := QRat.add_congr (eval_toBiPoly p x₁ x₂)
      (QRat.eqv_trans hneg (QRat.neg_congr (eval_toBiPoly q x₁ x₂)))
    exact QRat.eqv_trans hadd hcomb
  | .mul p q, x₁, x₂ =>
    QRat.eqv_trans (evalBi_mulBi p.toBiPoly q.toBiPoly x₁ x₂)
      (QRat.mul_congr (eval_toBiPoly p x₁ x₂) (eval_toBiPoly q x₁ x₂))
  | .pow p k, x₁, x₂ =>
    QRat.eqv_trans (evalBi_powBi p.toBiPoly k x₁ x₂)
      (QRat.pow_congr (eval_toBiPoly p x₁ x₂) k)

/--
Verified polynomial reflection theorem: if canonical coefficient normalization
reports `coeffEqvBi a.toBiPoly b.toBiPoly = true` (dischargeable by `rfl`),
then `a` and `b` evaluate to equal rationals for all `(x₁, x₂) : QRat × QRat`.
-/
theorem eval_eqv_of_coeffEqv {a b : PolyExpr}
    (h : coeffEqvBi a.toBiPoly b.toBiPoly = true) (x₁ x₂ : QRat) :
    a.eval x₁ x₂ ≈ℚ b.eval x₁ x₂ := by
  have ha := QRat.eqv_symm (eval_toBiPoly a x₁ x₂)
  have hmid := evalBi_of_coeffEqvBi h x₁ x₂
  have hb := eval_toBiPoly b x₁ x₂
  exact QRat.eqv_trans ha (QRat.eqv_trans hmid hb)

/-- Formal partial derivative `∂p / ∂x₁`. -/
def deriv1 : PolyExpr → PolyExpr
  | .const _ => .const QRat.zero
  | .var1 => .const QRat.one
  | .var2 => .const QRat.zero
  | .add p q => .add p.deriv1 q.deriv1
  | .neg p => .neg p.deriv1
  | .sub p q => .sub p.deriv1 q.deriv1
  | .mul p q => .add (.mul p.deriv1 q) (.mul p q.deriv1)
  | .pow _ 0 => .const QRat.zero
  | .pow p (k + 1) => .mul (.mul (.const (QRat.ofInt (k + 1))) (.pow p k)) p.deriv1

/-- Formal partial derivative `∂p / ∂x₂`. -/
def deriv2 : PolyExpr → PolyExpr
  | .const _ => .const QRat.zero
  | .var1 => .const QRat.zero
  | .var2 => .const QRat.one
  | .add p q => .add p.deriv2 q.deriv2
  | .neg p => .neg p.deriv2
  | .sub p q => .sub p.deriv2 q.deriv2
  | .mul p q => .add (.mul p.deriv2 q) (.mul p q.deriv2)
  | .pow _ 0 => .const QRat.zero
  | .pow p (k + 1) => .mul (.mul (.const (QRat.ofInt (k + 1))) (.pow p k)) p.deriv2

/-- Symbolic continuous-time Lie derivative `V̇(x) = ∂V/∂x₁ · f₁(x) + ∂V/∂x₂ · f₂(x)`. -/
def lieDeriv (v f₁ f₂ : PolyExpr) : PolyExpr :=
  .add (.mul v.deriv1 f₁) (.mul v.deriv2 f₂)

/-- Linearity of the formal Lie derivative in the candidate function `V = V₁ + V₂`. -/
theorem lieDeriv_add_eval (v₁ v₂ f₁ f₂ : PolyExpr) (x₁ x₂ : QRat) :
    (lieDeriv (.add v₁ v₂) f₁ f₂).eval x₁ x₂ ≈ℚ
      (lieDeriv v₁ f₁ f₂).eval x₁ x₂ + (lieDeriv v₂ f₁ f₂).eval x₁ x₂ := by
  simp only [lieDeriv, deriv1, deriv2, eval]
  have hd1 := QRat.right_distrib_eqv (v₁.deriv1.eval x₁ x₂) (v₂.deriv1.eval x₁ x₂) (f₁.eval x₁ x₂)
  have hd2 := QRat.right_distrib_eqv (v₁.deriv2.eval x₁ x₂) (v₂.deriv2.eval x₁ x₂) (f₂.eval x₁ x₂)
  have hcomb := QRat.add_congr hd1 hd2
  exact QRat.eqv_trans hcomb (add_four_swap
    (v₁.deriv1.eval x₁ x₂ * f₁.eval x₁ x₂)
    (v₂.deriv1.eval x₁ x₂ * f₁.eval x₁ x₂)
    (v₁.deriv2.eval x₁ x₂ * f₂.eval x₁ x₂)
    (v₂.deriv2.eval x₁ x₂ * f₂.eval x₁ x₂))

end PolyExpr

end LyapunovLean4
