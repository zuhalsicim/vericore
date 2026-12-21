-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

import LyapunovLean4.Poly2

/-!
# Constructive Schur-Ordered LDLT Sum-of-Squares Lyapunov Certificates

Formalizes exact rational Sum-of-Squares (SOS) certificates produced from
degree-descending Cholesky-LDLT Gram factorizations, proving global positive
definiteness, quadratic radial coercivity, strict Lie-derivative descent for
nonlinear and switched cyber-physical ODEs, and exact rational counterexample
refutation of false floating-point candidates.
-/

namespace LyapunovLean4

/-- Non-origin state predicate `(x₁, x₂) ≠ (0, 0)` over constructive rationals. -/
def NonZero2 (x₁ x₂ : QRat) : Prop :=
  ¬ (x₁ ≈ℚ QRat.zero ∧ x₂ ≈ℚ QRat.zero)

instance (x₁ x₂ : QRat) : Decidable (NonZero2 x₁ x₂) :=
  inferInstanceAs (Decidable (¬ (x₁ ≈ℚ QRat.zero ∧ x₂ ≈ℚ QRat.zero)))

/--
Schur-ordered exact rational LDLT Sum-of-Squares decomposition:
`d₁ * x₁² + d₂ * (x₂ + α * x₁)² + ∑ (wᵢ * ℓᵢ(x₁, x₂)²)`.
-/
structure SOSDecomp where
  d1 : QRat
  d2 : QRat
  alpha : QRat
  extraTerms : List (QRat × PolyExpr)
  deriving DecidableEq, Repr

namespace SOSDecomp

def linearForm2 (alpha : QRat) : PolyExpr :=
  .add .var2 (.mul (.const alpha) .var1)

def coreExpr (s : SOSDecomp) : PolyExpr :=
  let l2 := linearForm2 s.alpha
  .add
    (.mul (.const s.d1) (.mul .var1 .var1))
    (.mul (.const s.d2) (.mul l2 l2))

def extraExpr : List (QRat × PolyExpr) → PolyExpr
  | [] => .const QRat.zero
  | (w, l) :: rest => .add (.mul (.const w) (.mul l l)) (extraExpr rest)

def toPolyExpr (s : SOSDecomp) : PolyExpr :=
  .add s.coreExpr (extraExpr s.extraTerms)

def weightsNonneg : List (QRat × PolyExpr) → Bool
  | [] => true
  | (w, _) :: rest => decide (QRat.zero ≤ w) && weightsNonneg rest

def weightsPos : List (QRat × PolyExpr) → Bool
  | [] => true
  | (w, _) :: rest => decide (QRat.zero < w) && weightsPos rest

/-- Decidable certificate validator: positive linear-core pivots, nonnegative extra weights, and exact polynomial identity. -/
def validFor (s : SOSDecomp) (target : PolyExpr) : Bool :=
  decide (QRat.zero < s.d1) &&
  decide (QRat.zero < s.d2) &&
  weightsNonneg s.extraTerms &&
  coeffEqvBi target.toBiPoly s.toPolyExpr.toBiPoly

theorem core_nonneg {s : SOSDecomp} (hd1 : QRat.zero < s.d1) (hd2 : QRat.zero < s.d2)
    (x₁ x₂ : QRat) :
    QRat.zero ≤ s.coreExpr.eval x₁ x₂ := by
  simp only [coreExpr, linearForm2, PolyExpr.eval]
  have t1 : QRat.zero ≤ s.d1 * (x₁ * x₁) :=
    QRat.mul_nonneg (QRat.le_of_lt hd1) (QRat.sq_nonneg x₁)
  have t2 : QRat.zero ≤ s.d2 * ((x₂ + s.alpha * x₁) * (x₂ + s.alpha * x₁)) :=
    QRat.mul_nonneg (QRat.le_of_lt hd2) (QRat.sq_nonneg (x₂ + s.alpha * x₁))
  exact QRat.add_nonneg t1 t2

theorem core_pos_of_nonzero {s : SOSDecomp} (hd1 : QRat.zero < s.d1) (hd2 : QRat.zero < s.d2)
    {x₁ x₂ : QRat} (hnz : NonZero2 x₁ x₂) :
    QRat.zero < s.coreExpr.eval x₁ x₂ := by
  simp only [coreExpr, linearForm2, PolyExpr.eval]
  if hx1 : x₁ ≈ℚ QRat.zero then
    have hx2 : ¬ (x₂ ≈ℚ QRat.zero) := fun hx2 => hnz ⟨hx1, hx2⟩
    have hax : s.alpha * x₁ ≈ℚ QRat.zero :=
      QRat.eqv_trans (QRat.mul_congr (QRat.eqv_refl s.alpha) hx1) (QRat.mul_zero_eqv s.alpha)
    have hl2_eqv : x₂ + s.alpha * x₁ ≈ℚ x₂ :=
      QRat.eqv_trans (QRat.add_congr (QRat.eqv_refl x₂) hax) (QRat.add_zero_eqv x₂)
    have hl2_nz : ¬ ((x₂ + s.alpha * x₁) ≈ℚ QRat.zero) := fun hzero =>
      hx2 (QRat.eqv_trans (QRat.eqv_symm hl2_eqv) hzero)
    have t1 : QRat.zero ≤ s.d1 * (x₁ * x₁) :=
      QRat.mul_nonneg (QRat.le_of_lt hd1) (QRat.sq_nonneg x₁)
    have t2 : QRat.zero < s.d2 * ((x₂ + s.alpha * x₁) * (x₂ + s.alpha * x₁)) :=
      QRat.mul_pos hd2 (QRat.sq_pos_of_not_eqv_zero hl2_nz)
    exact QRat.add_pos_of_nonneg_of_pos t1 t2
  else
    have t1 : QRat.zero < s.d1 * (x₁ * x₁) :=
      QRat.mul_pos hd1 (QRat.sq_pos_of_not_eqv_zero hx1)
    have t2 : QRat.zero ≤ s.d2 * ((x₂ + s.alpha * x₁) * (x₂ + s.alpha * x₁)) :=
      QRat.mul_nonneg (QRat.le_of_lt hd2) (QRat.sq_nonneg (x₂ + s.alpha * x₁))
    exact QRat.add_pos_of_pos_of_nonneg t1 t2

theorem extra_nonneg : ∀ {terms : List (QRat × PolyExpr)},
    weightsNonneg terms = true → ∀ x₁ x₂ : QRat,
    QRat.zero ≤ (extraExpr terms).eval x₁ x₂
  | [], _, _, _ => QRat.le_refl QRat.zero
  | (w, l) :: rest, h, x₁, x₂ => by
    simp only [weightsNonneg, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [extraExpr, PolyExpr.eval]
    have hw : QRat.zero ≤ w * (l.eval x₁ x₂ * l.eval x₁ x₂) :=
      QRat.mul_nonneg h.1 (QRat.sq_nonneg (l.eval x₁ x₂))
    exact QRat.add_nonneg hw (extra_nonneg h.2 x₁ x₂)

/-- Quadratic coercivity (radial unboundedness) lower bound certified by SOS decomposition. -/
theorem poly_ge_core_of_valid {s : SOSDecomp} {target : PolyExpr}
    (hv : s.validFor target = true) (x₁ x₂ : QRat) :
    s.coreExpr.eval x₁ x₂ ≤ target.eval x₁ x₂ := by
  simp only [validFor, Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨_, _⟩, hw⟩, hcoeff⟩
  have heqv : target.eval x₁ x₂ ≈ℚ s.toPolyExpr.eval x₁ x₂ :=
    PolyExpr.eval_eqv_of_coeffEqv hcoeff x₁ x₂
  have hextra : QRat.zero ≤ (extraExpr s.extraTerms).eval x₁ x₂ :=
    extra_nonneg hw x₁ x₂
  have hle : s.coreExpr.eval x₁ x₂ ≤ s.toPolyExpr.eval x₁ x₂ := by
    simp only [toPolyExpr, PolyExpr.eval]
    exact QRat.le_add_of_nonneg_right hextra
  exact QRat.le_congr (QRat.eqv_refl _) (QRat.eqv_symm heqv) hle

/-- Global nonnegativity certified by a valid SOS decomposition. -/
theorem poly_nonneg_of_valid {s : SOSDecomp} {target : PolyExpr}
    (hv : s.validFor target = true) (x₁ x₂ : QRat) :
    QRat.zero ≤ target.eval x₁ x₂ := by
  have hle := poly_ge_core_of_valid hv x₁ x₂
  simp only [validFor, Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨hd1, hd2⟩, _⟩, _⟩
  exact QRat.le_trans (core_nonneg hd1 hd2 x₁ x₂) hle

/-- Global strict positivity on `ℚ² \ {(0, 0)}` certified by a valid SOS decomposition. -/
theorem poly_pos_of_valid {s : SOSDecomp} {target : PolyExpr}
    (hv : s.validFor target = true) {x₁ x₂ : QRat} (hnz : NonZero2 x₁ x₂) :
    QRat.zero < target.eval x₁ x₂ := by
  have hle := poly_ge_core_of_valid hv x₁ x₂
  simp only [validFor, Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨hd1, hd2⟩, _⟩, _⟩
  exact QRat.lt_of_lt_of_le (core_pos_of_nonzero hd1 hd2 hnz) hle

end SOSDecomp

/-- If `-V̇(x)` has a valid SOS certificate, then `V̇(x) < 0` for all `(x₁, x₂) ≠ (0, 0)`. -/
theorem lieDeriv_neg_of_valid {v f₁ f₂ : PolyExpr} {sosNegLie : SOSDecomp}
    (hv : sosNegLie.validFor (.neg (PolyExpr.lieDeriv v f₁ f₂)) = true)
    {x₁ x₂ : QRat} (hnz : NonZero2 x₁ x₂) :
    (PolyExpr.lieDeriv v f₁ f₂).eval x₁ x₂ < QRat.zero := by
  have hpos : QRat.zero < (PolyExpr.neg (PolyExpr.lieDeriv v f₁ f₂)).eval x₁ x₂ :=
    SOSDecomp.poly_pos_of_valid hv hnz
  simp only [PolyExpr.eval] at hpos
  exact QRat.lt_zero_of_neg_pos hpos

/-- Complete decidable Lyapunov certificate check for a 2D polynomial ODE `ẋ = f(x)`. -/
def checkLyapunov (v f₁ f₂ : PolyExpr) (sosV sosNegLie : SOSDecomp) : Bool :=
  decide (f₁.eval QRat.zero QRat.zero ≈ℚ QRat.zero) &&
  decide (f₂.eval QRat.zero QRat.zero ≈ℚ QRat.zero) &&
  decide (v.eval QRat.zero QRat.zero ≈ℚ QRat.zero) &&
  sosV.validFor v &&
  sosNegLie.validFor (.neg (PolyExpr.lieDeriv v f₁ f₂))

/-- Verified continuous-time Lyapunov stability properties guaranteed by `checkLyapunov`. -/
structure VerifiedLyapunov (v f₁ f₂ : PolyExpr) (sosV : SOSDecomp) : Prop where
  equilibrium_f1 : f₁.eval QRat.zero QRat.zero ≈ℚ QRat.zero
  equilibrium_f2 : f₂.eval QRat.zero QRat.zero ≈ℚ QRat.zero
  zero_at_origin : v.eval QRat.zero QRat.zero ≈ℚ QRat.zero
  pos_def : ∀ x₁ x₂ : QRat, NonZero2 x₁ x₂ → QRat.zero < v.eval x₁ x₂
  radially_coercive : ∀ x₁ x₂ : QRat, sosV.coreExpr.eval x₁ x₂ ≤ v.eval x₁ x₂
  strict_lie_descent : ∀ x₁ x₂ : QRat, NonZero2 x₁ x₂ →
    (PolyExpr.lieDeriv v f₁ f₂).eval x₁ x₂ < QRat.zero

/-- Master soundness theorem for single-mode polynomial Lyapunov SOS certificates. -/
theorem lyapunov_certificate_sound {v f₁ f₂ : PolyExpr} {sosV : SOSDecomp}
    (sosNegLie : SOSDecomp)
    (h : checkLyapunov v f₁ f₂ sosV sosNegLie = true) :
    VerifiedLyapunov v f₁ f₂ sosV := by
  simp only [checkLyapunov, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hf1, hf2⟩, hv0⟩, hV⟩, hLie⟩
  exact {
    equilibrium_f1 := hf1
    equilibrium_f2 := hf2
    zero_at_origin := hv0
    pos_def := fun _ _ hnz => SOSDecomp.poly_pos_of_valid hV hnz
    radially_coercive := fun x₁ x₂ => SOSDecomp.poly_ge_core_of_valid hV x₁ x₂
    strict_lie_descent := fun _ _ hnz => lieDeriv_neg_of_valid hLie hnz
  }

/-- Two-mode discrete switching index `σ ∈ {mode1, mode2}` for switched cyber-physical loops. -/
inductive SwitchMode where
  | mode1
  | mode2
  deriving DecidableEq, Repr

def modeField1 (f₁_1 f₁_2 : PolyExpr) : SwitchMode → PolyExpr
  | .mode1 => f₁_1
  | .mode2 => f₁_2

def modeField2 (f₂_1 f₂_2 : PolyExpr) : SwitchMode → PolyExpr
  | .mode1 => f₂_1
  | .mode2 => f₂_2

/-- Complete decidable check for a common Lyapunov certificate across two switching modes. -/
def checkSwitchedLyapunov
    (v f₁_1 f₂_1 f₁_2 f₂_2 : PolyExpr)
    (sosV sosNegLie1 sosNegLie2 : SOSDecomp) : Bool :=
  checkLyapunov v f₁_1 f₂_1 sosV sosNegLie1 &&
  checkLyapunov v f₁_2 f₂_2 sosV sosNegLie2

/-- Verified common Lyapunov stability properties across all switching modes `σ`. -/
structure VerifiedSwitchedLyapunov
    (v f₁_1 f₂_1 f₁_2 f₂_2 : PolyExpr) (sosV : SOSDecomp) : Prop where
  zero_at_origin : v.eval QRat.zero QRat.zero ≈ℚ QRat.zero
  pos_def : ∀ x₁ x₂ : QRat, NonZero2 x₁ x₂ → QRat.zero < v.eval x₁ x₂
  radially_coercive : ∀ x₁ x₂ : QRat, sosV.coreExpr.eval x₁ x₂ ≤ v.eval x₁ x₂
  equilibrium_all_modes : ∀ σ : SwitchMode,
    (modeField1 f₁_1 f₁_2 σ).eval QRat.zero QRat.zero ≈ℚ QRat.zero ∧
    (modeField2 f₂_1 f₂_2 σ).eval QRat.zero QRat.zero ≈ℚ QRat.zero
  strict_lie_descent_all_modes : ∀ (σ : SwitchMode) (x₁ x₂ : QRat), NonZero2 x₁ x₂ →
    (PolyExpr.lieDeriv v (modeField1 f₁_1 f₁_2 σ) (modeField2 f₂_1 f₂_2 σ)).eval x₁ x₂ < QRat.zero

/-- Master soundness theorem for common Lyapunov SOS certificates of switched systems. -/
theorem switched_lyapunov_certificate_sound
    {v f₁_1 f₂_1 f₁_2 f₂_2 : PolyExpr}
    {sosV : SOSDecomp}
    (sosNegLie1 sosNegLie2 : SOSDecomp)
    (h : checkSwitchedLyapunov v f₁_1 f₂_1 f₁_2 f₂_2 sosV sosNegLie1 sosNegLie2 = true) :
    VerifiedSwitchedLyapunov v f₁_1 f₂_1 f₁_2 f₂_2 sosV := by
  simp only [checkSwitchedLyapunov, Bool.and_eq_true] at h
  have h1 := lyapunov_certificate_sound sosNegLie1 h.1
  have h2 := lyapunov_certificate_sound sosNegLie2 h.2
  exact {
    zero_at_origin := h1.zero_at_origin
    pos_def := h1.pos_def
    radially_coercive := h1.radially_coercive
    equilibrium_all_modes := fun σ => by
      cases σ with
      | mode1 => exact ⟨h1.equilibrium_f1, h1.equilibrium_f2⟩
      | mode2 => exact ⟨h2.equilibrium_f1, h2.equilibrium_f2⟩
    strict_lie_descent_all_modes := fun σ x₁ x₂ hnz => by
      cases σ with
      | mode1 => exact h1.strict_lie_descent x₁ x₂ hnz
      | mode2 => exact h2.strict_lie_descent x₁ x₂ hnz
  }

/-- Decidable check that `(cx₁, cx₂) ∈ [-1, 1]² \ {(0, 0)}` strictly violates Lie-derivative descent (`V̇(cx) > 0`). -/
def checkStrictLieViolationInUnitBox (v f₁ f₂ : PolyExpr) (cx₁ cx₂ : QRat) : Bool :=
  decide (NonZero2 cx₁ cx₂) &&
  decide (QRat.abs cx₁ ≤ QRat.one) &&
  decide (QRat.abs cx₂ ≤ QRat.one) &&
  decide (QRat.zero < (PolyExpr.lieDeriv v f₁ f₂).eval cx₁ cx₂)

/-- Constructive refutation theorem: a verified box counterexample disproves global Lie descent. -/
theorem refute_lie_descent_of_witness {v f₁ f₂ : PolyExpr} (cx₁ cx₂ : QRat)
    (h : checkStrictLieViolationInUnitBox v f₁ f₂ cx₁ cx₂ = true) :
    NonZero2 cx₁ cx₂ ∧
    QRat.abs cx₁ ≤ QRat.one ∧
    QRat.abs cx₂ ≤ QRat.one ∧
    QRat.zero < (PolyExpr.lieDeriv v f₁ f₂).eval cx₁ cx₂ ∧
    ¬ (∀ x₁ x₂ : QRat, NonZero2 x₁ x₂ →
        (PolyExpr.lieDeriv v f₁ f₂).eval x₁ x₂ < QRat.zero) := by
  simp only [checkStrictLieViolationInUnitBox, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hnz, hb1⟩, hb2⟩, hpos⟩
  refine ⟨hnz, hb1, hb2, hpos, ?_⟩
  intro hall
  have hneg := hall cx₁ cx₂ hnz
  rw [QRat.zero_lt_iff] at hpos
  rw [QRat.lt_zero_iff] at hneg
  omega

end LyapunovLean4
