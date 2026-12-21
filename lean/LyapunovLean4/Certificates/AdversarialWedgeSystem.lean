-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

import LyapunovLean4.SOS

/-!
# Formal Lyapunov SOS Certificate: `adversarial_wedge_system`

Two-timescale plant-actuator system where 10,000 uniform box samples miss a narrow origin slow-manifold instability wedge in float64 diagonal candidates.
Generated automatically from exact rational Cholesky-LDLT Sum-of-Squares projection.
-/

namespace LyapunovLean4.Certificates.AdversarialWedgeSystem

open LyapunovLean4

/-- Synthesized Lyapunov polynomial `V(x1, x2) = x1^2 + (5/4)*x1*x2 + (11/2)*x2^2`. -/
def v : PolyExpr :=
  (PolyExpr.add (PolyExpr.add (PolyExpr.pow PolyExpr.var1 2) (PolyExpr.mul (PolyExpr.const (qmk 5 4)) (PolyExpr.mul PolyExpr.var1 PolyExpr.var2))) (PolyExpr.mul (PolyExpr.const (qmk 11 2)) (PolyExpr.pow PolyExpr.var2 2)))

/-- Schur-ordered exact rational LDLT SOS decomposition for `V(x1, x2)`. -/
def sosV : SOSDecomp :=
  {
    d1 := (qmk 327 352)
    d2 := (qmk 11 2)
    alpha := (qmk 5 44)
    extraTerms := []
  }

/-- First vector-field component `f1(x1, x2) = (1/20)*x1 + 10*x2 - 4*x1^3`. -/
def f1 : PolyExpr :=
  (PolyExpr.add (PolyExpr.add (PolyExpr.mul (PolyExpr.const (qmk 1 20)) PolyExpr.var1) (PolyExpr.mul (PolyExpr.const (qmk 10 1)) PolyExpr.var2)) (PolyExpr.mul (PolyExpr.const (qmk (-4) 1)) (PolyExpr.pow PolyExpr.var1 3)))

/-- Second vector-field component `f2(x1, x2) = -x1 - 10*x2 - 4*x2^3`. -/
def f2 : PolyExpr :=
  (PolyExpr.add (PolyExpr.add (PolyExpr.neg PolyExpr.var1) (PolyExpr.mul (PolyExpr.const (qmk (-10) 1)) PolyExpr.var2)) (PolyExpr.mul (PolyExpr.const (qmk (-4) 1)) (PolyExpr.pow PolyExpr.var2 3)))

/-- Exact rational LDLT SOS decomposition for `-grad(V) . f`. -/
def sosNegLie : SOSDecomp :=
  {
    d1 := (qmk 111791 99840)
    d2 := (qmk 195 2)
    alpha := (qmk 11 624)
    extraTerms := [
      ((qmk 8 1), (PolyExpr.add (PolyExpr.add (PolyExpr.pow PolyExpr.var1 2) (PolyExpr.mul (PolyExpr.const (qmk 5 16)) (PolyExpr.mul PolyExpr.var1 PolyExpr.var2))) (PolyExpr.mul (PolyExpr.const (qmk (-67) 384)) (PolyExpr.pow PolyExpr.var2 2)))),
      ((qmk 193 96), (PolyExpr.add (PolyExpr.mul PolyExpr.var1 PolyExpr.var2) (PolyExpr.mul (PolyExpr.const (qmk 2255 1544)) (PolyExpr.pow PolyExpr.var2 2)))),
      ((qmk 35100773 889344), (PolyExpr.pow PolyExpr.var2 2))
    ]
  }

theorem adversarial_wedge_system_certificate_verified : VerifiedLyapunov v f1 f2 sosV :=
  lyapunov_certificate_sound sosNegLie (by rfl)

theorem adversarial_wedge_system_pos_def (x₁ x₂ : QRat) (hnz : NonZero2 x₁ x₂) :
    QRat.zero < v.eval x₁ x₂ :=
  adversarial_wedge_system_certificate_verified.pos_def x₁ x₂ hnz

theorem adversarial_wedge_system_radially_coercive (x₁ x₂ : QRat) :
    sosV.coreExpr.eval x₁ x₂ ≤ v.eval x₁ x₂ :=
  adversarial_wedge_system_certificate_verified.radially_coercive x₁ x₂

theorem adversarial_wedge_system_strict_lie_descent (x₁ x₂ : QRat) (hnz : NonZero2 x₁ x₂) :
    (PolyExpr.lieDeriv v f1 f2).eval x₁ x₂ < QRat.zero :=
  adversarial_wedge_system_certificate_verified.strict_lie_descent x₁ x₂ hnz

/-- Empirical false candidate `x1^2 + (114424/9837)*x2^2`. -/
def falseV : PolyExpr :=
  (PolyExpr.add (PolyExpr.pow PolyExpr.var1 2) (PolyExpr.mul (PolyExpr.const (qmk 114424 9837)) (PolyExpr.pow PolyExpr.var2 2)))

def cexX1 : QRat := (qmk (-1) 20)
def cexX2 : QRat := (qmk 0 1)

theorem adversarial_wedge_system_false_candidate_refuted :
    NonZero2 cexX1 cexX2 ∧
    QRat.abs cexX1 ≤ QRat.one ∧
    QRat.abs cexX2 ≤ QRat.one ∧
    QRat.zero < (PolyExpr.lieDeriv falseV f1 f2).eval cexX1 cexX2 ∧
    ¬ (∀ x₁ x₂ : QRat, NonZero2 x₁ x₂ →
        (PolyExpr.lieDeriv falseV f1 f2).eval x₁ x₂ < QRat.zero) :=
  refute_lie_descent_of_witness cexX1 cexX2 (by rfl)

end LyapunovLean4.Certificates.AdversarialWedgeSystem
