-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

import LyapunovLean4.SOS

/-!
# Formal Lyapunov SOS Certificate: `cubic_damped_oscillator`

2D nonlinear mechanical oscillator with cubic structural dissipation.
Generated automatically from exact rational Cholesky-LDLT Sum-of-Squares projection.
-/

namespace LyapunovLean4.Certificates.CubicDampedOscillator

open LyapunovLean4

/-- Synthesized Lyapunov polynomial `V(x1, x2) = x1^2 + (2/3)*x1*x2 + x2^2 + (3/4)*x1^4 + x1^2*x2^2 - (1/4)*x1*x2^3 + (3/4)*x2^4`. -/
def v : PolyExpr :=
  (PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.pow PolyExpr.var1 2) (PolyExpr.mul (PolyExpr.const (qmk 2 3)) (PolyExpr.mul PolyExpr.var1 PolyExpr.var2))) (PolyExpr.pow PolyExpr.var2 2)) (PolyExpr.mul (PolyExpr.const (qmk 3 4)) (PolyExpr.pow PolyExpr.var1 4))) (PolyExpr.mul (PolyExpr.pow PolyExpr.var1 2) (PolyExpr.pow PolyExpr.var2 2))) (PolyExpr.mul (PolyExpr.const (qmk (-1) 4)) (PolyExpr.mul PolyExpr.var1 (PolyExpr.pow PolyExpr.var2 3)))) (PolyExpr.mul (PolyExpr.const (qmk 3 4)) (PolyExpr.pow PolyExpr.var2 4)))

/-- Schur-ordered exact rational LDLT SOS decomposition for `V(x1, x2)`. -/
def sosV : SOSDecomp :=
  {
    d1 := (qmk 8 9)
    d2 := (qmk 1 1)
    alpha := (qmk 1 3)
    extraTerms := [
      ((qmk 3 4), (PolyExpr.add (PolyExpr.pow PolyExpr.var1 2) (PolyExpr.mul (PolyExpr.const (qmk (-1) 72)) (PolyExpr.pow PolyExpr.var2 2)))),
      ((qmk 49 48), (PolyExpr.add (PolyExpr.mul PolyExpr.var1 PolyExpr.var2) (PolyExpr.mul (PolyExpr.const (qmk (-6) 49)) (PolyExpr.pow PolyExpr.var2 2)))),
      ((qmk 248783 338688), (PolyExpr.pow PolyExpr.var2 2))
    ]
  }

/-- First vector-field component `f1(x1, x2) = x2 - x1^3`. -/
def f1 : PolyExpr :=
  (PolyExpr.add PolyExpr.var2 (PolyExpr.neg (PolyExpr.pow PolyExpr.var1 3)))

/-- Second vector-field component `f2(x1, x2) = -x1 - x2 - x2^3`. -/
def f2 : PolyExpr :=
  (PolyExpr.add (PolyExpr.add (PolyExpr.neg PolyExpr.var1) (PolyExpr.neg PolyExpr.var2)) (PolyExpr.neg (PolyExpr.pow PolyExpr.var2 3)))

/-- Exact rational LDLT SOS decomposition for `-grad(V) . f`. -/
def sosNegLie : SOSDecomp :=
  {
    d1 := (qmk 142511134340532322393078651 245200460902802188497920640)
    d2 := (qmk 31641727058222107 25150041221894400)
    alpha := (qmk 15202311496454075 63283454116444214)
    extraTerms := [
      ((qmk 3 1), (PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.mul (PolyExpr.const (qmk (-5) 288)) PolyExpr.var1) (PolyExpr.mul (PolyExpr.const (qmk (-295) 7056)) PolyExpr.var2)) (PolyExpr.pow PolyExpr.var1 3)) (PolyExpr.mul (PolyExpr.const (qmk (-1) 24)) (PolyExpr.pow PolyExpr.var2 3)))),
      ((qmk 2 1), (PolyExpr.add (PolyExpr.add (PolyExpr.mul (PolyExpr.const (qmk (-1) 98)) PolyExpr.var1) (PolyExpr.mul (PolyExpr.const (qmk (-1) 40)) PolyExpr.var2)) (PolyExpr.mul (PolyExpr.pow PolyExpr.var1 2) PolyExpr.var2))),
      ((qmk 2 1), (PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.mul (PolyExpr.const (qmk 3 40)) PolyExpr.var1) (PolyExpr.mul (PolyExpr.const (qmk 119 656)) PolyExpr.var2)) (PolyExpr.mul PolyExpr.var1 (PolyExpr.pow PolyExpr.var2 2))) (PolyExpr.mul (PolyExpr.const (qmk (-3) 16)) (PolyExpr.pow PolyExpr.var2 3)))),
      ((qmk 1123 384), (PolyExpr.add (PolyExpr.add (PolyExpr.mul (PolyExpr.const (qmk 18019 1381290)) PolyExpr.var1) (PolyExpr.mul (PolyExpr.const (qmk 3627998 115061457)) PolyExpr.var2)) (PolyExpr.pow PolyExpr.var2 3))),
      ((qmk 101 48), (PolyExpr.add (PolyExpr.add (PolyExpr.pow PolyExpr.var1 2) (PolyExpr.mul (PolyExpr.const (qmk (-1) 101)) (PolyExpr.mul PolyExpr.var1 PolyExpr.var2))) (PolyExpr.mul (PolyExpr.const (qmk (-144) 6161)) (PolyExpr.pow PolyExpr.var2 2)))),
      ((qmk 1697707 1478640), (PolyExpr.add (PolyExpr.mul PolyExpr.var1 PolyExpr.var2) (PolyExpr.mul (PolyExpr.const (qmk 122500 1697707)) (PolyExpr.pow PolyExpr.var2 2)))),
      ((qmk 6680695598677 1288702220388), (PolyExpr.pow PolyExpr.var2 2))
    ]
  }

theorem cubic_damped_oscillator_certificate_verified : VerifiedLyapunov v f1 f2 sosV :=
  lyapunov_certificate_sound sosNegLie (by rfl)

theorem cubic_damped_oscillator_pos_def (x₁ x₂ : QRat) (hnz : NonZero2 x₁ x₂) :
    QRat.zero < v.eval x₁ x₂ :=
  cubic_damped_oscillator_certificate_verified.pos_def x₁ x₂ hnz

theorem cubic_damped_oscillator_radially_coercive (x₁ x₂ : QRat) :
    sosV.coreExpr.eval x₁ x₂ ≤ v.eval x₁ x₂ :=
  cubic_damped_oscillator_certificate_verified.radially_coercive x₁ x₂

theorem cubic_damped_oscillator_strict_lie_descent (x₁ x₂ : QRat) (hnz : NonZero2 x₁ x₂) :
    (PolyExpr.lieDeriv v f1 f2).eval x₁ x₂ < QRat.zero :=
  cubic_damped_oscillator_certificate_verified.strict_lie_descent x₁ x₂ hnz

end LyapunovLean4.Certificates.CubicDampedOscillator
