-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

import LyapunovLean4.SOS

/-!
# Formal Lyapunov SOS Certificate: `switched_thermal_actuator`

2D switched thermal-actuator control loop requiring a common quadratic+quartic rational SOS Lyapunov certificate across both switching modes.
Generated automatically from exact rational Cholesky-LDLT Sum-of-Squares projection.
-/

namespace LyapunovLean4.Certificates.SwitchedThermalActuator

open LyapunovLean4

/-- Synthesized Lyapunov polynomial `V(x1, x2) = x1^2 + (5/4)*x2^2 + (1/4)*x1^4 - (1/4)*x1^3*x2 + (3/4)*x1^2*x2^2 - (1/4)*x1*x2^3 + (3/2)*x2^4`. -/
def v : PolyExpr :=
  (PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.pow PolyExpr.var1 2) (PolyExpr.mul (PolyExpr.const (qmk 5 4)) (PolyExpr.pow PolyExpr.var2 2))) (PolyExpr.mul (PolyExpr.const (qmk 1 4)) (PolyExpr.pow PolyExpr.var1 4))) (PolyExpr.mul (PolyExpr.const (qmk (-1) 4)) (PolyExpr.mul (PolyExpr.pow PolyExpr.var1 3) PolyExpr.var2))) (PolyExpr.mul (PolyExpr.const (qmk 3 4)) (PolyExpr.mul (PolyExpr.pow PolyExpr.var1 2) (PolyExpr.pow PolyExpr.var2 2)))) (PolyExpr.mul (PolyExpr.const (qmk (-1) 4)) (PolyExpr.mul PolyExpr.var1 (PolyExpr.pow PolyExpr.var2 3)))) (PolyExpr.mul (PolyExpr.const (qmk 3 2)) (PolyExpr.pow PolyExpr.var2 4)))

/-- Schur-ordered exact rational LDLT SOS decomposition for `V(x1, x2)`. -/
def sosV : SOSDecomp :=
  {
    d1 := (qmk 1 1)
    d2 := (qmk 5 4)
    alpha := (qmk 0 1)
    extraTerms := [
      ((qmk 1 4), (PolyExpr.add (PolyExpr.add (PolyExpr.pow PolyExpr.var1 2) (PolyExpr.mul (PolyExpr.const (qmk (-1) 2)) (PolyExpr.mul PolyExpr.var1 PolyExpr.var2))) (PolyExpr.mul (PolyExpr.const (qmk (-3) 22)) (PolyExpr.pow PolyExpr.var2 2)))),
      ((qmk 133 176), (PolyExpr.add (PolyExpr.mul PolyExpr.var1 PolyExpr.var2) (PolyExpr.mul (PolyExpr.const (qmk (-25) 133)) (PolyExpr.pow PolyExpr.var2 2)))),
      ((qmk 23635 16093), (PolyExpr.pow PolyExpr.var2 2))
    ]
  }

def f1_mode1 : PolyExpr :=
  (PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.neg PolyExpr.var1) (PolyExpr.mul (PolyExpr.const (qmk 3 1)) PolyExpr.var2)) (PolyExpr.neg (PolyExpr.pow PolyExpr.var1 3))) (PolyExpr.mul (PolyExpr.const (qmk 3 1)) (PolyExpr.mul PolyExpr.var1 (PolyExpr.pow PolyExpr.var2 2))))

def f2_mode1 : PolyExpr :=
  (PolyExpr.add (PolyExpr.add (PolyExpr.neg PolyExpr.var1) (PolyExpr.neg PolyExpr.var2)) (PolyExpr.neg (PolyExpr.pow PolyExpr.var2 3)))

def f1_mode2 : PolyExpr :=
  (PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.mul (PolyExpr.const (qmk (-2) 1)) PolyExpr.var1) PolyExpr.var2) (PolyExpr.neg (PolyExpr.pow PolyExpr.var1 3))) (PolyExpr.mul (PolyExpr.const (qmk 3 1)) (PolyExpr.mul PolyExpr.var1 (PolyExpr.pow PolyExpr.var2 2))))

def f2_mode2 : PolyExpr :=
  (PolyExpr.add (PolyExpr.add (PolyExpr.mul (PolyExpr.const (qmk (-2) 1)) PolyExpr.var1) (PolyExpr.neg PolyExpr.var2)) (PolyExpr.neg (PolyExpr.pow PolyExpr.var2 3)))

def sosNegLie1 : SOSDecomp :=
  {
    d1 := (qmk 663699697638777460406622899694 862712738570186889601499563475)
    d2 := (qmk 4945835810070480315481253 2116139385518818362560000)
    alpha := (qmk (-490098612589476929890324) 706547972867211473640179)
    extraTerms := [
      ((qmk 1 1), (PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.mul (PolyExpr.const (qmk 4 13)) PolyExpr.var1) (PolyExpr.mul (PolyExpr.const (qmk (-195) 544)) PolyExpr.var2)) (PolyExpr.pow PolyExpr.var1 3)) (PolyExpr.mul (PolyExpr.const (qmk (-3) 8)) (PolyExpr.mul (PolyExpr.pow PolyExpr.var1 2) PolyExpr.var2))) (PolyExpr.mul (PolyExpr.const (qmk (-27) 16)) (PolyExpr.mul PolyExpr.var1 (PolyExpr.pow PolyExpr.var2 2)))) (PolyExpr.mul (PolyExpr.const (qmk 31 72)) (PolyExpr.pow PolyExpr.var2 3)))),
      ((qmk 111 64), (PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.mul (PolyExpr.const (qmk 1984 73593)) PolyExpr.var1) (PolyExpr.mul (PolyExpr.const (qmk (-7523) 83028)) PolyExpr.var2)) (PolyExpr.mul (PolyExpr.pow PolyExpr.var1 2) PolyExpr.var2)) (PolyExpr.mul (PolyExpr.const (qmk (-217) 1998)) (PolyExpr.mul PolyExpr.var1 (PolyExpr.pow PolyExpr.var2 2)))) (PolyExpr.mul (PolyExpr.const (qmk (-10931) 6327)) (PolyExpr.pow PolyExpr.var2 3)))),
      ((qmk 2447227 5466528), (PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.mul (PolyExpr.const (qmk (-406874892) 2704185835)) PolyExpr.var1) (PolyExpr.mul (PolyExpr.const (qmk 131974444809 630616136722)) PolyExpr.var2)) (PolyExpr.mul PolyExpr.var1 (PolyExpr.pow PolyExpr.var2 2))) (PolyExpr.mul (PolyExpr.const (qmk 2192754 2447227)) (PolyExpr.pow PolyExpr.var2 3)))),
      ((qmk 19917858350 71559364707), (PolyExpr.add (PolyExpr.add (PolyExpr.mul (PolyExpr.const (qmk (-1317176606241) 88036933907000)) PolyExpr.var1) (PolyExpr.mul (PolyExpr.const (qmk 8399350946080377 205302129871124000)) PolyExpr.var2)) (PolyExpr.pow PolyExpr.var2 3))),
      ((qmk 111 52), (PolyExpr.add (PolyExpr.add (PolyExpr.pow PolyExpr.var1 2) (PolyExpr.mul (PolyExpr.const (qmk (-1027) 2664)) (PolyExpr.mul PolyExpr.var1 PolyExpr.var2))) (PolyExpr.mul (PolyExpr.const (qmk (-624) 2035)) (PolyExpr.pow PolyExpr.var2 2)))),
      ((qmk 2027281 2813184), (PolyExpr.add (PolyExpr.mul PolyExpr.var1 PolyExpr.var2) (PolyExpr.mul (PolyExpr.const (qmk (-525695616) 537229465)) (PolyExpr.pow PolyExpr.var2 2)))),
      ((qmk 1093422435983269 137810102361800), (PolyExpr.pow PolyExpr.var2 2))
    ]
  }

def sosNegLie2 : SOSDecomp :=
  {
    d1 := (qmk 56181824844022855760710393 28431517575744910191143880)
    d2 := (qmk 1611764034906174047117 1101369091867677095358)
    alpha := (qmk 17868839920955863974719 16117640349061740471170)
    extraTerms := [
      ((qmk 1 1), (PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.mul (PolyExpr.const (qmk 16 45)) PolyExpr.var1) (PolyExpr.mul (PolyExpr.const (qmk (-24169) 30744)) PolyExpr.var2)) (PolyExpr.pow PolyExpr.var1 3)) (PolyExpr.mul (PolyExpr.const (qmk (-3) 8)) (PolyExpr.mul (PolyExpr.pow PolyExpr.var1 2) PolyExpr.var2))) (PolyExpr.mul (PolyExpr.const (qmk (-27) 16)) (PolyExpr.mul PolyExpr.var1 (PolyExpr.pow PolyExpr.var2 2)))) (PolyExpr.mul (PolyExpr.const (qmk 31 72)) (PolyExpr.pow PolyExpr.var2 3)))),
      ((qmk 111 64), (PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.mul (PolyExpr.const (qmk (-8192) 34965)) PolyExpr.var1) (PolyExpr.mul (PolyExpr.const (qmk (-1060427) 2701629)) PolyExpr.var2)) (PolyExpr.mul (PolyExpr.pow PolyExpr.var1 2) PolyExpr.var2)) (PolyExpr.mul (PolyExpr.const (qmk (-217) 1998)) (PolyExpr.mul PolyExpr.var1 (PolyExpr.pow PolyExpr.var2 2)))) (PolyExpr.mul (PolyExpr.const (qmk (-959) 555)) (PolyExpr.pow PolyExpr.var2 3)))),
      ((qmk 645269 1438560), (PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.mul (PolyExpr.const (qmk (-19532) 645269)) PolyExpr.var1) (PolyExpr.mul (PolyExpr.const (qmk 2953705830 5235067397)) PolyExpr.var2)) (PolyExpr.mul PolyExpr.var1 (PolyExpr.pow PolyExpr.var2 2))) (PolyExpr.mul (PolyExpr.const (qmk 576972 645269)) (PolyExpr.pow PolyExpr.var2 3)))),
      ((qmk 2901985877 10453357800), (PolyExpr.add (PolyExpr.add (PolyExpr.mul (PolyExpr.const (qmk 2189914844 20313901139)) PolyExpr.var1) (PolyExpr.mul (PolyExpr.const (qmk 128220010665760 729858154023131)) PolyExpr.var2)) (PolyExpr.pow PolyExpr.var2 3))),
      ((qmk 251 90), (PolyExpr.add (PolyExpr.add (PolyExpr.pow PolyExpr.var1 2) (PolyExpr.mul (PolyExpr.const (qmk 7965 15311)) (PolyExpr.mul PolyExpr.var1 PolyExpr.var2))) (PolyExpr.mul (PolyExpr.const (qmk (-11565) 16064)) (PolyExpr.pow PolyExpr.var2 2)))),
      ((qmk 29863870225 10221378624), (PolyExpr.add (PolyExpr.mul PolyExpr.var1 PolyExpr.var2) (PolyExpr.mul (PolyExpr.const (qmk 64248586659 59727740450)) (PolyExpr.pow PolyExpr.var2 2)))),
      ((qmk 12877347901473703 7583989571379200), (PolyExpr.pow PolyExpr.var2 2))
    ]
  }

theorem switched_thermal_actuator_switched_certificate_verified :
    VerifiedSwitchedLyapunov v f1_mode1 f2_mode1 f1_mode2 f2_mode2 sosV :=
  switched_lyapunov_certificate_sound sosNegLie1 sosNegLie2 (by rfl)

theorem switched_thermal_actuator_pos_def (x₁ x₂ : QRat) (hnz : NonZero2 x₁ x₂) :
    QRat.zero < v.eval x₁ x₂ :=
  switched_thermal_actuator_switched_certificate_verified.pos_def x₁ x₂ hnz

theorem switched_thermal_actuator_radially_coercive (x₁ x₂ : QRat) :
    sosV.coreExpr.eval x₁ x₂ ≤ v.eval x₁ x₂ :=
  switched_thermal_actuator_switched_certificate_verified.radially_coercive x₁ x₂

theorem switched_thermal_actuator_strict_lie_descent_all_modes
    (σ : SwitchMode) (x₁ x₂ : QRat) (hnz : NonZero2 x₁ x₂) :
    (PolyExpr.lieDeriv v (modeField1 f1_mode1 f1_mode2 σ)
      (modeField2 f2_mode1 f2_mode2 σ)).eval x₁ x₂ < QRat.zero :=
  switched_thermal_actuator_switched_certificate_verified.strict_lie_descent_all_modes σ x₁ x₂ hnz

end LyapunovLean4.Certificates.SwitchedThermalActuator
