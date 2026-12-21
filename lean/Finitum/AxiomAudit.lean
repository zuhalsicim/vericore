-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

import Finitum.Causality
import Finitum.Conservation
import Finitum.Landauer
import Finitum.Scaling
import Finitum.Precision
import Finitum.Operators
import Finitum.Epistemology

/-!
# Kernel-Level Constructive Axiom Audit

## Physical and Epistemic Meaning
A formal proof is only as trustworthy as the axioms at the leaves of its derivation tree.
Under Hilbert's classical program, non-constructive principles such as `Classical.choice` conjure
uncomputable witnesses without algorithms, while `sorryAx` silently admits unproved claims.
This module runs Lean's native kernel `#print axioms` collector inside compile-time `#guard_msgs`
assertions across every exported theorem in `Finitum.*`, guaranteeing at `lake build` time that:
1. **Zero custom `axiom` declarations** exist in the transitive dependency cone of any theorem.
2. **Zero theorems** depend on `sorryAx`.
3. **Zero theorems** depend on `Classical.choice`.

Every theorem uses at most Lean's constructive propositional/quotient extensionality
(`[propext, Quot.sound]`, `[propext]`, or `[]` for pure kernel reduction).
-/

namespace Finitum.AxiomAudit

/-- Finite enumeration of Lean kernel axioms tracked by the constructive audit. -/
inductive AuditedAxiom where
  | propext
  | quotSound
  | classicalChoice
  | sorryAx
  deriving Repr, DecidableEq

/-- Canonical Lean kernel identifier string for an `AuditedAxiom`. -/
def AuditedAxiom.asString : AuditedAxiom → String
  | .propext => "propext"
  | .quotSound => "Quot.sound"
  | .classicalChoice => "Classical.choice"
  | .sorryAx => "sorryAx"

/-- Compile-time verified metadata record for an exported theorem in `Finitum`. -/
structure TheoremCertificate where
  moduleName : String
  theoremName : String
  physicalMeaning : String
  axioms : List AuditedAxiom
  usesSorry : Bool
  usesClassicalChoice : Bool
  deriving Repr

/-- Helper constructor computing `usesSorry` and `usesClassicalChoice` from the audited axiom list. -/
def mkCert (moduleName theoremName physicalMeaning : String) (axioms : List AuditedAxiom) :
    TheoremCertificate :=
  { moduleName := moduleName
    theoremName := theoremName
    physicalMeaning := physicalMeaning
    axioms := axioms
    usesSorry := axioms.contains .sorryAx
    usesClassicalChoice := axioms.contains .classicalChoice }

/-- info: 'Finitum.Causality.finite_causal_light_cone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Causality.finite_causal_light_cone

/-- info: 'Finitum.Causality.finite_causal_light_cone_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Causality.finite_causal_light_cone_abs

/-- info: 'Finitum.Causality.outside_light_cone_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Causality.outside_light_cone_invariant

/-- info: 'Finitum.Causality.rule30_left_toggle' does not depend on any axioms -/
#guard_msgs in
#print axioms Finitum.Causality.rule30_left_toggle

/-- info: 'Finitum.Causality.rule30Step_isRadiusOneLocal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Causality.rule30Step_isRadiusOneLocal

/-- info: 'Finitum.Causality.rule30_quiet_ahead_of_front' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Causality.rule30_quiet_ahead_of_front

/-- info: 'Finitum.Causality.rule30_sharp_light_cone_edge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Causality.rule30_sharp_light_cone_edge

/-- info: 'Finitum.Conservation.rca_time_reversal_bijective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Conservation.rca_time_reversal_bijective

/-- info: 'Finitum.Conservation.stepInverse_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Conservation.stepInverse_step

/-- info: 'Finitum.Conservation.step_stepInverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Conservation.step_stepInverse

/-- info: 'Finitum.Conservation.step_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Conservation.step_injective

/-- info: 'Finitum.Conservation.iteratePhase_inverse_cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Conservation.iteratePhase_inverse_cancel

/-- info: 'Finitum.Conservation.hppBlock_involutive' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Finitum.Conservation.hppBlock_involutive

/-- info: 'Finitum.Conservation.hppBlock_conserves_popcount' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Finitum.Conservation.hppBlock_conserves_popcount

/-- info: 'Finitum.Conservation.hppBlock_conserves_momentum' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Finitum.Conservation.hppBlock_conserves_momentum

/-- info: 'Finitum.Conservation.hppGrid_conserves_popcount' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Finitum.Conservation.hppGrid_conserves_popcount

/-- info: 'Finitum.Conservation.hpp_all16_bijection_witness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Finitum.Conservation.hpp_all16_bijection_witness

/-- info: 'Finitum.Landauer.fin_succ_not_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Landauer.fin_succ_not_injective

/-- info: 'Finitum.Landauer.finite_compression_collision' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Landauer.finite_compression_collision

/-- info: 'Finitum.Landauer.bitvec_quantization_collision' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Landauer.bitvec_quantization_collision

/-- info: 'Finitum.Landauer.robin_thermodynamic_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Landauer.robin_thermodynamic_bounds

/-- info: 'Finitum.Landauer.robin_monotone_cooling' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Landauer.robin_monotone_cooling

/-- info: 'Finitum.Landauer.stencil3_maximum_principle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Landauer.stencil3_maximum_principle

/-- info: 'Finitum.Landauer.supercritical_cfl_violates_positivity' does not depend on any axioms -/
#guard_msgs in
#print axioms Finitum.Landauer.supercritical_cfl_violates_positivity

/-- info: 'Finitum.Scaling.pi_group_log_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Scaling.pi_group_log_invariant

/-- info: 'Finitum.Scaling.pi_group_rat_power_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Scaling.pi_group_rat_power_invariant

/-- info: 'Finitum.Scaling.fourier_in_nullspace' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Finitum.Scaling.fourier_in_nullspace

/-- info: 'Finitum.Scaling.biot_in_nullspace' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Finitum.Scaling.biot_in_nullspace

/-- info: 'Finitum.Scaling.stefan_in_nullspace' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Finitum.Scaling.stefan_in_nullspace

/-- info: 'Finitum.Scaling.courant_in_nullspace' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Finitum.Scaling.courant_in_nullspace

/-- info: 'Finitum.Scaling.all_canonical_pi_groups_dimensionless' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Finitum.Scaling.all_canonical_pi_groups_dimensionless

/-- info: 'Finitum.Precision.stagnation_deadzone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Precision.stagnation_deadzone

/-- info: 'Finitum.Precision.stagnation_deadzone_grid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Precision.stagnation_deadzone_grid

/-- info: 'Finitum.Precision.unshifted_freezes_forever' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Precision.unshifted_freezes_forever

/-- info: 'Finitum.Precision.earth_288K_fp32_stagnation_witness' does not depend on any axioms -/
#guard_msgs in
#print axioms Finitum.Precision.earth_288K_fp32_stagnation_witness

/-- info: 'Finitum.Precision.cmb_2_725K_stagnation_witness' does not depend on any axioms -/
#guard_msgs in
#print axioms Finitum.Precision.cmb_2_725K_stagnation_witness

/-- info: 'Finitum.Precision.shifted_perturbation_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Precision.shifted_perturbation_exact

/-- info: 'Finitum.Precision.shifted_recenter_lossless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Precision.shifted_recenter_lossless

/-- info: 'Finitum.Precision.defect_correction_contraction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Precision.defect_correction_contraction

/-- info: 'Finitum.Precision.defect_correction_reaches_exact_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Precision.defect_correction_reaches_exact_zero

/-- info: 'Finitum.Operators.evalGate_involutive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Operators.evalGate_involutive

/-- info: 'Finitum.Operators.disjointSupport_commute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Operators.disjointSupport_commute

/-- info: 'Finitum.Operators.evalCircuit_cancelAdjacent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Operators.evalCircuit_cancelAdjacent

/-- info: 'Finitum.Operators.length_cancelAdjacent_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Operators.length_cancelAdjacent_le

/-- info: 'Finitum.Operators.evalCircuit_optimize' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Operators.evalCircuit_optimize

/-- info: 'Finitum.Operators.optimize_length_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Operators.optimize_length_le

/-- info: 'Finitum.Operators.nonlocal_commutation_cancellation_witness' does not depend on any axioms -/
#guard_msgs in
#print axioms Finitum.Operators.nonlocal_commutation_cancellation_witness

/-- info: 'Finitum.Epistemology.tiny_sample_never_ships' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Finitum.Epistemology.tiny_sample_never_ships

/-- info: 'Finitum.Epistemology.zero_discordance_never_ships' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Epistemology.zero_discordance_never_ships

/-- info: 'Finitum.Epistemology.ship_antitone_in_lost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Epistemology.ship_antitone_in_lost

/-- info: 'Finitum.Epistemology.verdictRank_antitone_in_lost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Epistemology.verdictRank_antitone_in_lost

/-- info: 'Finitum.Epistemology.choose_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Epistemology.choose_symm

/-- info: 'Finitum.Epistemology.binom_tail_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Epistemology.binom_tail_symm

/-- info: 'Finitum.Epistemology.binom_total_eq_two_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Finitum.Epistemology.binom_total_eq_two_pow

/-- info: 'Finitum.Epistemology.epistemic_gate_concrete_witness' does not depend on any axioms -/
#guard_msgs in
#print axioms Finitum.Epistemology.epistemic_gate_concrete_witness

/-- Complete manifest of all 55 verified theorems across the 7 `Finitum` modules, paired with
their exact `#guard_msgs`-verified kernel axiom footprints. -/
def verifiedCertificates : List TheoremCertificate :=
  [ mkCert "Finitum.Causality" "finite_causal_light_cone"
      "Radius-1 local lattice updates at (x, t) depend solely on initial slice [x - t, x + t], forbidding superluminal signaling beyond c = 1."
      [.propext, .quotSound]
  , mkCert "Finitum.Causality" "finite_causal_light_cone_abs"
      "Metric ball formulation of the finite causal light-cone: agreement on |y - x| <= t implies identical state at (x, t)."
      [.propext, .quotSound]
  , mkCert "Finitum.Causality" "outside_light_cone_invariant"
      "Perturbations strictly outside the backward light cone (|p - x| > t) leave observable state at (x, t) strictly invariant."
      [.propext, .quotSound]
  , mkCert "Finitum.Causality" "rule30_left_toggle"
      "Flipping the left input bit (!l) unconditionally inverts Wolfram Rule 30 cell output for every (c, r) pair."
      []
  , mkCert "Finitum.Causality" "rule30Step_isRadiusOneLocal"
      "Synchronous 1D Wolfram Rule 30 evolution satisfies strict radius-1 spatial locality."
      [.propext, .quotSound]
  , mkCert "Finitum.Causality" "rule30_quiet_ahead_of_front"
      "Flipping origin x0 at t = 0 produces zero causal disturbance ahead of the front (y > x0 + t)."
      [.propext, .quotSound]
  , mkCert "Finitum.Causality" "rule30_sharp_light_cone_edge"
      "Flipping origin x0 at t = 0 deterministically flips site x0 + t at tick t on every background configuration, proving exact causal speed c = 1."
      [.propext, .quotSound]

  , mkCert "Finitum.Conservation" "rca_time_reversal_bijective"
      "Second-order reversible cellular automata satisfy timeReverse (step f (timeReverse (step f state))) = state with zero information loss."
      [.propext, .quotSound]
  , mkCert "Finitum.Conservation" "stepInverse_step"
      "Explicit inverse stepInverse f exactly cancels forward symplectic step f (left inverse)."
      [.propext, .quotSound]
  , mkCert "Finitum.Conservation" "step_stepInverse"
      "Forward symplectic step f exactly cancels stepInverse f (right inverse), establishing microscopic bijectivity."
      [.propext, .quotSound]
  , mkCert "Finitum.Conservation" "step_injective"
      "Discrete Liouville injectivity: distinct phase-space microstates never merge under second-order evolution."
      [.propext, .quotSound]
  , mkCert "Finitum.Conservation" "iteratePhase_inverse_cancel"
      "Arbitrary t-step forward reversible trajectories are inverted bit-for-bit by t inverse steps."
      [.propext, .quotSound]
  , mkCert "Finitum.Conservation" "hppBlock_involutive"
      "Toffoli-Margolus 2x2 HPP collision-streaming operator is an exact involution (hppBlock (hppBlock b) = b)."
      [.propext]
  , mkCert "Finitum.Conservation" "hppBlock_conserves_popcount"
      "Toffoli-Margolus 2x2 HPP block rule strictly conserves exact integer particle count across all 16 states."
      [.propext]
  , mkCert "Finitum.Conservation" "hppBlock_conserves_momentum"
      "Toffoli-Margolus 2x2 HPP block rule strictly conserves net 2D lattice momentum vector across collisions and streaming."
      [.propext]
  , mkCert "Finitum.Conservation" "hppGrid_conserves_popcount"
      "Global particle mass is strictly conserved across any finite partition of 2x2 Margolus-HPP blocks."
      [.propext]
  , mkCert "Finitum.Conservation" "hpp_all16_bijection_witness"
      "Exhaustive 16-microstate certificate verifying duplicate-free HPP permutation and conserved total particle sum 32."
      [.propext]

  , mkCert "Finitum.Landauer" "fin_succ_not_injective"
      "Constructive finite pigeonhole theorem: no map Fin (n + 1) -> Fin n is injective (proved via executable collision search without Classical.choice)."
      [.propext, .quotSound]
  , mkCert "Finitum.Landauer" "finite_compression_collision"
      "Constructive state compression theorem: every map Fin m -> Fin n with n < m exhibits an explicit 2-to-1 state collision."
      [.propext, .quotSound]
  , mkCert "Finitum.Landauer" "bitvec_quantization_collision"
      "Landauer bit-erasure theorem: quantizing b1-bit words down to b2 < b1 bits forces irreversible microstate collisions."
      [.propext, .quotSound]
  , mkCert "Finitum.Landauer" "robin_thermodynamic_bounds"
      "Discrete Maximum Principle for convex Robin cooling: min T_mould T_curr <= T_next <= max T_mould T_curr."
      [.propext, .quotSound]
  , mkCert "Finitum.Landauer" "robin_monotone_cooling"
      "Monotone cooling law: when T_mould <= T_curr under stable weights 0 <= p <= q, T_mould <= T_next <= T_curr."
      [.propext, .quotSound]
  , mkCert "Finitum.Landauer" "stencil3_maximum_principle"
      "3-point interior heat stencil with nonnegative conservative weights cannot create unphysical local extrema."
      [.propext, .quotSound]
  , mkCert "Finitum.Landauer" "supercritical_cfl_violates_positivity"
      "CFL violation witness: supercritical Fo = 1 > 1/2 drives a nonnegative [0, 100, 0] pulse to unphysical negative temperature -100."
      []

  , mkCert "Finitum.Scaling" "pi_group_log_invariant"
      "Buckingham Pi gauge invariance (log-scale): any exponent vector in the integer nullspace D * e = 0 is strictly invariant under SI unit rescaling."
      [.propext, .quotSound]
  , mkCert "Finitum.Scaling" "pi_group_rat_power_invariant"
      "Exact multiplicative Q+ power-group invariance of dimensionless Pi-monomials under positive rational unit transformations."
      [.propext, .quotSound]
  , mkCert "Finitum.Scaling" "fourier_in_nullspace"
      "Fourier number Fo = alpha * t / Lc^2 lies in the exact integer nullspace of the 7x9 SI dimensional matrix."
      [.propext]
  , mkCert "Finitum.Scaling" "biot_in_nullspace"
      "Biot number Bi = h * Lc / kappa lies in the exact integer nullspace of the 7x9 SI dimensional matrix."
      [.propext]
  , mkCert "Finitum.Scaling" "stefan_in_nullspace"
      "Stefan number Ste = cp * dT / Lf lies in the exact integer nullspace of the 7x9 SI dimensional matrix."
      [.propext]
  , mkCert "Finitum.Scaling" "courant_in_nullspace"
      "Courant number Co = c * t / Lc lies in the exact integer nullspace of the 7x9 SI dimensional matrix."
      [.propext]
  , mkCert "Finitum.Scaling" "all_canonical_pi_groups_dimensionless"
      "Unified certificate confirming Fo, Bi, Ste, and Co are simultaneously dimensionless across all 7 SI base units."
      [.propext]

  , mkCert "Finitum.Precision" "stagnation_deadzone"
      "Exact Stagnation Deadzone Theorem: whenever 2 * |delta| < step, roundStep step (k * step + delta) = k * step (100% perturbation erasure)."
      [.propext, .quotSound]
  , mkCert "Finitum.Precision" "stagnation_deadzone_grid"
      "Divisibility form of stagnation deadzone: any grid-aligned state B % step = 0 absorbs sub-half-ULP increments."
      [.propext, .quotSound]
  , mkCert "Finitum.Precision" "unshifted_freezes_forever"
      "Infinite-horizon stagnation: n repeated sub-half-ULP updates leave an unshifted state frozen at k * step for all n."
      [.propext, .quotSound]
  , mkCert "Finitum.Precision" "earth_288K_fp32_stagnation_witness"
      "Concrete 288 K IEEE-754 FP32 stagnation witness: 10 uK radiative heating added to 288 K (ulp_32 = 30.52 uK) rounds back to exact 288 K."
      []
  , mkCert "Finitum.Precision" "cmb_2_725K_stagnation_witness"
      "Concrete 2.725 K CMB stagnation witness: 18 uK primordial anisotropy on 1 mK grid and 100 nK SZ shift in FP32 suffer 100% erasure."
      []
  , mkCert "Finitum.Precision" "shifted_perturbation_exact"
      "Shifted perturbation (base, delta) splitting preserves arbitrary unit-scale increments without macroscopic deadzone."
      [.propext, .quotSound]
  , mkCert "Finitum.Precision" "shifted_recenter_lossless"
      "Periodic carry recentering from fine delta into coarse base conserves base + delta identically."
      [.propext, .quotSound]
  , mkCert "Finitum.Precision" "defect_correction_contraction"
      "Iterative defect-correction contraction: |r_{k+1}| * q <= |r_k| * p (0 <= p < q) implies |r_k| * q^k <= |r_0| * p^k."
      [.propext, .quotSound]
  , mkCert "Finitum.Precision" "defect_correction_reaches_exact_zero"
      "Mixed-precision defect correction reaches exact integer zero residual r_k = 0 once |r_0| * p^k < q^k."
      [.propext, .quotSound]

  , mkCert "Finitum.Operators" "evalGate_involutive"
      "Every reversible gate primitive (NOT, PHASE, CNOT, SWAP) is strictly involutive: evalGate g (evalGate g s) = s."
      [.propext, .quotSound]
  , mkCert "Finitum.Operators" "disjointSupport_commute"
      "Gates acting on disjoint wire supports strictly commute: evalGate g1 (evalGate g2 s) = evalGate g2 (evalGate g1 s)."
      [.propext, .quotSound]
  , mkCert "Finitum.Operators" "evalCircuit_cancelAdjacent"
      "Linear-time adjacent peephole cancellation preserves exact circuit state-transition semantics."
      [.propext, .quotSound]
  , mkCert "Finitum.Operators" "length_cancelAdjacent_le"
      "Adjacent peephole cancellation never increases gate count ((cancelAdjacent c).length <= c.length)."
      [.propext, .quotSound]
  , mkCert "Finitum.Operators" "evalCircuit_optimize"
      "Commutation-and-cancellation circuit optimizer preserves exact operator semantics (evalCircuit (optimize c) = evalCircuit c)."
      [.propext, .quotSound]
  , mkCert "Finitum.Operators" "optimize_length_le"
      "Commutation-and-cancellation circuit optimizer never increases gate count ((optimize c).length <= c.length)."
      [.propext, .quotSound]
  , mkCert "Finitum.Operators" "nonlocal_commutation_cancellation_witness"
      "Concrete 4-wire optimizer witness commuting spacelike gates to annihilate nested inverse pairs (5 gates -> 1 gate)."
      []

  , mkCert "Finitum.Epistemology" "tiny_sample_never_ships"
      "Tiny-sample epistemic gate guard: total < minSamples guarantees gateVerdict != .ship."
      [.propext]
  , mkCert "Finitum.Epistemology" "zero_discordance_never_ships"
      "Zero discordant evidence (lost = 0, gained = 0) never ships under any gating policy."
      [.propext, .quotSound]
  , mkCert "Finitum.Epistemology" "ship_antitone_in_lost"
      "Monotonicity in losses: if lost2 ships and lost1 <= lost2, then lost1 also ships."
      [.propext, .quotSound]
  , mkCert "Finitum.Epistemology" "verdictRank_antitone_in_lost"
      "Global 3-level decision monotonicity: increasing discordant losses never increases verdictRank."
      [.propext, .quotSound]
  , mkCert "Finitum.Epistemology" "choose_symm"
      "Exact Pascal binomial symmetry: choose n k = choose n (n - k) for all k <= n."
      [.propext, .quotSound]
  , mkCert "Finitum.Epistemology" "binom_tail_symm"
      "Exact two-sided McNemar binomial tail symmetry between lower and upper cumulative tails."
      [.propext, .quotSound]
  , mkCert "Finitum.Epistemology" "binom_total_eq_two_pow"
      "Exact total binomial row weight sum_{j=0}^n choose n j = 2^n for division-free rational p-values."
      [.propext, .quotSound]
  , mkCert "Finitum.Epistemology" "epistemic_gate_concrete_witness"
      "Concrete finite-sample witness verifying 0/8 tiny-sample hold, 2/18 N=100 ship, and choose 20 6 = choose 20 14 = 38760."
      []
  ]

/-- Number of `#guard_msgs`-audited constructive theorems in `verifiedCertificates`. -/
def totalAuditedFinitumConstants : Nat :=
  verifiedCertificates.length

/-- Decidable meta-certificate confirming all 55 exported theorems are 100% free of `sorryAx`
and `Classical.choice`. -/
theorem all_exported_certificates_constructive :
    verifiedCertificates.length = 55 ∧
    verifiedCertificates.all (fun c => !c.usesSorry && !c.usesClassicalChoice) = true :=
  ⟨rfl, rfl⟩

/-- info: 'Finitum.AxiomAudit.all_exported_certificates_constructive' does not depend on any axioms -/
#guard_msgs in
#print axioms all_exported_certificates_constructive

end Finitum.AxiomAudit
