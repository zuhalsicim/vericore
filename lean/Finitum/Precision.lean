-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

/-!
# Finite-Grid Precision Deadzones, Shifted Perturbations, and Defect Contraction

## Physical Meaning
Digital computers do not inhabit Dedekind's continuum `ℝ`; they inhabit finite dyadic or
scaled-integer lattices with local spacing `step = ulp(B)`. Whenever a large background state
`B = k · step` (such as Earth's `288 K` mean surface temperature or the `2.725 K` Cosmic
Microwave Background) receives a physical increment `delta` smaller than half a grid spacing
(`2 · |delta| < step`), IEEE-754 round-to-nearest-even (`roundStep`) maps `B + delta` straight
back to `B`, erasing 100% of the physical forcing on *every* timestep regardless of how many
billions of ticks elapse. Splitting state into `(base, delta)` ("shifted perturbation" /
reference-frame splitting) restores exact unit-tick sensitivity, while mixed-precision iterative
defect correction contracts outer integer-scaled residuals geometrically `|r_k| · q^k ≤ |r_0| · p^k`
down to exact grid zero.

## Why Synthetic Continuum Math Fails
Real analysis assumes translation invariance of addition: `(B + δ) - B = δ` for all `B, δ ∈ ℝ`.
In IEEE-754 floating-point arithmetic, addition is non-associative and non-translation-invariant;
convergence proofs of continuum PDE time-steppers (`Δt → 0`) actively *cause* total stagnation
on finite hardware once `|F(u) · Δt| < (1/2) ulp(u)`.

## Constructive Proof Strategy
We formalize exact IEEE-style round-to-nearest-ties-to-even (`roundStep`) over `Int` using
Euclidean quotient and remainder, prove the Exact Stagnation Deadzone Theorem for all positive
grid steps and negative/positive sub-half-ULP increments, verify concrete `288 K` and `2.725 K`
stagnation witnesses by `decide`, prove lossless shifted-state accumulation and recentering,
and prove geometric residual contraction by induction on iteration count `k : Nat`.
-/

namespace Finitum.Precision

/-- Integer magnitude `|z|`. -/
def absInt (z : Int) : Int :=
  if z < 0 then -z else z

/-- Nonnegativity of `absInt`. -/
theorem absInt_nonneg (z : Int) : 0 ≤ absInt z := by
  unfold absInt
  cases Decidable.em (z < 0) with
  | inl h => simp [h]; omega
  | inr h => simp [h]; omega

/-- `absInt z = 0` forces `z = 0`. -/
theorem eq_zero_of_absInt_eq_zero {z : Int} (h : absInt z = 0) : z = 0 := by
  unfold absInt at h
  cases Decidable.em (z < 0) with
  | inl hNeg => simp [hNeg] at h; omega
  | inr hNonneg => simp [hNonneg] at h; omega

/-- Exact round-to-nearest-ties-to-even onto integer multiples of `step > 0`. -/
def roundStep (step : Int) (x : Int) : Int :=
  let q := x / step
  let r := x % step
  if 2 * r < step then
    q * step
  else if step < 2 * r then
    (q + 1) * step
  else if q % 2 = 0 then
    q * step
  else
    (q + 1) * step

/-- Uniqueness of Euclidean quotient and remainder when `x = r + q * step` with `0 ≤ r < step`. -/
theorem ediv_emod_decomp (step q r : Int) (hR0 : 0 ≤ r) (hRLt : r < step) :
    (r + q * step) / step = q ∧ (r + q * step) % step = r := by
  have hNe : step ≠ 0 := by omega
  constructor
  · rw [Int.add_mul_ediv_right r q hNe, Int.ediv_eq_zero_of_lt hR0 hRLt, Int.zero_add]
  · rw [Int.add_mul_emod_self_right r q step, Int.emod_eq_of_lt hR0 hRLt]

/-- **Exact Stagnation Deadzone Theorem** (grid-multiple form):
If `0 < step`, `B = k * step`, and `2 * |delta| < step`, then `roundStep step (k * step + delta)`
returns `k * step` identically, erasing 100% of `delta`. -/
theorem stagnation_deadzone
    (step k delta : Int) (hStep : 0 < step) (hSmall : 2 * absInt delta < step) :
    roundStep step (k * step + delta) = k * step := by
  have _ := hStep
  unfold absInt at hSmall
  cases Decidable.em (delta < 0) with
  | inl hNeg =>
    simp only [hNeg, ↓reduceIte] at hSmall
    have hRewrite : k * step + delta = (step + delta) + (k - 1) * step := by
      rw [Int.sub_mul, Int.one_mul]
      omega
    have hDecomp := ediv_emod_decomp step (k - 1) (step + delta) (by omega) (by omega)
    rw [hRewrite]
    unfold roundStep
    rw [hDecomp.1, hDecomp.2]
    have hNotLt : ¬ (2 * (step + delta) < step) := by omega
    have hGt : step < 2 * (step + delta) := by omega
    simp [hNotLt, hGt]
  | inr hNonneg =>
    simp only [hNonneg, ↓reduceIte] at hSmall
    have hRewrite : k * step + delta = delta + k * step := Int.add_comm _ _
    have hDecomp := ediv_emod_decomp step k delta (by omega) (by omega)
    rw [hRewrite]
    unfold roundStep
    rw [hDecomp.1, hDecomp.2]
    have hLt : 2 * delta < step := by omega
    simp [hLt]

/-- **Exact Stagnation Deadzone Theorem** (divisibility form `B % step = 0`):
Any grid-aligned state `B` absorbs every perturbation satisfying `2 * |delta| < step`. -/
theorem stagnation_deadzone_grid
    (step B delta : Int) (hStep : 0 < step) (hAligned : B % step = 0)
    (hSmall : 2 * absInt delta < step) :
    roundStep step (B + delta) = B := by
  have hDivMod := Int.mul_ediv_add_emod B step
  rw [hAligned, Int.add_zero, Int.mul_comm] at hDivMod
  have hEqB : B = (B / step) * step := hDivMod.symm
  have hRes := stagnation_deadzone step (B / step) delta hStep hSmall
  rw [← hEqB] at hRes
  exact hRes

/-- Unit-step rounding `roundStep 1 x = x` is completely lossless on `Int`. -/
theorem roundStep_one (x : Int) : roundStep 1 x = x := by
  have h := stagnation_deadzone 1 x 0 (by decide) (by decide)
  simp only [Int.mul_one, Int.add_zero] at h
  exact h

/-- Iterated unshifted rounding `T_{n+1} = roundStep step (T_n + delta)`. -/
def iterateUnshifted (step delta : Int) : Nat → Int → Int
  | 0, T => T
  | n + 1, T => iterateUnshifted step delta n (roundStep step (T + delta))

/-- **Infinite-Horizon Stagnation Theorem**:
Under `2 * |delta| < step`, even after arbitrarily many (`n : Nat`) timesteps of nonzero forcing
`delta`, an unshifted integrator stays frozen at `k * step` forever. -/
theorem unshifted_freezes_forever
    (step k delta : Int) (hStep : 0 < step) (hSmall : 2 * absInt delta < step) (n : Nat) :
    iterateUnshifted step delta n (k * step) = k * step := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterateUnshifted, stagnation_deadzone step k delta hStep hSmall, ih]

/-- **Concrete Witness 1 (`B = 288 K` Earth Surface FP32 Stagnation)**:
In units of `2⁻³⁰ K` (`≈ 0.93 nK`), `B = 288 K = 288 * 2^30` lies in IEEE-754 binary32 binade
`[256, 512)` where `ulp₃₂(288) = 2⁻¹⁵ K = 32768` ticks (`≈ 30.52 μK`). A radiative forcing step
of `10 μK` (`10737` ticks, `< 15.26 μK`) is 100% erased by `roundStep`. -/
theorem earth_288K_fp32_stagnation_witness :
    roundStep (2 ^ 15) (288 * (2 ^ 30) + 10737) = 288 * (2 ^ 30) := by
  decide

/-- **Concrete Witness 2 (`B = 2.725 K` CMB Stagnation)**:
(a) On a `1 mK` (`1000 μK`) sensor/lookup grid around `B = 2.725 K = 2725000 μK`, a primordial
CMB temperature anisotropy of `18 μK` is 100% erased (`roundStep 1000 (2725000 + 18) = 2725000`).
(b) In IEEE-754 binary32 (`2⁻³⁰ K` ticks, binade `[2, 4)` where `ulp₃₂ = 2⁻²² K = 256` ticks
`≈ 238.4 nK`) around `float32(2.725 K) = 11429478 * 256`, a `100 nK` (`107` ticks) Sunyaev-Zel'dovich
fluctuation is 100% erased. -/
theorem cmb_2_725K_stagnation_witness :
    roundStep 1000 (2725000 + 18) = 2725000 ∧
    roundStep 256 (11429478 * 256 + 107) = 11429478 * 256 := by
  decide

/-- Two-component shifted state `(base, delta)` separating macroscopic reference `base` from
fine-scale perturbation `delta`. -/
structure ShiftedState where
  base : Int
  delta : Int
  deriving DecidableEq, Repr

/-- Exact physical value `base + delta` represented by a `ShiftedState`. -/
def ShiftedState.total (s : ShiftedState) : Int :=
  s.base + s.delta

/-- Accumulate a unit-scale perturbation `inc` directly into the fine register `delta`. -/
def ShiftedState.perturb (s : ShiftedState) (inc : Int) : ShiftedState :=
  { s with delta := roundStep 1 (s.delta + inc) }

/-- Periodically transfer coarse grid multiples from `delta` into `base` without losing remainder. -/
def ShiftedState.recenter (step : Int) (s : ShiftedState) : ShiftedState :=
  let carry := roundStep step s.delta
  { base := s.base + carry, delta := s.delta - carry }

/-- **Shifted Perturbation Exactness Theorem**:
Storing `(base, delta)` separately preserves arbitrary unit-scale increments `inc` exactly,
completely eliminating the macroscopic `base` deadzone. -/
theorem shifted_perturbation_exact (s : ShiftedState) (inc : Int) :
    (s.perturb inc).delta = s.delta + inc ∧
    (s.perturb inc).total = s.total + inc := by
  rcases s with ⟨base, delta⟩
  dsimp only [ShiftedState.perturb, ShiftedState.total]
  rw [roundStep_one]
  exact ⟨rfl, (Int.add_assoc base delta inc).symm⟩

/-- **Lossless Carry-Recentering Theorem**:
Transferring `roundStep step s.delta` from `delta` to `base` preserves `s.total` identically. -/
theorem shifted_recenter_lossless (step : Int) (s : ShiftedState) :
    (s.recenter step).total = s.total := by
  rcases s with ⟨base, delta⟩
  dsimp only [ShiftedState.recenter, ShiftedState.total]
  omega

/-- `n`-step shifted perturbation evolution starting from `(B, 0)`. -/
def iterateShifted (inc : Int) : Nat → ShiftedState → ShiftedState
  | 0, s => s
  | n + 1, s => iterateShifted inc n (s.perturb inc)

/-- Exact linear accumulation of `n` perturbation steps in `ShiftedState`. -/
theorem iterateShifted_total (inc : Int) (n : Nat) (s : ShiftedState) :
    (iterateShifted inc n s).total = s.total + (n : Int) * inc := by
  induction n generalizing s with
  | zero => simp [iterateShifted]
  | succ n ih =>
    simp only [iterateShifted, ih (s.perturb inc), (shifted_perturbation_exact s inc).2]
    have hExpand : ((n + 1 : Nat) : Int) * inc = (n : Int) * inc + inc := by
      rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
    rw [hExpand]
    omega

/-- Nonnegativity of integer powers `0 ≤ q ^ k` when `0 ≤ q`. -/
theorem int_pow_nonneg {q : Int} (hq : 0 ≤ q) (k : Nat) : 0 ≤ q ^ k := by
  induction k with
  | zero => simp [Int.pow_zero]
  | succ k ih =>
    rw [Int.pow_succ]
    exact Int.mul_nonneg ih hq

/-- Strict positivity of integer powers `0 < q ^ k` when `0 < q`. -/
theorem int_pow_pos {q : Int} (hq : 0 < q) (k : Nat) : 0 < q ^ k := by
  induction k with
  | zero => simp [Int.pow_zero]
  | succ k ih =>
    rw [Int.pow_succ]
    exact Int.mul_pos ih hq

/-- **Iterative Defect-Correction Contraction Theorem**:
If each outer residual / inner low-precision solve sweep contracts integer-scaled residual
magnitude according to `|r_{k+1}| * q ≤ |r_k| * p` with `0 ≤ p < q`, then after `k` sweeps:
`|r_k| * q^k ≤ |r_0| * p^k`. -/
theorem defect_correction_contraction
    (r : Nat → Int) (p q : Int) (hp : 0 ≤ p) (hpq : p < q)
    (hStep : ∀ k : Nat, absInt (r (k + 1)) * q ≤ absInt (r k) * p)
    (k : Nat) :
    absInt (r k) * (q ^ k) ≤ absInt (r 0) * (p ^ k) := by
  have hq0 : 0 ≤ q := by omega
  induction k with
  | zero =>
    simp only [Int.pow_zero, Int.mul_one]
    exact Int.le_refl _
  | succ k ih =>
    have hqk : 0 ≤ q ^ k := int_pow_nonneg hq0 k
    have h1 : (absInt (r (k + 1)) * q) * (q ^ k) ≤ (absInt (r k) * p) * (q ^ k) :=
      Int.mul_le_mul_of_nonneg_right (hStep k) hqk
    have h2 : (absInt (r k) * (q ^ k)) * p ≤ (absInt (r 0) * (p ^ k)) * p :=
      Int.mul_le_mul_of_nonneg_right ih hp
    have hLhs : absInt (r (k + 1)) * (q ^ (k + 1)) = (absInt (r (k + 1)) * q) * (q ^ k) := by
      rw [Int.pow_succ, Int.mul_comm (q ^ k) q, ← Int.mul_assoc]
    have hMid : (absInt (r k) * p) * (q ^ k) = (absInt (r k) * (q ^ k)) * p := by
      rw [Int.mul_assoc, Int.mul_comm p (q ^ k), ← Int.mul_assoc]
    have hRhs : (absInt (r 0) * (p ^ k)) * p = absInt (r 0) * (p ^ (k + 1)) := by
      rw [Int.pow_succ, Int.mul_assoc]
    rw [hLhs]
    rw [hMid] at h1
    rw [hRhs] at h2
    exact Int.le_trans h1 h2

/-- **Finite-Step Exact Convergence Corollary**:
Because grid residuals `r k` are discrete integers, as soon as `|r_0| * p^k < q^k`,
defect correction attains the *exact* zero residual `r k = 0`. -/
theorem defect_correction_reaches_exact_zero
    (r : Nat → Int) (p q : Int) (hp : 0 ≤ p) (hpq : p < q)
    (hStep : ∀ k : Nat, absInt (r (k + 1)) * q ≤ absInt (r k) * p)
    (k : Nat) (hThresh : absInt (r 0) * (p ^ k) < q ^ k) :
    r k = 0 := by
  have hContract := defect_correction_contraction r p q hp hpq hStep k
  have hStrict : absInt (r k) * (q ^ k) < 1 * (q ^ k) := by
    rw [Int.one_mul]
    omega
  have hqPos : 0 < q ^ k := int_pow_pos (by omega) k
  have hNonneg : 0 ≤ absInt (r k) := absInt_nonneg (r k)
  have hZeroAbs : absInt (r k) = 0 := by
    cases Decidable.em (1 ≤ absInt (r k)) with
    | inl hPos =>
      have hGe : 1 * (q ^ k) ≤ absInt (r k) * (q ^ k) :=
        Int.mul_le_mul_of_nonneg_right hPos (by omega)
      omega
    | inr hNotPos =>
      omega
  exact eq_zero_of_absInt_eq_zero hZeroAbs

end Finitum.Precision
