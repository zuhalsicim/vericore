-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

/-!
# Dimensional Lattice Nullspaces and Buckingham Pi Gauge Invariance

## Physical Meaning
Physical laws cannot depend on human conventions for the meter, kilogram, second, or kelvin.
Under the International System of Units (SI), every physical quantity carries an integer
exponent vector across the 7 base dimensions `(L, M, T, I, Θ, N, J) : Fin 7 → Int`.
A monomial `Π = ∏_j q_j^(e_j)` is dimensionless if and only if its integer exponent vector `e`
lies in the exact integer nullspace of the `7 × k` dimensional matrix `D` (`D · e = 0`).
Whenever `D · e = 0`, rescaling the 7 base units by arbitrary factors leaves `Π` strictly
invariant, compressing high-dimensional parameter spaces onto lower-dimensional universal
similarity manifolds (`Fo`, `Bi`, `Ste`, `Co`).

## Why Synthetic Continuum Math Fails
Unchecked floating-point regression models and ad-hoc neural PDE surrogates routinely add or
nonlinearly combine dimensionally incompatible numbers (`x + t`, `exp(L)`), producing equations
whose predictions silently change when inputs are converted from SI meters/kelvin to
millimeters/millikelvin. Enforcing exact `Int`-lattice nullspace constraints at compile time
eliminates dimensional hallucinations before a single simulation tick executes.

## Constructive Proof Strategy
We formalize finite integer sums `finSum`, prove exact bilinearity and Fubini double-sum
commutation (`finSum_comm`) by structural induction, and prove `pi_group_log_invariant` and
exact multi-prime `ℚ₊` power-group invariance (`pi_group_rat_power_invariant`) for arbitrary
`k`-variable systems. Finally, we encode the 7×9 coupled thermo-phase-wave SI dimensional matrix
and prove by constructive kernel evaluation (`decide`) that the Fourier (`Fo`), Biot (`Bi`),
Stefan (`Ste`), and Courant (`Co`) exponent vectors lie in its exact integer nullspace.
-/

namespace Finitum.Scaling

/-- Exponent vector across the 7 SI base dimensions:
`0:L (m)`, `1:M (kg)`, `2:T (s)`, `3:I (A)`, `4:Θ (K)`, `5:N (mol)`, `6:J (cd)`. -/
abbrev DimVec := Fin 7 → Int

/-- A `7 × k` integer matrix whose entry `D d j` is the SI exponent of base dimension `d`
in physical variable `j`. -/
abbrev DimMatrix (k : Nat) := Fin 7 → Fin k → Int

/-- Exact finite sum `∑_{i=0}^{n-1} f(i)` over `Fin n → Int`. -/
def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Sum of an identically zero vector is zero. -/
theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

/-- Pointwise equality implies sum equality. -/
theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i : Fin n, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

/-- Additivity of finite integer sums. -/
theorem finSum_add (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih]
    omega

/-- Left scalar distributivity over finite integer sums. -/
theorem finSum_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih, Int.mul_add]

/-- Discrete Fubini theorem: finite double sums commute unconditionally. -/
theorem finSum_comm (m n : Nat) (F : Fin m → Fin n → Int) :
    finSum m (fun i => finSum n (fun j => F i j)) =
      finSum n (fun j => finSum m (fun i => F i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (finSum_zero n).symm
  | succ m ih =>
    simp only [finSum, ih, ← finSum_add]

/-- Net SI dimensional vector `D · e` of a monomial with integer exponents `e : Fin k → Int`. -/
def monomialDim {k : Nat} (D : DimMatrix k) (e : Fin k → Int) : DimVec :=
  fun d => finSum k (fun j => D d j * e j)

/-- A monomial exponent vector `e` is dimensionless iff it lies in the integer nullspace `D · e = 0`. -/
abbrev InDimNullspace {k : Nat} (D : DimMatrix k) (e : Fin k → Int) : Prop :=
  ∀ d : Fin 7, finSum k (fun j => D d j * e j) = 0

/-- Action of a 7-base-unit log-rescaling `u : Fin 7 → Int` on physical log-measurements `x`. -/
def rescaleLogVars {k : Nat} (D : DimMatrix k) (u : Fin 7 → Int) (x : Fin k → Int) : Fin k → Int :=
  fun j => x j + finSum 7 (fun d => u d * D d j)

/-- Evaluation of a monomial `∏_j q_j^(e_j)` in additive log-space `∑_j e_j x_j`. -/
def evalLogPi {k : Nat} (e : Fin k → Int) (x : Fin k → Int) : Int :=
  finSum k (fun j => e j * x j)

/-- **Buckingham Pi Gauge-Invariance Theorem** (log-scale representation):
If `e` lies in the integer nullspace of dimensional matrix `D` (`∀ d, ∑_j D d j * e j = 0`),
then `evalLogPi e` is strictly invariant under *every* base-unit rescaling `u : Fin 7 → Int`. -/
theorem pi_group_log_invariant
    {k : Nat} (D : DimMatrix k) (e : Fin k → Int) (hNull : InDimNullspace D e)
    (u : Fin 7 → Int) (x : Fin k → Int) :
    evalLogPi e (rescaleLogVars D u x) = evalLogPi e x := by
  unfold evalLogPi rescaleLogVars
  have hDist :
      finSum k (fun j => e j * (x j + finSum 7 (fun d => u d * D d j))) =
        finSum k (fun j => e j * x j) +
          finSum k (fun j => e j * finSum 7 (fun d => u d * D d j)) := by
    rw [← finSum_add]
    apply finSum_congr
    intro j
    exact Int.mul_add (e j) (x j) _
  rw [hDist]
  have hPush :
      finSum k (fun j => e j * finSum 7 (fun d => u d * D d j)) =
        finSum k (fun j => finSum 7 (fun d => u d * (D d j * e j))) := by
    apply finSum_congr
    intro j
    rw [← finSum_mul_left]
    apply finSum_congr
    intro d
    rw [← Int.mul_assoc, Int.mul_comm (e j) (u d), Int.mul_assoc, Int.mul_comm (e j) (D d j)]
  rw [hPush, finSum_comm]
  have hVanish :
      finSum 7 (fun d => finSum k (fun j => u d * (D d j * e j))) = 0 := by
    have hFactor :
        finSum 7 (fun d => finSum k (fun j => u d * (D d j * e j))) =
          finSum 7 (fun _ => 0) := by
      apply finSum_congr
      intro d
      rw [finSum_mul_left, hNull d, Int.mul_zero]
    rw [hFactor, finSum_zero]
  rw [hVanish, Int.add_zero]

/-- Exact positive rational number represented in prime-power exponent coordinates over the
first `P` primes (`ℚ₊` finitely generated subgroup `Fin P → Int`), avoiding floating-point
division or irrational roots. -/
abbrev RatPowerElem (P : Nat) := Fin P → Int

/-- Action of a positive rational SI unit change `U : Fin 7 → RatPowerElem P` on rational
physical measurements `Q : Fin k → RatPowerElem P`. -/
def rescaleRatPowerVars {P k : Nat} (D : DimMatrix k)
    (U : Fin 7 → RatPowerElem P) (Q : Fin k → RatPowerElem P) : Fin k → RatPowerElem P :=
  fun j p => Q j p + finSum 7 (fun d => U d p * D d j)

/-- Exact evaluation of monomial `∏_j Q_j^(e_j)` in the multiplicative rational power group. -/
def evalRatPowerPi {P k : Nat} (e : Fin k → Int) (Q : Fin k → RatPowerElem P) : RatPowerElem P :=
  fun p => finSum k (fun j => e j * Q j p)

/-- **Exact Multiplicative `ℚ₊` Power-Group Invariance Theorem**:
Any nullspace monomial `e` (`D · e = 0`) evaluates to the exact same rational number before
and after rescaling the 7 SI base units by arbitrary positive rationals `U`. -/
theorem pi_group_rat_power_invariant
    {P k : Nat} (D : DimMatrix k) (e : Fin k → Int) (hNull : InDimNullspace D e)
    (U : Fin 7 → RatPowerElem P) (Q : Fin k → RatPowerElem P) (p : Fin P) :
    evalRatPowerPi e (rescaleRatPowerVars D U Q) p = evalRatPowerPi e Q p :=
  pi_group_log_invariant D e hNull (fun d => U d p) (fun j => Q j p)

/-- Helper to convert an explicit 9-element integer array literal into `Fin 9 → Int`. -/
def vec9 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Int) : Fin 9 → Int
  | ⟨0, _⟩ => v0
  | ⟨1, _⟩ => v1
  | ⟨2, _⟩ => v2
  | ⟨3, _⟩ => v3
  | ⟨4, _⟩ => v4
  | ⟨5, _⟩ => v5
  | ⟨6, _⟩ => v6
  | ⟨7, _⟩ => v7
  | ⟨8, _⟩ => v8

/-- Exact `7 × 9` SI dimensional matrix for coupled heat conduction, Robin convection,
solidification phase change, and hyperbolic wave propagation across variables:
`0: α (m²·s⁻¹)`, `1: t (s)`, `2: Lc (m)`, `3: h (kg·s⁻³·K⁻¹)`, `4: κ (kg·m·s⁻³·K⁻¹)`,
`5: cp (m²·s⁻²·K⁻¹)`, `6: ΔT (K)`, `7: Lf (m²·s⁻²)`, `8: c (m·s⁻¹)`. -/
def heatWaveDimMatrix : DimMatrix 9
  | ⟨0, _⟩ => vec9   2    0   1    0    1    2   0    2    1  -- Length L (m)
  | ⟨1, _⟩ => vec9   0    0   0    1    1    0   0    0    0  -- Mass M (kg)
  | ⟨2, _⟩ => vec9 (-1)   1   0  (-3) (-3) (-2)  0  (-2) (-1) -- Time T (s)
  | ⟨3, _⟩ => vec9   0    0   0    0    0    0   0    0    0  -- Current I (A)
  | ⟨4, _⟩ => vec9   0    0   0  (-1) (-1) (-1)  1    0    0  -- Temperature Θ (K)
  | ⟨5, _⟩ => vec9   0    0   0    0    0    0   0    0    0  -- Amount N (mol)
  | ⟨6, _⟩ => vec9   0    0   0    0    0    0   0    0    0  -- Luminous J (cd)

/-- Fourier number `Fo = α · t / Lc²` exponent vector `[1, 1, -2, 0, 0, 0, 0, 0, 0]`. -/
def fourierExponents : Fin 9 → Int :=
  vec9 1 1 (-2) 0 0 0 0 0 0

/-- Biot number `Bi = h · Lc / κ` exponent vector `[0, 0, 1, 1, -1, 0, 0, 0, 0]`. -/
def biotExponents : Fin 9 → Int :=
  vec9 0 0 1 1 (-1) 0 0 0 0

/-- Stefan number `Ste = cp · ΔT / Lf` exponent vector `[0, 0, 0, 0, 0, 1, 1, -1, 0]`. -/
def stefanExponents : Fin 9 → Int :=
  vec9 0 0 0 0 0 1 1 (-1) 0

/-- Courant-Friedrichs-Lewy number `Co = c · t / Lc` exponent vector `[0, 1, -1, 0, 0, 0, 0, 0, 1]`. -/
def courantExponents : Fin 9 → Int :=
  vec9 0 1 (-1) 0 0 0 0 0 1

/-- **Fourier Nullspace Theorem**: `Fo = α · t · Lc⁻²` is strictly dimensionless in SI. -/
theorem fourier_in_nullspace : InDimNullspace heatWaveDimMatrix fourierExponents := by
  decide

/-- **Biot Nullspace Theorem**: `Bi = h · Lc · κ⁻¹` is strictly dimensionless in SI. -/
theorem biot_in_nullspace : InDimNullspace heatWaveDimMatrix biotExponents := by
  decide

/-- **Stefan Nullspace Theorem**: `Ste = cp · ΔT · Lf⁻¹` is strictly dimensionless in SI. -/
theorem stefan_in_nullspace : InDimNullspace heatWaveDimMatrix stefanExponents := by
  decide

/-- **Courant Nullspace Theorem**: `Co = c · t · Lc⁻¹` is strictly dimensionless in SI. -/
theorem courant_in_nullspace : InDimNullspace heatWaveDimMatrix courantExponents := by
  decide

/-- Combined certificate witness: all four canonical thermo-wave similarity groups lie in the
exact integer nullspace of `heatWaveDimMatrix` and are gauge-invariant under arbitrary unit shifts. -/
theorem all_canonical_pi_groups_dimensionless :
    InDimNullspace heatWaveDimMatrix fourierExponents ∧
    InDimNullspace heatWaveDimMatrix biotExponents ∧
    InDimNullspace heatWaveDimMatrix stefanExponents ∧
    InDimNullspace heatWaveDimMatrix courantExponents :=
  ⟨fourier_in_nullspace, biot_in_nullspace, stefan_in_nullspace, courant_in_nullspace⟩

end Finitum.Scaling
