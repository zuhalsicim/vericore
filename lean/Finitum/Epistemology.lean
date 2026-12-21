-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

/-!
# Exact Finite-Sample Epistemology and Constructive Combinatorial Gating

## Physical Meaning
Scientific and engineering claims rest on finite experimental trials `(lost, gained, total : Nat)`.
When comparing a candidate physical model or numerical solver against a baseline on paired
benchmarks (McNemar's discordant-pair design), finitary epistemology enforces three strict
structural invariants:
1. **Minimum Sample Sufficiency**: when `total < minSamples`, evidence is insufficient and the
   gate can never declare `.ship`.
2. **Zero-Discordance Humility**: `0` losses vs `0` gains carries zero directional information
   and never ships.
3. **Strict Loss Monotonicity**: observing *more* regressions (`lost1 ≤ lost2`) can never improve
   a candidate's epistemic standing (`verdictRank` is unconditionally antitone in `lost`).
Exact null-hypothesis tail weights are evaluated over integer binomial coefficients `choose n k`
scaled by `2^n`, eliminating IEEE-754 underflow at large `n` and Wald-interval collapse at `0`.

## Why Synthetic Continuum Math Fails
Central-limit normal approximations (`p̂ ± z · √(p̂(1 - p̂)/n)`) divide by `n` in `ℝ` and produce
degenerate zero-width confidence intervals `[0, 0]` when `lost = 0`, falsely certifying tiny
samples (`n = 2`) with "infinite" `z`-scores while silently underflowing exact tail probabilities
below `2⁻¹⁰²² ≈ 2.2 × 10⁻³⁰⁸` in binary64.

## Constructive Proof Strategy
We formalize `gateVerdict` using pure cross-multiplied `Nat` comparisons (`lost * ratioNum ≤ gained * ratioDen`),
prove `tiny_sample_never_ships`, `zero_discordance_never_ships`, `ship_antitone_in_lost`, and
full 3-level `verdictRank_antitone_in_lost` constructively. We then define exact Pascal binomial
coefficients `choose : Nat → Nat → Nat` and prove `choose_symm` (`choose n k = choose n (n - k)`),
exact tail symmetry, and `∑_{k=0}^n choose n k = 2^n` by structural induction.
-/

namespace Finitum.Epistemology

/-- Three-valued finitary deployment decision for paired experimental evaluation. -/
inductive GateVerdict where
  | reject
  | inconclusive
  | ship
  deriving DecidableEq, Repr

/-- Ordinal epistemic rank (`reject = 0 < inconclusive = 1 < ship = 2`). -/
def verdictRank : GateVerdict → Nat
  | .reject => 0
  | .inconclusive => 1
  | .ship => 2

/-- Integer-parameterized gating policy avoiding floating-point thresholds:
requires `total ≥ minSamples`, `gained ≥ minWins`, `gained > lost`, and
`lost * ratioNum ≤ gained * ratioDen`. -/
structure GateConfig where
  minSamples : Nat
  minWins : Nat
  ratioNum : Nat
  ratioDen : Nat
  deriving DecidableEq, Repr

/-- Exact finite-sample paired discordant evaluator. -/
def gateVerdict (cfg : GateConfig) (lost gained total : Nat) : GateVerdict :=
  if total < cfg.minSamples then
    .inconclusive
  else if cfg.minWins ≤ gained && lost < gained && lost * cfg.ratioNum ≤ gained * cfg.ratioDen then
    .ship
  else if gained < lost then
    .reject
  else
    .inconclusive

/-- **Tiny-Sample Insufficiency Theorem**:
Whenever `total < cfg.minSamples`, `gateVerdict` refuses to ship (`gateVerdict ≠ .ship`). -/
theorem tiny_sample_never_ships
    (cfg : GateConfig) (lost gained total : Nat) (hSmall : total < cfg.minSamples) :
    gateVerdict cfg lost gained total ≠ .ship := by
  unfold gateVerdict
  simp [hSmall]

/-- **Zero-Discordance Epistemic Humility Theorem**:
Zero wins and zero losses (`lost = 0, gained = 0`) never ships under *any* configuration `cfg`. -/
theorem zero_discordance_never_ships (cfg : GateConfig) (total : Nat) :
    gateVerdict cfg 0 0 total ≠ .ship := by
  unfold gateVerdict
  rcases Decidable.em (total < cfg.minSamples) with hSmall | hSmall
  · simp [hSmall]
  · simp [hSmall]

/-- Necessary and sufficient conditions for `gateVerdict` to return `.ship`. -/
theorem gateVerdict_eq_ship_iff (cfg : GateConfig) (lost gained total : Nat) :
    gateVerdict cfg lost gained total = .ship ↔
      ¬ (total < cfg.minSamples) ∧
      cfg.minWins ≤ gained ∧
      lost < gained ∧
      lost * cfg.ratioNum ≤ gained * cfg.ratioDen := by
  unfold gateVerdict
  rcases Decidable.em (total < cfg.minSamples) with hSmall | hSmall
  · simp [hSmall]
  · simp only [hSmall, ↓reduceIte, not_false_eq_true, true_and]
    rcases Decidable.em ((decide (cfg.minWins ≤ gained) && decide (lost < gained) &&
        decide (lost * cfg.ratioNum ≤ gained * cfg.ratioDen)) = true) with hShip | hShip
    · simp only [hShip, ↓reduceIte, true_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hShip
      exact ⟨hShip.1.1, hShip.1.2, hShip.2⟩
    · simp only [hShip, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro hEq
        rcases Decidable.em (gained < lost) with hRej | hRej <;> simp [hRej] at hEq
      · rintro ⟨hW, hLt, hRat⟩
        exfalso
        apply hShip
        simp [hW, hLt, hRat]

/-- **Ship Monotonicity in Losses**:
If a candidate ships with `lost2` discordant regressions, it also ships with any smaller
regression count `lost1 ≤ lost2` (holding `gained` and `total` fixed). -/
theorem ship_antitone_in_lost
    (cfg : GateConfig) {lost1 lost2 gained total : Nat}
    (hLe : lost1 ≤ lost2)
    (hShip2 : gateVerdict cfg lost2 gained total = .ship) :
    gateVerdict cfg lost1 gained total = .ship := by
  rcases (gateVerdict_eq_ship_iff cfg lost2 gained total).mp hShip2 with
    ⟨hTot, hWins, hLt2, hRat2⟩
  apply (gateVerdict_eq_ship_iff cfg lost1 gained total).mpr
  refine ⟨hTot, hWins, by omega, ?_⟩
  exact Nat.le_trans (Nat.mul_le_mul_right cfg.ratioNum hLe) hRat2

/-- **Global 3-Level Verdict Monotonicity in Losses**:
Increasing discordant losses `lost1 ≤ lost2` can only lower or preserve `verdictRank`
(`ship → inconclusive → reject`), never promote a weaker verdict to a stronger one. -/
theorem verdictRank_antitone_in_lost
    (cfg : GateConfig) {lost1 lost2 gained total : Nat} (hLe : lost1 ≤ lost2) :
    verdictRank (gateVerdict cfg lost2 gained total) ≤
      verdictRank (gateVerdict cfg lost1 gained total) := by
  cases hV2 : gateVerdict cfg lost2 gained total with
  | reject =>
    exact Nat.zero_le _
  | ship =>
    have hV1 : gateVerdict cfg lost1 gained total = .ship :=
      ship_antitone_in_lost cfg hLe hV2
    rw [hV1]
    exact Nat.le_refl _
  | inconclusive =>
    cases hV1 : gateVerdict cfg lost1 gained total with
    | ship => decide
    | inconclusive => decide
    | reject =>
      unfold gateVerdict at hV1 hV2
      rcases Decidable.em (total < cfg.minSamples) with hSmall | hSmall
      · simp [hSmall] at hV1
      · simp only [hSmall, ↓reduceIte] at hV1 hV2
        rcases Decidable.em ((decide (cfg.minWins ≤ gained) && decide (lost1 < gained) &&
            decide (lost1 * cfg.ratioNum ≤ gained * cfg.ratioDen)) = true) with hS1 | hS1
        · simp [hS1] at hV1
        · simp only [hS1, Bool.false_eq_true, ↓reduceIte] at hV1
          rcases Decidable.em (gained < lost1) with hGt1 | hGt1
          · have hGt2 : gained < lost2 := by omega
            have hNotLt2 : ¬ (lost2 < gained) := by omega
            simp [hNotLt2, hGt2] at hV2
          · simp [hGt1] at hV1

/-- Exact binomial coefficient `C(n, k)` defined via Pascal's finitary recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- `C(n, 0) = 1` for all `n`. -/
theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

/-- `C(n, k) = 0` whenever `n < k`. -/
theorem choose_eq_zero_of_lt {n k : Nat} (hLt : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [choose]
      rw [ih (by omega), ih (by omega)]

/-- `C(n, n) = 1` for all `n`. -/
theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose, ih, choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.add_zero]

/-- **Exact Binomial Symmetry Theorem** (`C(n, k) = C(n, n - k)` for `k ≤ n`):
Swapping successes and failures in a finite Bernoulli/McNemar trial preserves exact
combinatorial multiplicity. -/
theorem choose_symm (n k : Nat) (hk : k ≤ n) :
    choose n k = choose n (n - k) := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ n ih =>
    cases k with
    | zero =>
      simp [choose_zero_right, choose_self]
    | succ k =>
      rcases Decidable.em (k + 1 = n + 1) with hEq | hEq
      · have hkEq : k = n := by omega
        subst hkEq
        simp [choose_self, choose_zero_right]
      · have hkLe : k + 1 ≤ n := by omega
        have hSubSucc : (n + 1) - (k + 1) = (n - (k + 1)) + 1 := by omega
        have hSubK : n - k = (n - (k + 1)) + 1 := by omega
        simp only [choose]
        rw [ih k (by omega), ih (k + 1) hkLe, hSubSucc, choose, ← hSubK]
        exact Nat.add_comm _ _

/-- Cumulative lower binomial tail `∑_{j=0}^k C(n, j)`. -/
def binomLowerTail (n : Nat) : Nat → Nat
  | 0 => choose n 0
  | k + 1 => binomLowerTail n k + choose n (k + 1)

/-- Cumulative upper binomial tail `∑_{j=0}^k C(n, n - j)`. -/
def binomUpperTail (n : Nat) : Nat → Nat
  | 0 => choose n n
  | k + 1 => binomUpperTail n k + choose n (n - (k + 1))

/-- **Exact Two-Sided Tail Symmetry**:
Under a fair null `p = 1/2`, the lower tail of length `k + 1` equals the upper tail of length `k + 1`. -/
theorem binom_tail_symm (n k : Nat) (hk : k ≤ n) :
    binomLowerTail n k = binomUpperTail n k := by
  induction k with
  | zero =>
    simp [binomLowerTail, binomUpperTail, choose_zero_right, choose_self]
  | succ k ih =>
    simp only [binomLowerTail, binomUpperTail]
    rw [ih (by omega), choose_symm n (k + 1) hk]

/-- Helper shifting Pascal's recurrence across prefix sums up to `k ≤ n`. -/
theorem binomLowerTail_pascal_step (n k : Nat) :
    binomLowerTail (n + 1) (k + 1) =
      binomLowerTail n k + binomLowerTail n (k + 1) := by
  induction k with
  | zero =>
    simp [binomLowerTail, choose_zero_right, choose]
  | succ k ih =>
    change binomLowerTail (n + 1) (k + 1) + choose (n + 1) (k + 2) =
      (binomLowerTail n k + choose n (k + 1)) + (binomLowerTail n (k + 1) + choose n (k + 2))
    rw [ih]
    change (binomLowerTail n k + binomLowerTail n (k + 1)) + (choose n (k + 1) + choose n (k + 2)) =
      (binomLowerTail n k + choose n (k + 1)) + (binomLowerTail n (k + 1) + choose n (k + 2))
    omega

/-- **Exact Total Binomial Weight Theorem**:
`∑_{j=0}^n C(n, j) = 2^n`, providing the exact dyadic denominator for division-free McNemar tests. -/
theorem binom_total_eq_two_pow (n : Nat) :
    binomLowerTail n n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [binomLowerTail_pascal_step n n]
    have hExtra : binomLowerTail n (n + 1) = binomLowerTail n n := by
      simp [binomLowerTail, choose_eq_zero_of_lt (Nat.lt_succ_self n)]
    rw [hExtra, ih, Nat.pow_succ]
    omega

/-- Concrete finite-sample epistemic witness:
1. A tiny 8-trial run (`total = 8 < 30`) with `0` losses and `8` wins is held `.inconclusive`.
2. A well-powered 100-trial run (`total = 100 ≥ 30`) with `2` losses and `18` wins ships.
3. Exact binomial symmetry `choose 20 6 = choose 20 14 = 38760`. -/
theorem epistemic_gate_concrete_witness :
    let cfg : GateConfig := ⟨30, 10, 3, 1⟩
    gateVerdict cfg 0 8 8 = .inconclusive ∧
    gateVerdict cfg 2 18 100 = .ship ∧
    choose 20 6 = 38760 ∧
    choose 20 14 = 38760 := by
  decide

end Finitum.Epistemology
