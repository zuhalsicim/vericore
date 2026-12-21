-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

/-!
# Landauer Bit-Erasure Collisions and Discrete Thermodynamic Maximum Principles

## Physical Meaning
Rolf Landauer's principle (1961) connects logical irreversibility to thermodynamic entropy:
erasing information by mapping a larger state space (`M` microstates, e.g. `2^b1` fine-register
states) into a strictly smaller state space (`N < M` macrostates, e.g. `2^b2` quantized float
states with `b2 < b1`) forces at least one 2-to-1 state collision (`f(i) = f(j)` for `i ≠ j`).
Each merged bit of phase-space volume must be dumped into bath degrees of freedom at minimum
dissipation `k_B T ln 2`. Conversely, macroscopic heat conduction toward a Robin boundary bath
`T_mould` obeys the Second Law's Discrete Maximum Principle: under convex positive stencil
weights `0 ≤ p ≤ q`, updated temperatures `T_next` remain strictly trapped inside
`[min(T_mould, T_curr), max(T_mould, T_curr)]` and cool monotonically when `T_mould ≤ T_curr`.

## Why Synthetic Continuum Math Fails
1. Continuum real variables `x ∈ ℝ` pack uncountably infinite precision into a single point,
   hiding the bit-erasure entropy produced whenever digital hardware truncates `b1` bits to `b2`.
2. Naive explicit PDE discretizations that violate the positivity / CFL condition (`p > q` or
   `1 - 2·Fo < 0`) introduce negative stencil weights, manufacturing unphysical sub-bath cold
   undershoots and super-peak hot overshoots out of pure algebra.

## Constructive Proof Strategy
Rather than proving the Pigeonhole Principle non-constructively by contradiction (`Classical.choice`),
we write an executable recursive witness finder `findCollision` over `Fin (n + 1) → Fin n` that
either exhibits a direct prefix collision with the last element or punches out the last value's
slot and recurses on `Fin n → Fin (n - 1)`. For the Robin and 3-point heat updates, we prove exact
Euclidean-division maximum/minimum bounds using constructive ordered-ring inequalities.
-/

namespace Finitum.Landauer

/-- Explicit constructive witness of a 2-to-1 collision `f i = f j` with `i ≠ j`. -/
structure CollisionWitness {m n : Nat} (f : Fin m → Fin n) where
  i : Fin m
  j : Fin m
  ne : i ≠ j
  eq : f i = f j

/-- Constructive result of scanning indices `< k` for a preimage of `target`. -/
inductive PrefixSearch {m n : Nat} (f : Fin m → Fin n) (target : Fin n) (k : Nat) : Type where
  | found (idx : Fin m) (hLt : idx.val < k) (hEq : f idx = target)
  | absent (hNone : ∀ idx : Fin m, idx.val < k → f idx ≠ target)

/-- Constructive bounded prefix search for an index `< k` where `f idx = target`. -/
def searchPrefix {m n : Nat} (f : Fin m → Fin n) (target : Fin n) :
    (k : Nat) → k ≤ m → PrefixSearch f target k
  | 0, _ => .absent (fun _ hLt => nomatch hLt)
  | k + 1, hk =>
    let cand : Fin m := ⟨k, by omega⟩
    if hMatch : f cand = target then
      .found cand (by simp [cand]) hMatch
    else
      match searchPrefix f target k (by omega) with
      | .found idx hLt hEq =>
        .found idx (by omega) hEq
      | .absent hNone =>
        .absent fun (idx : Fin m) hLt => by
          if hEqK : idx.val = k then
            have hIdxEq : idx = cand := Fin.ext hEqK
            rw [hIdxEq]
            exact hMatch
          else
            exact hNone idx (by omega)

/-- Order-preserving compression of `Fin (n + 1) \ {hole}` onto `Fin n`. -/
def punchOut {n : Nat} (y hole : Fin (n + 1)) (hNe : y ≠ hole) : Fin n :=
  if hLt : y.val < hole.val then
    ⟨y.val, by omega⟩
  else
    ⟨y.val - 1, by
      have hValNe : y.val ≠ hole.val := fun h => hNe (Fin.ext h)
      omega⟩

/-- `punchOut` is strictly injective on `Fin (n + 1) \ {hole}`. -/
theorem punchOut_injective {n : Nat} {y1 y2 hole : Fin (n + 1)}
    (h1 : y1 ≠ hole) (h2 : y2 ≠ hole)
    (hEq : punchOut y1 hole h1 = punchOut y2 hole h2) : y1 = y2 := by
  have hVal1 : y1.val ≠ hole.val := fun h => h1 (Fin.ext h)
  have hVal2 : y2.val ≠ hole.val := fun h => h2 (Fin.ext h)
  have hValEq : (punchOut y1 hole h1).val = (punchOut y2 hole h2).val :=
    congrArg Fin.val hEq
  unfold punchOut at hValEq
  cases Decidable.em (y1.val < hole.val) with
  | inl h1Lt =>
    cases Decidable.em (y2.val < hole.val) with
    | inl h2Lt =>
      simp [h1Lt, h2Lt] at hValEq
      exact Fin.ext hValEq
    | inr h2Ge =>
      simp [h1Lt, h2Ge] at hValEq
      omega
  | inr h1Ge =>
    cases Decidable.em (y2.val < hole.val) with
    | inl h2Lt =>
      simp [h1Ge, h2Lt] at hValEq
      omega
    | inr h2Ge =>
      simp [h1Ge, h2Ge] at hValEq
      exact Fin.ext (by omega)

/-- **Constructive Pigeonhole Witness Algorithm**:
Computes an explicit colliding pair `(i, j)` with `i ≠ j` and `f i = f j` for any map
`f : Fin (n + 1) → Fin n`, using zero `Classical.choice`. -/
def findCollision : (n : Nat) → (f : Fin (n + 1) → Fin n) → CollisionWitness f
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_one⟩)
  | n + 1, f =>
    let last : Fin (n + 2) := ⟨n + 1, by omega⟩
    match searchPrefix f (f last) (n + 1) (by omega) with
    | .found idx hLt hEq =>
      ⟨idx, last,
        fun h => by
          have hV : idx.val = last.val := congrArg Fin.val h
          simp [last] at hV
          omega,
        hEq⟩
    | .absent hNone =>
      let fComp : Fin (n + 1) → Fin n :=
        fun u => punchOut (f u.castSucc) (f last) (hNone u.castSucc u.isLt)
      let w := findCollision n fComp
      ⟨w.i.castSucc, w.j.castSucc,
        fun h => by
          have hV : (w.i.castSucc).val = (w.j.castSucc).val := congrArg Fin.val h
          exact w.ne (Fin.ext hV),
        punchOut_injective
          (hNone w.i.castSucc w.i.isLt)
          (hNone w.j.castSucc w.j.isLt)
          w.eq⟩

/-- **Constructive Finite State-Compression Theorem** (`Fin (n + 1) → Fin n`):
No function from `n + 1` states into `n` states can be injective. -/
theorem fin_succ_not_injective (n : Nat) (f : Fin (n + 1) → Fin n) :
    ¬ Function.Injective f := by
  intro hInj
  let w := findCollision n f
  exact w.ne (hInj w.eq)

/-- General constructive state-compression collision theorem for any `n < m`. -/
theorem finite_compression_collision {m n : Nat} (hLt : n < m) (f : Fin m → Fin n) :
    ∃ (i j : Fin m), i ≠ j ∧ f i = f j := by
  let fRestricted : Fin (n + 1) → Fin n := fun u => f ⟨u.val, by omega⟩
  let w := findCollision n fRestricted
  let iOut : Fin m := ⟨w.i.val, by omega⟩
  let jOut : Fin m := ⟨w.j.val, by omega⟩
  refine ⟨iOut, jOut, ?_, w.eq⟩
  intro hEq
  have hV : iOut.val = jOut.val := congrArg Fin.val hEq
  exact w.ne (Fin.ext hV)

/-- Positivity of `2 ^ k` for all `k : Nat`. -/
theorem two_pow_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => simp [Nat.pow_succ]; omega

/-- Strict monotonicity of base-2 state-space cardinality `2^b2 < 2^b1` for `b2 < b1`. -/
theorem two_pow_strict_mono {b2 b1 : Nat} (h : b2 < b1) : 2 ^ b2 < 2 ^ b1 := by
  induction h with
  | refl =>
    have hPos : 0 < 2 ^ b2 := two_pow_pos b2
    simp [Nat.pow_succ]
    omega
  | @step m _ ih =>
    have hPos : 0 < 2 ^ m := two_pow_pos m
    have hStep : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
      rw [Nat.pow_succ]
      omega
    omega

/-- **Landauer Bit-Quantization Collision Theorem**:
Quantizing `b1`-bit microstates (`BitVec b1`) down to `b2 < b1` bits (`BitVec b2`) necessarily
merges at least two distinct physical microstates `x ≠ y` onto the same quantized word `q x = q y`,
incurring irreversible Landauer bit erasure. -/
theorem bitvec_quantization_collision {b1 b2 : Nat} (hBits : b2 < b1)
    (q : BitVec b1 → BitVec b2) :
    ∃ (x y : BitVec b1), x ≠ y ∧ q x = q y := by
  have hCard : 2 ^ b2 < 2 ^ b1 := two_pow_strict_mono hBits
  let fFin : Fin (2 ^ b1) → Fin (2 ^ b2) := fun u => (q (BitVec.ofFin u)).toFin
  rcases finite_compression_collision hCard fFin with ⟨i, j, hNe, hEq⟩
  refine ⟨BitVec.ofFin i, BitVec.ofFin j, ?_, ?_⟩
  · intro hBv
    exact hNe (congrArg BitVec.toFin hBv)
  · exact BitVec.eq_of_toFin_eq hEq

/-- Discrete Robin / Newton cooling update `((q - p) * tCurr + p * tMould) / q` in exact
integer-scaled arithmetic with stability weights `0 ≤ p ≤ q` and `0 < q`. -/
def robinStep (p q tCurr tMould : Int) : Int :=
  ((q - p) * tCurr + p * tMould) / q

/-- Algebraic helper: convex weights `(q - p)` and `p` sum to `q`. -/
theorem convex_sum_identity (p q x : Int) :
    (q - p) * x + p * x = x * q := by
  rw [← Int.add_mul, Int.sub_add_cancel, Int.mul_comm]

/-- Constructive upper bound on Euclidean division `x / q ≤ y` from `x ≤ y * q` (`0 < q`),
proved via `Int.ediv_le_ediv` and `Int.mul_ediv_cancel` without `Classical.choice`. -/
theorem ediv_le_of_le_mul {x y q : Int} (hq : 0 < q) (h : x ≤ y * q) : x / q ≤ y := by
  have h1 : x / q ≤ (y * q) / q := Int.ediv_le_ediv hq h
  have hNe : q ≠ 0 := by omega
  rw [Int.mul_ediv_cancel y hNe] at h1
  exact h1

/-- Constructive `if`-branch reduction when `c` holds (`Decidable.rec`, zero axioms). -/
theorem ite_true_eq {α : Sort u} {c : Prop} [inst : Decidable c] (a b : α) (h : c) :
    (if c then a else b) = a :=
  match inst with
  | isTrue _ => rfl
  | isFalse hn => absurd h hn

/-- Constructive `if`-branch reduction when `¬ c` holds (`Decidable.rec`, zero axioms). -/
theorem ite_false_eq {α : Sort u} {c : Prop} [inst : Decidable c] (a b : α) (hn : ¬ c) :
    (if c then a else b) = b :=
  match inst with
  | isTrue h => absurd h hn
  | isFalse _ => rfl

/-- Constructive minimum bound `min a b ≤ a` and `min a b ≤ b` on `Int`. -/
theorem min_le_left_and_right (a b : Int) : min a b ≤ a ∧ min a b ≤ b := by
  change (if a ≤ b then a else b) ≤ a ∧ (if a ≤ b then a else b) ≤ b
  cases Decidable.em (a ≤ b) with
  | inl h => rw [ite_true_eq _ _ h]; exact ⟨Int.le_refl a, h⟩
  | inr h => rw [ite_false_eq _ _ h]; exact ⟨by omega, Int.le_refl b⟩

/-- Constructive maximum bound `a ≤ max a b` and `b ≤ max a b` on `Int`. -/
theorem left_and_right_le_max (a b : Int) : a ≤ max a b ∧ b ≤ max a b := by
  change a ≤ (if a ≤ b then b else a) ∧ b ≤ (if a ≤ b then b else a)
  cases Decidable.em (a ≤ b) with
  | inl h => rw [ite_true_eq _ _ h]; exact ⟨h, Int.le_refl b⟩
  | inr h => rw [ite_false_eq _ _ h]; exact ⟨Int.le_refl a, by omega⟩

/-- **Discrete Maximum Principle / Thermodynamic Bounds Theorem**:
For any stable convex Robin transfer weight `0 ≤ p ≤ q` (`0 < q`), the updated temperature
`T_next = robinStep p q T_curr T_mould` satisfies
`min T_mould T_curr ≤ T_next ≤ max T_mould T_curr`. -/
theorem robin_thermodynamic_bounds
    (p q tCurr tMould : Int) (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq : 0 < q) :
    min tMould tCurr ≤ robinStep p q tCurr tMould ∧
    robinStep p q tCurr tMould ≤ max tMould tCurr := by
  have hqm : 0 ≤ q - p := by omega
  have hMin := min_le_left_and_right tMould tCurr
  have hMax := left_and_right_le_max tMould tCurr
  unfold robinStep
  constructor
  · rw [Int.le_ediv_iff_mul_le hq]
    rw [← convex_sum_identity p q (min tMould tCurr)]
    have h1 : (q - p) * min tMould tCurr ≤ (q - p) * tCurr :=
      Int.mul_le_mul_of_nonneg_left hMin.2 hqm
    have h2 : p * min tMould tCurr ≤ p * tMould :=
      Int.mul_le_mul_of_nonneg_left hMin.1 hp0
    omega
  · apply ediv_le_of_le_mul hq
    rw [← convex_sum_identity p q (max tMould tCurr)]
    have h1 : (q - p) * tCurr ≤ (q - p) * max tMould tCurr :=
      Int.mul_le_mul_of_nonneg_left hMax.2 hqm
    have h2 : p * tMould ≤ p * max tMould tCurr :=
      Int.mul_le_mul_of_nonneg_left hMax.1 hp0
    omega

/-- **Monotone Cooling Theorem**:
When a hot body contacts a cooler mould (`T_mould ≤ T_curr`) under stable weights `0 ≤ p ≤ q`,
the updated temperature cools monotonically without undershooting the mould:
`T_mould ≤ robinStep p q T_curr T_mould ≤ T_curr`. -/
theorem robin_monotone_cooling
    (p q tCurr tMould : Int) (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq : 0 < q)
    (hCool : tMould ≤ tCurr) :
    tMould ≤ robinStep p q tCurr tMould ∧ robinStep p q tCurr tMould ≤ tCurr := by
  have hBounds := robin_thermodynamic_bounds p q tCurr tMould hp0 hpq hq
  have hMinEq : min tMould tCurr = tMould := ite_true_eq tMould tCurr hCool
  have hMaxEq : max tMould tCurr = tCurr := ite_true_eq tCurr tMould hCool
  rw [hMinEq, hMaxEq] at hBounds
  exact hBounds

/-- Explicit 1D 3-point heat stencil `(a * tL + b * tC + c * tR) / q`. -/
def heatStencil3 (a b c q tL tC tR : Int) : Int :=
  (a * tL + b * tC + c * tR) / q

/-- **3-Point Interior Heat Stencil Maximum Principle**:
Whenever stencil weights are nonnegative (`0 ≤ a, b, c`) and conservative (`a + b + c = q > 0`),
`heatStencil3` cannot create new local minima or maxima outside `[min3, max3]`. -/
theorem stencil3_maximum_principle
    (a b c q tL tC tR : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hq : 0 < q) (hSum : a + b + c = q) :
    min tL (min tC tR) ≤ heatStencil3 a b c q tL tC tR ∧
    heatStencil3 a b c q tL tC tR ≤ max tL (max tC tR) := by
  let lo := min tL (min tC tR)
  let hi := max tL (max tC tR)
  have hLo1 : lo ≤ tL := (min_le_left_and_right tL (min tC tR)).1
  have hLo23 : lo ≤ min tC tR := (min_le_left_and_right tL (min tC tR)).2
  have hLo2 : lo ≤ tC := Int.le_trans hLo23 (min_le_left_and_right tC tR).1
  have hLo3 : lo ≤ tR := Int.le_trans hLo23 (min_le_left_and_right tC tR).2
  have hHi1 : tL ≤ hi := (left_and_right_le_max tL (max tC tR)).1
  have hHi23 : max tC tR ≤ hi := (left_and_right_le_max tL (max tC tR)).2
  have hHi2 : tC ≤ hi := Int.le_trans (left_and_right_le_max tC tR).1 hHi23
  have hHi3 : tR ≤ hi := Int.le_trans (left_and_right_le_max tC tR).2 hHi23
  unfold heatStencil3
  constructor
  · rw [Int.le_ediv_iff_mul_le hq]
    change lo * q ≤ a * tL + b * tC + c * tR
    have hIdent : lo * q = a * lo + b * lo + c * lo := by
      rw [← hSum, Int.mul_comm, Int.add_mul, Int.add_mul]
    rw [hIdent]
    have hA : a * lo ≤ a * tL := Int.mul_le_mul_of_nonneg_left hLo1 ha
    have hB : b * lo ≤ b * tC := Int.mul_le_mul_of_nonneg_left hLo2 hb
    have hC : c * lo ≤ c * tR := Int.mul_le_mul_of_nonneg_left hLo3 hc
    omega
  · apply ediv_le_of_le_mul hq
    change a * tL + b * tC + c * tR ≤ hi * q
    have hIdent : hi * q = a * hi + b * hi + c * hi := by
      rw [← hSum, Int.mul_comm, Int.add_mul, Int.add_mul]
    rw [hIdent]
    have hA : a * tL ≤ a * hi := Int.mul_le_mul_of_nonneg_left hHi1 ha
    have hB : b * tC ≤ b * hi := Int.mul_le_mul_of_nonneg_left hHi2 hb
    have hC : c * tR ≤ c * hi := Int.mul_le_mul_of_nonneg_left hHi3 hc
    omega

/-- Concrete CFL-violation witness: at supercritical Fourier number `Fo = 1 > 1/2`
(`a = 1, b = -1, c = 1, q = 1`), an initial nonnegative warm pulse `[0, 100, 0]` steps to `-100`,
violating absolute positivity (`0 ≤ T`). -/
theorem supercritical_cfl_violates_positivity :
    heatStencil3 1 (-1) 1 1 0 100 0 < min 0 (min 100 0) := by
  decide

end Finitum.Landauer
