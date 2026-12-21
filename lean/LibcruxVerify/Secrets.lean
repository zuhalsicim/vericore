-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

/-!
# Constant-Time Primitives Verification (`libcrux-secrets`)

Constructive Lean 4.36.0 models and proofs for the constant-time integer primitives
in `celabshq/libcrux`, `crates/utils/secrets/src/int.rs`:
- `ct_mask32`, `ct_mask64` (lines 234-249)
- `Select::select` portable mask form `(mask & a) | (!mask & b)` (lines 253-283)
  and XOR-mask equivalence `a ^ (mask & (a ^ b))`
- `Swap::cswap` (lines 287-325)
- `IsAllZero::is_all_zero`, `ct_is_all_zero_u32`, `ct_is_all_zero_u64` (PR #1716,
  commit `588e59bf8b186738e6bb51c0fa13341775fa6de9`, lines 167-219)

All proofs are strictly constructive: zero `sorry`, zero custom axioms, zero `Classical.choice`.
-/

namespace LibcruxVerify.Secrets

/-! ## Constructive BitVec Lemmas (Zero `Classical.choice`) -/

private theorem testBit_two_pow_sub_one_c {w i : Nat} (hi : i < w) :
    (2 ^ w - 1).testBit i = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ w = 2 ^ i * 2 ^ (w - i) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hi)]
  have hpos_i : 0 < 2 ^ i := Nat.two_pow_pos i
  have hge2 : 2 ≤ 2 ^ (w - i) := by
    have : 2 ^ 1 ≤ 2 ^ (w - i) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hdiv : (2 ^ w - 1) / 2 ^ i = 2 ^ (w - i) - 1 := by
    have h1 : 2 ^ i * (2 ^ (w - i) - 1) ≤ 2 ^ w - 1 := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hpow]
      omega
    have h2 : 2 ^ w - 1 < 2 ^ i * 2 ^ (w - i) := by
      rw [← hpow]
      exact Nat.sub_lt (Nat.two_pow_pos w) (by omega)
    have hlo : 2 ^ (w - i) - 1 ≤ (2 ^ w - 1) / 2 ^ i :=
      (Nat.le_div_iff_mul_le hpos_i).2 (by rw [Nat.mul_comm]; exact h1)
    have hhi : (2 ^ w - 1) / 2 ^ i < 2 ^ (w - i) :=
      (Nat.div_lt_iff_lt_mul hpos_i).2 (by rw [Nat.mul_comm]; exact h2)
    omega
  have heven : 2 ^ (w - i) = 2 * 2 ^ (w - i - 1) := by
    conv => lhs; rw [show w - i = (w - i - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  rw [hdiv]
  have hmod : (2 ^ (w - i) - 1) % 2 = 1 := by omega
  simp [hmod]

theorem getElem_allOnes_c {w : Nat} (i : Nat) (hi : i < w) :
    (BitVec.allOnes w)[i]'hi = true := by
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_allOnes]
  exact testBit_two_pow_sub_one_c hi

theorem getElem_not_c {w : Nat} (x : BitVec w) (i : Nat) (hi : i < w) :
    (~~~x)[i]'hi = !(x[i]'hi) := by
  change (BitVec.allOnes w ^^^ x)[i]'hi = !(x[i]'hi)
  rw [BitVec.getElem_xor, getElem_allOnes_c i hi]
  cases x[i] <;> rfl

/-! ## 1. Constant-Time Mask Generation (`ct_mask32`, `ct_mask64`) -/

/-- Exact model of `ct_mask32` from `crates/utils/secrets/src/int.rs:234-240`.
Returns all ones (`0xFFFF_FFFF`) when `selector == 0`, and `0` otherwise. -/
def ctMask32 (selector : BitVec 8) : BitVec 32 :=
  let isNonZero := ((~~~(selector.setWidth 32)) + 1#32) >>> 31
  isNonZero - 1#32

/-- Exact model of `ct_mask64` from `crates/utils/secrets/src/int.rs:243-249`.
Returns all ones (`0xFFFF_FFFF_FFFF_FFFF`) when `selector == 0`, and `0` otherwise. -/
def ctMask64 (selector : BitVec 8) : BitVec 64 :=
  let isNonZero := ((~~~(selector.setWidth 64)) + 1#64) >>> 63
  isNonZero - 1#64

theorem ctMask32_spec :
    ∀ selector : BitVec 8,
      ctMask32 selector = if selector = 0#8 then BitVec.allOnes 32 else 0#32 := by
  decide

theorem ctMask64_spec :
    ∀ selector : BitVec 8,
      ctMask64 selector = if selector = 0#8 then BitVec.allOnes 64 else 0#64 := by
  decide

/-! ## 2. Constant-Time Selection (`select`) -/

/-- Branchless XOR-mask selection: `a ^^^ (mask &&& (a ^^^ b))`.
Returns `a` when `mask = 0` and `b` when `mask = allOnes`. -/
def selectXor {w : Nat} (mask a b : BitVec w) : BitVec w :=
  a ^^^ (mask &&& (a ^^^ b))

/-- Upstream portable selection from `crates/utils/secrets/src/int.rs:262`:
`(mask &&& a) ||| ((~~~mask) &&& b)`.
Returns `a` when `mask = allOnes` and `b` when `mask = 0`. -/
def selectOr {w : Nat} (mask a b : BitVec w) : BitVec w :=
  (mask &&& a) ||| ((~~~mask) &&& b)

theorem selectXor_zero {w : Nat} (a b : BitVec w) :
    selectXor (0#w) a b = a := by
  ext i hi
  simp only [selectXor, BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_zero]
  cases a[i] <;> cases b[i] <;> rfl

theorem selectXor_allOnes {w : Nat} (a b : BitVec w) :
    selectXor (BitVec.allOnes w) a b = b := by
  ext i hi
  simp only [selectXor, BitVec.getElem_xor, BitVec.getElem_and, getElem_allOnes_c]
  cases a[i] <;> cases b[i] <;> rfl

theorem selectXor_spec {w : Nat} (a b : BitVec w) (cond : Bool) :
    selectXor (if cond then BitVec.allOnes w else 0#w) a b = if cond then b else a := by
  cases cond
  · exact selectXor_zero a b
  · exact selectXor_allOnes a b

theorem selectOr_allOnes {w : Nat} (a b : BitVec w) :
    selectOr (BitVec.allOnes w) a b = a := by
  ext i hi
  simp only [selectOr, BitVec.getElem_or, BitVec.getElem_and, getElem_not_c, getElem_allOnes_c]
  cases a[i] <;> cases b[i] <;> rfl

theorem selectOr_zero {w : Nat} (a b : BitVec w) :
    selectOr (0#w) a b = b := by
  ext i hi
  simp only [selectOr, BitVec.getElem_or, BitVec.getElem_and, getElem_not_c, BitVec.getElem_zero]
  cases a[i] <;> cases b[i] <;> rfl

/-- Bitwise equivalence between `selectOr` and `selectXor` for arbitrary masks. -/
theorem selectOr_eq_selectXor {w : Nat} (mask a b : BitVec w) :
    selectOr mask a b = selectXor (~~~mask) a b := by
  ext i hi
  simp only [selectOr, selectXor, BitVec.getElem_or, BitVec.getElem_and,
    getElem_not_c, BitVec.getElem_xor]
  cases mask[i] <;> cases a[i] <;> cases b[i] <;> rfl

private theorem truncate_allOnes_32_8 :
    (BitVec.allOnes 32).truncate 8 = BitVec.allOnes 8 := by decide

private theorem truncate_allOnes_32_16 :
    (BitVec.allOnes 32).truncate 16 = BitVec.allOnes 16 := by decide

private theorem truncate_zero_32_8 :
    (0#32).truncate 8 = 0#8 := by decide

private theorem truncate_zero_32_16 :
    (0#32).truncate 16 = 0#16 := by decide

/-- Exact upstream `Select::select` on `u8` elements (`ct_mask32` truncated to 8 bits). -/
def select8 (a b : BitVec 8) (selector : BitVec 8) : BitVec 8 :=
  let mask := (ctMask32 selector).truncate 8
  selectOr mask a b

/-- Exact upstream `Select::select` on `u16` elements (`ct_mask32` truncated to 16 bits). -/
def select16 (a b : BitVec 16) (selector : BitVec 8) : BitVec 16 :=
  let mask := (ctMask32 selector).truncate 16
  selectOr mask a b

/-- Exact upstream `Select::select` on `u32` elements (`ct_mask32`). -/
def select32 (a b : BitVec 32) (selector : BitVec 8) : BitVec 32 :=
  let mask := ctMask32 selector
  selectOr mask a b

/-- Exact upstream `Select::select` on `u64` elements (`ct_mask64`). -/
def select64 (a b : BitVec 64) (selector : BitVec 8) : BitVec 64 :=
  let mask := ctMask64 selector
  selectOr mask a b

theorem select8_spec (a b selector : BitVec 8) :
    select8 a b selector = if selector = 0#8 then a else b := by
  unfold select8
  rw [ctMask32_spec]
  by_cases h : selector = 0#8
  · simp only [h, ↓reduceIte, truncate_allOnes_32_8, selectOr_allOnes]
  · simp only [h, ↓reduceIte, truncate_zero_32_8, selectOr_zero]

theorem select16_spec (a b : BitVec 16) (selector : BitVec 8) :
    select16 a b selector = if selector = 0#8 then a else b := by
  unfold select16
  rw [ctMask32_spec]
  by_cases h : selector = 0#8
  · simp only [h, ↓reduceIte, truncate_allOnes_32_16, selectOr_allOnes]
  · simp only [h, ↓reduceIte, truncate_zero_32_16, selectOr_zero]

theorem select32_spec (a b : BitVec 32) (selector : BitVec 8) :
    select32 a b selector = if selector = 0#8 then a else b := by
  unfold select32
  rw [ctMask32_spec]
  by_cases h : selector = 0#8
  · simp only [h, ↓reduceIte, selectOr_allOnes]
  · simp only [h, ↓reduceIte, selectOr_zero]

theorem select64_spec (a b : BitVec 64) (selector : BitVec 8) :
    select64 a b selector = if selector = 0#8 then a else b := by
  unfold select64
  rw [ctMask64_spec]
  by_cases h : selector = 0#8
  · simp only [h, ↓reduceIte, selectOr_allOnes]
  · simp only [h, ↓reduceIte, selectOr_zero]

/-! ## 3. Constant-Time Conditional Swap (`cswap`) -/

/-- Exact model of the inner swap body in `crates/utils/secrets/src/int.rs:299-301`.
When `mask = allOnes` (`selector == 0`), `(a, b)` is unchanged.
When `mask = 0` (`selector != 0`), `(a, b)` is swapped to `(b, a)`. -/
def cswapMask {w : Nat} (mask a b : BitVec w) : BitVec w × BitVec w :=
  let dummy := (~~~mask) &&& (a ^^^ b)
  (dummy ^^^ a, dummy ^^^ b)

theorem cswapMask_allOnes {w : Nat} (a b : BitVec w) :
    cswapMask (BitVec.allOnes w) a b = (a, b) := by
  unfold cswapMask
  apply Prod.ext
  · ext i hi
    simp only [BitVec.getElem_xor, BitVec.getElem_and, getElem_not_c, getElem_allOnes_c]
    cases a[i] <;> cases b[i] <;> rfl
  · ext i hi
    simp only [BitVec.getElem_xor, BitVec.getElem_and, getElem_not_c, getElem_allOnes_c]
    cases a[i] <;> cases b[i] <;> rfl

theorem cswapMask_zero {w : Nat} (a b : BitVec w) :
    cswapMask (0#w) a b = (b, a) := by
  unfold cswapMask
  apply Prod.ext
  · ext i hi
    simp only [BitVec.getElem_xor, BitVec.getElem_and, getElem_not_c, BitVec.getElem_zero]
    cases a[i] <;> cases b[i] <;> rfl
  · ext i hi
    simp only [BitVec.getElem_xor, BitVec.getElem_and, getElem_not_c, BitVec.getElem_zero]
    cases a[i] <;> cases b[i] <;> rfl

theorem cswapMask_involutive {w : Nat} (mask a b : BitVec w)
    (hm : mask = 0#w ∨ mask = BitVec.allOnes w) :
    let p := cswapMask mask a b
    cswapMask mask p.1 p.2 = (a, b) := by
  rcases hm with rfl | rfl
  · simp only [cswapMask_zero]
  · simp only [cswapMask_allOnes]

theorem cswapMask_preserves_xor {w : Nat} (mask a b : BitVec w) :
    let p := cswapMask mask a b
    p.1 ^^^ p.2 = a ^^^ b := by
  ext i hi
  simp only [cswapMask, BitVec.getElem_xor, BitVec.getElem_and, getElem_not_c]
  cases mask[i] <;> cases a[i] <;> cases b[i] <;> rfl

theorem cswapMask_preserves_values {w : Nat} (mask a b : BitVec w)
    (hm : mask = 0#w ∨ mask = BitVec.allOnes w) :
    let p := cswapMask mask a b
    (p.1 = a ∧ p.2 = b) ∨ (p.1 = b ∧ p.2 = a) := by
  rcases hm with rfl | rfl
  · right
    rw [cswapMask_zero]
    exact ⟨rfl, rfl⟩
  · left
    rw [cswapMask_allOnes]
    exact ⟨rfl, rfl⟩

/-- Exact upstream `Swap::cswap` on `u8` elements. -/
def cswap8 (a b : BitVec 8) (selector : BitVec 8) : BitVec 8 × BitVec 8 :=
  cswapMask ((ctMask32 selector).truncate 8) a b

/-- Exact upstream `Swap::cswap` on `u16` elements. -/
def cswap16 (a b : BitVec 16) (selector : BitVec 8) : BitVec 16 × BitVec 16 :=
  cswapMask ((ctMask32 selector).truncate 16) a b

/-- Exact upstream `Swap::cswap` on `u32` elements. -/
def cswap32 (a b : BitVec 32) (selector : BitVec 8) : BitVec 32 × BitVec 32 :=
  cswapMask (ctMask32 selector) a b

/-- Exact upstream `Swap::cswap` on `u64` elements. -/
def cswap64 (a b : BitVec 64) (selector : BitVec 8) : BitVec 64 × BitVec 64 :=
  cswapMask (ctMask64 selector) a b

theorem cswap8_spec (a b selector : BitVec 8) :
    cswap8 a b selector = if selector = 0#8 then (a, b) else (b, a) := by
  unfold cswap8
  rw [ctMask32_spec]
  by_cases h : selector = 0#8
  · simp only [h, ↓reduceIte, truncate_allOnes_32_8, cswapMask_allOnes]
  · simp only [h, ↓reduceIte, truncate_zero_32_8, cswapMask_zero]

theorem cswap16_spec (a b : BitVec 16) (selector : BitVec 8) :
    cswap16 a b selector = if selector = 0#8 then (a, b) else (b, a) := by
  unfold cswap16
  rw [ctMask32_spec]
  by_cases h : selector = 0#8
  · simp only [h, ↓reduceIte, truncate_allOnes_32_16, cswapMask_allOnes]
  · simp only [h, ↓reduceIte, truncate_zero_32_16, cswapMask_zero]

theorem cswap32_spec (a b : BitVec 32) (selector : BitVec 8) :
    cswap32 a b selector = if selector = 0#8 then (a, b) else (b, a) := by
  unfold cswap32
  rw [ctMask32_spec]
  by_cases h : selector = 0#8
  · simp only [h, ↓reduceIte, cswapMask_allOnes]
  · simp only [h, ↓reduceIte, cswapMask_zero]

theorem cswap64_spec (a b : BitVec 64) (selector : BitVec 8) :
    cswap64 a b selector = if selector = 0#8 then (a, b) else (b, a) := by
  unfold cswap64
  rw [ctMask64_spec]
  by_cases h : selector = 0#8
  · simp only [h, ↓reduceIte, cswapMask_allOnes]
  · simp only [h, ↓reduceIte, cswapMask_zero]

theorem cswap64_involutive (a b : BitVec 64) (selector : BitVec 8) :
    let p := cswap64 a b selector
    cswap64 p.1 p.2 selector = (a, b) := by
  simp only [cswap64_spec]
  by_cases h : selector = 0#8
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]

/-! ## 4. Constant-Time All-Zero Check (`is_all_zero`, PR #1716) -/

/-- Branchless non-zero bit extraction `(acc ||| (-acc)) >>> (w - 1)`. -/
def isNonZeroBit {w : Nat} (acc : BitVec w) : BitVec w :=
  (acc ||| (-acc)) >>> (w - 1)

/-- Branchless all-zero predicate `1#w ^^^ ((acc ||| (-acc)) >>> (w - 1))`. -/
def isAllZeroBit {w : Nat} (acc : BitVec w) : BitVec w :=
  1#w ^^^ isNonZeroBit acc

theorem isNonZeroBit_zero {w : Nat} :
    isNonZeroBit (0#w) = 0#w := by
  ext i hi
  simp [isNonZeroBit]

private theorem msb_true_of_ge_half {w : Nat} (hw : 0 < w) (x : BitVec w)
    (hge : 2 ^ (w - 1) ≤ x.toNat) :
    x.getLsbD (w - 1) = true := by
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have hlt : x.toNat < 2 ^ w := x.isLt
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    conv => lhs; rw [show w = (w - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hdiv : x.toNat / 2 ^ (w - 1) = 1 := by
    have hpos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos (w - 1)
    have h1 : 1 ≤ x.toNat / 2 ^ (w - 1) := (Nat.le_div_iff_mul_le hpos).2 (by omega)
    have h2 : x.toNat / 2 ^ (w - 1) < 2 := (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
    omega
  simp [hdiv]

theorem isNonZeroBit_ne_zero {w : Nat} (hw : 0 < w) (acc : BitVec w) (hne : acc ≠ 0#w) :
    isNonZeroBit acc = 1#w := by
  have hpos : 0 < acc.toNat := by
    have hnz : acc.toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz)
    omega
  have hlt : acc.toNat < 2 ^ w := acc.isLt
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    conv => lhs; rw [show w = (w - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hmsb : (acc ||| (-acc)).getLsbD (w - 1) = true := by
    rw [BitVec.getLsbD_or]
    by_cases hge : 2 ^ (w - 1) ≤ acc.toNat
    · rw [msb_true_of_ge_half hw acc hge]; rfl
    · have hnegNat : (-acc).toNat = 2 ^ w - acc.toNat := by
        rw [BitVec.toNat_neg]
        exact Nat.mod_eq_of_lt (by omega)
      have hnegGe : 2 ^ (w - 1) ≤ (-acc).toNat := by omega
      rw [msb_true_of_ge_half hw (-acc) hnegGe, Bool.or_true]
  ext i hi
  by_cases hi0 : i = 0
  · subst hi0
    have h1 : (1#w)[0]'hi = true := by
      rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
      have h2 : 1 < 2 ^ w := by
        have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
        omega
      rw [Nat.mod_eq_of_lt h2]
      rfl
    rw [h1]
    simp only [isNonZeroBit, BitVec.getElem_ushiftRight, Nat.add_zero]
    exact hmsb
  · have hzero : (1#w)[i]'hi = false := by
      rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
      have h2 : 1 < 2 ^ w := by
        have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
        omega
      rw [Nat.mod_eq_of_lt h2, Nat.testBit_eq_decide_div_mod_eq]
      have hpowi : 2 ≤ 2 ^ i := by
        have : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hdiv : 1 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
    rw [hzero]
    simp only [isNonZeroBit, BitVec.getElem_ushiftRight]
    exact BitVec.getLsbD_of_ge (acc ||| (-acc)) (w - 1 + i) (by omega)

theorem isAllZeroBit_spec {w : Nat} (hw : 0 < w) (acc : BitVec w) :
    isAllZeroBit acc = if acc = 0#w then 1#w else 0#w := by
  by_cases h : acc = 0#w
  · subst h
    simp [isAllZeroBit, isNonZeroBit_zero]
  · simp [h, isAllZeroBit, isNonZeroBit_ne_zero hw acc h]

theorem isAllZeroBit_eq_one_iff {w : Nat} (hw : 0 < w) (acc : BitVec w) :
    isAllZeroBit acc = 1#w ↔ acc = 0#w := by
  rw [isAllZeroBit_spec hw acc]
  by_cases h : acc = 0#w
  · simp [h]
  · simp only [h, ↓reduceIte, iff_false]
    intro heq
    have hnat := congrArg BitVec.toNat heq
    have h2 : 1 < 2 ^ w := by
      have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
      omega
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt h2] at hnat
    omega

theorem isAllZeroBit_eq_zero_iff {w : Nat} (hw : 0 < w) (acc : BitVec w) :
    isAllZeroBit acc = 0#w ↔ acc ≠ 0#w := by
  rw [isAllZeroBit_spec hw acc]
  by_cases h : acc = 0#w
  · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false, iff_false]
    intro heq
    have hnat := congrArg BitVec.toNat heq
    have h2 : 1 < 2 ^ w := by
      have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
      omega
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt h2] at hnat
    omega
  · simp [h]

/-! ### Explicit MSB Edge Cases (`0x80...01` and `0x80...00`) Across Widths 8, 16, 32, 64 -/

theorem isAllZeroBit_edge_msb_lsb_8 : isAllZeroBit (0x81#8) = 0#8 := by decide
theorem isAllZeroBit_edge_msb_lsb_16 : isAllZeroBit (0x8001#16) = 0#16 := by decide
theorem isAllZeroBit_edge_msb_lsb_32 : isAllZeroBit (0x80000001#32) = 0#32 := by decide
theorem isAllZeroBit_edge_msb_lsb_64 : isAllZeroBit (0x8000000000000001#64) = 0#64 := by decide

theorem isAllZeroBit_edge_msb_only_8 : isAllZeroBit (0x80#8) = 0#8 := by decide
theorem isAllZeroBit_edge_msb_only_16 : isAllZeroBit (0x8000#16) = 0#16 := by decide
theorem isAllZeroBit_edge_msb_only_32 : isAllZeroBit (0x80000000#32) = 0#32 := by decide
theorem isAllZeroBit_edge_msb_only_64 : isAllZeroBit (0x8000000000000000#64) = 0#64 := by decide

/-! ### Exact Upstream `ct_is_all_zero_u32`, `ct_is_all_zero_u64`, and Slice Folds -/

private theorem truncate_one_32_8 : (1#32).truncate 8 = 1#8 := by decide
private theorem truncate_one_64_8 : (1#64).truncate 8 = 1#8 := by decide
private theorem truncate_zero_64_8 : (0#64).truncate 8 = 0#8 := by decide

/-- Exact model of `ct_is_all_zero_u32` (`crates/utils/secrets/src/int.rs:170-175`). -/
def ctIsAllZeroU32 (acc : BitVec 32) : BitVec 8 :=
  (isAllZeroBit acc).truncate 8

/-- Exact model of `ct_is_all_zero_u64` (`crates/utils/secrets/src/int.rs:180-185`). -/
def ctIsAllZeroU64 (acc : BitVec 64) : BitVec 8 :=
  (isAllZeroBit acc).truncate 8

theorem ctIsAllZeroU32_spec (acc : BitVec 32) :
    ctIsAllZeroU32 acc = if acc = 0#32 then 1#8 else 0#8 := by
  unfold ctIsAllZeroU32
  rw [isAllZeroBit_spec (by omega) acc]
  by_cases h : acc = 0#32
  · simp only [h, ↓reduceIte, truncate_one_32_8]
  · simp only [h, ↓reduceIte, truncate_zero_32_8]

theorem ctIsAllZeroU64_spec (acc : BitVec 64) :
    ctIsAllZeroU64 acc = if acc = 0#64 then 1#8 else 0#8 := by
  unfold ctIsAllZeroU64
  rw [isAllZeroBit_spec (by omega) acc]
  by_cases h : acc = 0#64
  · simp only [h, ↓reduceIte, truncate_one_64_8]
  · simp only [h, ↓reduceIte, truncate_zero_64_8]

/-- Bitwise OR accumulator matching the `for i in 0..self.len()` loop in `impl_is_all_zero!`. -/
def orFold {w : Nat} (xs : List (BitVec w)) : BitVec w :=
  xs.foldl (· ||| ·) 0#w

private theorem or_eq_zero_iff {w : Nat} (a b : BitVec w) :
    (a ||| b) = 0#w ↔ a = 0#w ∧ b = 0#w := by
  constructor
  · intro h
    constructor
    · ext i hi
      have hbi := congrArg (fun v => v[i]'hi) h
      simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at hbi
      simpa using hbi.1
    · ext i hi
      have hbi := congrArg (fun v => v[i]'hi) h
      simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at hbi
      simpa using hbi.2
  · rintro ⟨rfl, rfl⟩
    simp

private theorem foldl_or_eq_zero_iff {w : Nat} (init : BitVec w) (xs : List (BitVec w)) :
    xs.foldl (· ||| ·) init = 0#w ↔ init = 0#w ∧ ∀ x ∈ xs, x = 0#w := by
  induction xs generalizing init with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    rw [ih (init ||| y), or_eq_zero_iff]
    constructor
    · rintro ⟨⟨hi, hy⟩, hys⟩; exact ⟨hi, hy, hys⟩
    · rintro ⟨hi, hy, hys⟩; exact ⟨⟨hi, hy⟩, hys⟩

theorem orFold_eq_zero_iff {w : Nat} (xs : List (BitVec w)) :
    orFold xs = 0#w ↔ ∀ x ∈ xs, x = 0#w := by
  unfold orFold
  rw [foldl_or_eq_zero_iff]
  simp

private theorem setWidth_eq_zero_iff {w m : Nat} (h : w ≤ m) (x : BitVec w) :
    x.setWidth m = 0#m ↔ x = 0#w := by
  constructor
  · intro hz
    apply BitVec.eq_of_toNat_eq
    have hnat := congrArg BitVec.toNat hz
    rw [BitVec.toNat_setWidth, BitVec.toNat_zero] at hnat
    have hlt : x.toNat < 2 ^ m := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h)
    rw [Nat.mod_eq_of_lt hlt] at hnat
    exact hnat
  · rintro rfl
    apply BitVec.eq_of_toNat_eq
    simp

private theorem setWidth_one_8 {w : Nat} (hw : 0 < w) :
    (1#w).setWidth 8 = 1#8 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h2 : 1 < 2 ^ w := by
    have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
    omega
  rw [Nat.mod_eq_of_lt h2]

private theorem setWidth_zero_8 {w : Nat} :
    (0#w).setWidth 8 = 0#8 := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- Generic slice all-zero check returning `1#8` iff every element is `0#w`. -/
def isAllZeroSlice {w : Nat} (xs : List (BitVec w)) : BitVec 8 :=
  (isAllZeroBit (orFold xs)).setWidth 8

theorem isAllZeroSlice_eq_one_iff {w : Nat} (hw : 0 < w) (xs : List (BitVec w)) :
    isAllZeroSlice xs = 1#8 ↔ ∀ x ∈ xs, x = 0#w := by
  unfold isAllZeroSlice
  rw [isAllZeroBit_spec hw (orFold xs)]
  by_cases h : orFold xs = 0#w
  · simp only [h, ↓reduceIte, setWidth_one_8 hw, true_iff]
    exact (orFold_eq_zero_iff xs).1 h
  · simp only [h, ↓reduceIte, setWidth_zero_8]
    constructor
    · intro h01; cases h01
    · intro hall; exact False.elim (h ((orFold_eq_zero_iff xs).2 hall))

theorem isAllZeroSlice_empty {w : Nat} (hw : 0 < w) :
    isAllZeroSlice ([] : List (BitVec w)) = 1#8 :=
  (isAllZeroSlice_eq_one_iff hw []).2 (by simp)

/-- Exact upstream `IsAllZero` for `[u8]` (`orFold` -> `as_u32` -> `ct_is_all_zero_u32`). -/
def isAllZeroSliceU8 (xs : List (BitVec 8)) : BitVec 8 :=
  ctIsAllZeroU32 ((orFold xs).setWidth 32)

/-- Exact upstream `IsAllZero` for `[u16]` (`orFold` -> `as_u32` -> `ct_is_all_zero_u32`). -/
def isAllZeroSliceU16 (xs : List (BitVec 16)) : BitVec 8 :=
  ctIsAllZeroU32 ((orFold xs).setWidth 32)

/-- Exact upstream `IsAllZero` for `[u32]` (`orFold` -> `ct_is_all_zero_u32`). -/
def isAllZeroSliceU32 (xs : List (BitVec 32)) : BitVec 8 :=
  ctIsAllZeroU32 (orFold xs)

/-- Exact upstream `IsAllZero` for `[u64]` (`orFold` -> `ct_is_all_zero_u64`). -/
def isAllZeroSliceU64 (xs : List (BitVec 64)) : BitVec 8 :=
  ctIsAllZeroU64 (orFold xs)

theorem isAllZeroSliceU8_eq_one_iff (xs : List (BitVec 8)) :
    isAllZeroSliceU8 xs = 1#8 ↔ ∀ x ∈ xs, x = 0#8 := by
  unfold isAllZeroSliceU8
  rw [ctIsAllZeroU32_spec]
  by_cases h : orFold xs = 0#8
  · have hz : (orFold xs).setWidth 32 = 0#32 := (setWidth_eq_zero_iff (by omega) _).2 h
    simp only [hz, ↓reduceIte, true_iff]
    exact (orFold_eq_zero_iff xs).1 h
  · have hnz : (orFold xs).setWidth 32 ≠ 0#32 := fun hz => h ((setWidth_eq_zero_iff (by omega) _).1 hz)
    simp only [hnz, ↓reduceIte]
    constructor
    · intro h01; cases h01
    · intro hall; exact False.elim (h ((orFold_eq_zero_iff xs).2 hall))

theorem isAllZeroSliceU16_eq_one_iff (xs : List (BitVec 16)) :
    isAllZeroSliceU16 xs = 1#8 ↔ ∀ x ∈ xs, x = 0#16 := by
  unfold isAllZeroSliceU16
  rw [ctIsAllZeroU32_spec]
  by_cases h : orFold xs = 0#16
  · have hz : (orFold xs).setWidth 32 = 0#32 := (setWidth_eq_zero_iff (by omega) _).2 h
    simp only [hz, ↓reduceIte, true_iff]
    exact (orFold_eq_zero_iff xs).1 h
  · have hnz : (orFold xs).setWidth 32 ≠ 0#32 := fun hz => h ((setWidth_eq_zero_iff (by omega) _).1 hz)
    simp only [hnz, ↓reduceIte]
    constructor
    · intro h01; cases h01
    · intro hall; exact False.elim (h ((orFold_eq_zero_iff xs).2 hall))

theorem isAllZeroSliceU32_eq_one_iff (xs : List (BitVec 32)) :
    isAllZeroSliceU32 xs = 1#8 ↔ ∀ x ∈ xs, x = 0#32 := by
  unfold isAllZeroSliceU32
  rw [ctIsAllZeroU32_spec]
  by_cases h : orFold xs = 0#32
  · simp only [h, ↓reduceIte, true_iff]
    exact (orFold_eq_zero_iff xs).1 h
  · simp only [h, ↓reduceIte]
    constructor
    · intro h01; cases h01
    · intro hall; exact False.elim (h ((orFold_eq_zero_iff xs).2 hall))

theorem isAllZeroSliceU64_eq_one_iff (xs : List (BitVec 64)) :
    isAllZeroSliceU64 xs = 1#8 ↔ ∀ x ∈ xs, x = 0#64 := by
  unfold isAllZeroSliceU64
  rw [ctIsAllZeroU64_spec]
  by_cases h : orFold xs = 0#64
  · simp only [h, ↓reduceIte, true_iff]
    exact (orFold_eq_zero_iff xs).1 h
  · simp only [h, ↓reduceIte]
    constructor
    · intro h01; cases h01
    · intro hall; exact False.elim (h ((orFold_eq_zero_iff xs).2 hall))

end LibcruxVerify.Secrets
