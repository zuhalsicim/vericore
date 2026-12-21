-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

import LibcruxVerify.Secrets

/-!
# ML-KEM Portable Arithmetic Verification (`libcrux-ml-kem`)

Constructive Lean 4.36.0 models and proofs for the portable scalar arithmetic
in `celabshq/libcrux` (commit `ba253df469d83ff57f7bf2b94a17547fbb49f862`):
- Constants from `libcrux-ml-kem/src/vector/traits.rs:1-6` and
  `libcrux-ml-kem/src/vector/portable/arithmetic.rs:19-25`
- `barrett_reduce_element` (`libcrux-ml-kem/src/vector/portable/arithmetic.rs:263-303`)
- `montgomery_reduce_element` (`libcrux-ml-kem/src/vector/portable/arithmetic.rs:359-466`)
- `montgomery_multiply_fe_by_fer` (`libcrux-ml-kem/src/vector/portable/arithmetic.rs:481-490`)
- `cond_subtract_3329` (`libcrux-ml-kem/src/vector/portable/arithmetic.rs:219-246` and
  branchless mask form in `libcrux-ml-kem/src/vector/avx2/arithmetic.rs:140-179`)
- `to_unsigned_representative` (`libcrux-ml-kem/src/vector/portable/arithmetic.rs:528-552`)

All proofs are strictly constructive: zero `sorry`, zero custom axioms, zero `Classical.choice`.
-/

namespace LibcruxVerify.MlKemArithmetic

/-! ## 1. Exact Upstream ML-KEM Constants and Machine-Integer Predicates -/

def Q : Int := 3329
def BARRETT_SHIFT : Nat := 26
def BARRETT_R : Int := 67108864        -- 1 << 26
def BARRETT_HALF_R : Int := 33554432   -- BARRETT_R >> 1
def BARRETT_MULTIPLIER : Int := 20159
def MONTGOMERY_SHIFT : Nat := 16
def MONTGOMERY_R : Int := 65536        -- 1 << 16
def MONTGOMERY_R_INV_MOD_Q : Int := 169
def INVERSE_OF_MODULUS_MOD_MONTGOMERY_R : Int := 62209

/-- Exact signed 16-bit integer range `[-2^15, 2^15 - 1]`. -/
def isI16 (x : Int) : Prop := -32768 ≤ x ∧ x ≤ 32767

/-- Exact signed 32-bit integer range `[-2^31, 2^31 - 1]`. -/
def isI32 (x : Int) : Prop := -2147483648 ≤ x ∧ x ≤ 2147483647

/-- Signed 16-bit wraparound reduction, modeling `(x as i16) as i32` in Rust. -/
def signedMod16 (x : Int) : Int :=
  (x + 32768) % 65536 - 32768

theorem montgomery_inv_identities :
    (Q * INVERSE_OF_MODULUS_MOD_MONTGOMERY_R) % MONTGOMERY_R = 1 ∧
    (MONTGOMERY_R * MONTGOMERY_R_INV_MOD_Q) % Q = 1 := by
  decide

theorem signedMod16_isI16 (x : Int) : isI16 (signedMod16 x) := by
  unfold isI16 signedMod16
  constructor <;> omega

theorem signedMod16_mod_eq (x : Int) : signedMod16 x % 65536 = x % 65536 := by
  unfold signedMod16
  omega

theorem signedMod16_eq_self {x : Int} (hx : isI16 x) : signedMod16 x = x := by
  unfold isI16 at hx
  unfold signedMod16
  omega

private theorem bmod_pow16_eq_self {x : Int} (hlo : -32768 ≤ x) (hhi : x ≤ 32767) :
    x.bmod (2 ^ 16) = x := by
  rw [Int.bmod_def]
  omega

private theorem bmod_pow32_eq_self {x : Int} (hlo : -2147483648 ≤ x) (hhi : x ≤ 2147483647) :
    x.bmod (2 ^ 32) = x := by
  rw [Int.bmod_def]
  omega

private theorem int_shiftRight_eq_ediv (x : Int) (k : Nat) :
    x >>> k = x / (2 ^ k : Int) := by
  rw [Int.shiftRight_eq_div_pow]
  rfl

private theorem allOnes_and_c {w : Nat} (x : BitVec w) :
    BitVec.allOnes w &&& x = x := by
  ext i hi
  rw [BitVec.getElem_and, LibcruxVerify.Secrets.getElem_allOnes_c i hi]
  rfl

private theorem zero_and_c {w : Nat} (x : BitVec w) :
    0#w &&& x = 0#w := by
  ext i hi
  rw [BitVec.getElem_and, BitVec.getElem_zero]
  rfl

private theorem add_zero_c {w : Nat} (x : BitVec w) :
    x + 0#w = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_zero, Nat.add_zero]
  exact Nat.mod_eq_of_lt x.isLt

private theorem toInt_bounds_16 (x : BitVec 16) : -32768 ≤ x.toInt ∧ x.toInt ≤ 32767 := by
  rw [BitVec.toInt_eq_toNat_cond]
  have hlt : x.toNat < 65536 := x.isLt
  by_cases h : 2 * x.toNat < 2 ^ 16
  · simp only [h, ↓reduceIte]; exact ⟨by omega, by omega⟩
  · simp only [h, ↓reduceIte]; exact ⟨by omega, by omega⟩

private theorem toInt_bounds_32 (x : BitVec 32) :
    -2147483648 ≤ x.toInt ∧ x.toInt ≤ 2147483647 := by
  rw [BitVec.toInt_eq_toNat_cond]
  have hlt : x.toNat < 4294967296 := x.isLt
  by_cases h : 2 * x.toNat < 2 ^ 32
  · simp only [h, ↓reduceIte]; exact ⟨by omega, by omega⟩
  · simp only [h, ↓reduceIte]; exact ⟨by omega, by omega⟩

private theorem toInt_signExtend_16_32 (v : BitVec 16) :
    (v.signExtend 32).toInt = v.toInt := by
  change (BitVec.ofInt 32 v.toInt).toInt = v.toInt
  rw [BitVec.toInt_ofInt]
  have ⟨hlo, hhi⟩ := toInt_bounds_16 v
  exact bmod_pow32_eq_self (by omega) (by omega)

private theorem toInt_sshiftRight_32 (x : BitVec 32) (k : Nat) :
    (x.sshiftRight k).toInt = x.toInt / (2 ^ k : Int) := by
  change (BitVec.ofInt 32 (x.toInt >>> k)).toInt = x.toInt / (2 ^ k : Int)
  rw [BitVec.toInt_ofInt, int_shiftRight_eq_ediv]
  have ⟨hlo, hhi⟩ := toInt_bounds_32 x
  have hpow : (1 : Int) ≤ (2 : Int) ^ k := by
    have h1 : (1 : Int) ≤ ↑(2 ^ k : Nat) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    rwa [Int.natCast_pow] at h1
  have hdlo : -2147483648 ≤ x.toInt / ((2 : Int) ^ k) := by
    have h1 : (-2147483648 : Int) * ((2 : Int) ^ k) ≤ x.toInt := by
      have : (-2147483648 : Int) * ((2 : Int) ^ k) ≤ (-2147483648 : Int) * 1 :=
        Int.mul_le_mul_of_nonpos_left (by omega) hpow
      omega
    exact (Int.le_ediv_iff_mul_le (by omega)).2 (by omega)
  have hdhi : x.toInt / ((2 : Int) ^ k) ≤ 2147483647 := by
    have h2 : x.toInt < (2147483648 : Int) * ((2 : Int) ^ k) := by
      have : (2147483648 : Int) * 1 ≤ (2147483648 : Int) * ((2 : Int) ^ k) :=
        Int.mul_le_mul_of_nonneg_left hpow (by omega)
      omega
    have hlt : x.toInt / ((2 : Int) ^ k) < 2147483648 :=
      (Int.ediv_lt_iff_lt_mul (by omega)).2 (by omega)
    omega
  exact bmod_pow32_eq_self hdlo hdhi

private theorem toInt_sshiftRight_16_15 (x : BitVec 16) :
    (x.sshiftRight 15).toInt = x.toInt / 32768 := by
  change (BitVec.ofInt 16 (x.toInt >>> 15)).toInt = x.toInt / 32768
  rw [BitVec.toInt_ofInt, int_shiftRight_eq_ediv]
  have ⟨hlo, hhi⟩ := toInt_bounds_16 x
  exact bmod_pow16_eq_self (by omega) (by omega)

/-! ## 2. Signed Barrett Reduction (`barrett_reduce_element`) -/

/-- Exact 32-bit intermediate `t = value * 20159 + (1 << 25)`. -/
def barrettT (x : Int) : Int :=
  x * BARRETT_MULTIPLIER + BARRETT_HALF_R

/-- Exact arithmetic right shift `t >> 26` (floor division by `2^26`). -/
def barrettQuotient (x : Int) : Int :=
  barrettT x / BARRETT_R

/-- Exact mathematical model of `barrett_reduce_element`. -/
def barrettReduceElement (x : Int) : Int :=
  x - barrettQuotient x * Q

/-- Exact `BitVec 16` / `BitVec 32` word-level model of `barrett_reduce_element`. -/
def barrettReduceElementBV (v : BitVec 16) : BitVec 16 :=
  let t : BitVec 32 := v.signExtend 32 * 20159#32 + 33554432#32
  let q : BitVec 16 := (t.sshiftRight 26).truncate 16
  v - q * 3329#16

/-- All intermediate 32-bit products and sums stay strictly inside `i32` for every `i16` input. -/
theorem barrettT_panic_free (x : Int) (hx : isI16 x) :
    -627016704 ≤ barrettT x ∧ barrettT x ≤ 694105385 ∧ isI32 (barrettT x) := by
  unfold isI16 at hx
  unfold isI32 barrettT BARRETT_MULTIPLIER BARRETT_HALF_R
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Over the full `i16` range, the quotient `t >> 26` lies in `[-10, 10]`. -/
theorem barrettQuotient_bounds_all_i16 (x : Int) (hx : isI16 x) :
    -10 ≤ barrettQuotient x ∧ barrettQuotient x ≤ 10 := by
  unfold isI16 at hx
  unfold barrettQuotient barrettT BARRETT_MULTIPLIER BARRETT_HALF_R BARRETT_R
  exact ⟨by omega, by omega⟩

/-- Exact `i16` panic-freedom boundary for `quotient * FIELD_MODULUS`:
overflow-free in checked `i16` iff `x ∈ [-31625, 31625]` (where `|quotient| ≤ 9`),
strictly wider than upstream's conservative `|x| ≤ 28296` (where `|quotient| ≤ 8`). -/
theorem barrettQuotient_mul_Q_panic_free_iff (x : Int) (hx : isI16 x) :
    isI16 (barrettQuotient x * Q) ↔ -31625 ≤ x ∧ x ≤ 31625 := by
  unfold isI16 at hx ⊢
  unfold barrettQuotient barrettT BARRETT_MULTIPLIER BARRETT_HALF_R BARRETT_R Q
  constructor
  · intro h; exact ⟨by omega, by omega⟩
  · intro h; exact ⟨by omega, by omega⟩

/-- Under upstream's precondition `|x| ≤ 28296`, `|quotient| ≤ 8` and every `i16`/`i32`
operation in `barrett_reduce_element` is strictly overflow-free. -/
theorem barrett_upstream_precond_panic_free (x : Int) (hx : -28296 ≤ x ∧ x ≤ 28296) :
    -8 ≤ barrettQuotient x ∧ barrettQuotient x ≤ 8 ∧
    isI32 (barrettT x) ∧
    isI16 (barrettQuotient x * Q) ∧
    isI16 (barrettReduceElement x) := by
  unfold isI32 isI16 barrettReduceElement barrettQuotient barrettT
    BARRETT_MULTIPLIER BARRETT_HALF_R BARRETT_R Q
  exact ⟨by omega, by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Exact congruence modulo `3329` for every integer `x`. -/
theorem barrettReduceElement_congruent (x : Int) :
    barrettReduceElement x % Q = x % Q := by
  unfold barrettReduceElement Q
  omega

/-- Sharp half-modulus output bound `[-1664, 1664]` for ALL 65,536 `i16` inputs
(strictly tighter than upstream's `[-3328, 3328]` postcondition). -/
theorem barrettReduceElement_tight_bounds (x : Int) (hx : isI16 x) :
    -1664 ≤ barrettReduceElement x ∧ barrettReduceElement x ≤ 1664 := by
  unfold isI16 at hx
  unfold barrettReduceElement barrettQuotient barrettT
    BARRETT_MULTIPLIER BARRETT_HALF_R BARRETT_R Q
  exact ⟨by omega, by omega⟩

/-- Witnessing sharpness of `[-1664, 1664]`: both endpoints are attained. -/
theorem barrettReduceElement_bounds_sharp :
    barrettReduceElement (-1664) = -1664 ∧ barrettReduceElement 1664 = 1664 := by
  decide

/-- Machine-word equivalence: the two's-complement `BitVec 16`/`BitVec 32`
implementation matches `barrettReduceElement` for ALL 65,536 `BitVec 16` inputs
(including wrapping cancellation at `|v| ≥ 31626`). -/
theorem barrettReduceElementBV_toInt_eq (v : BitVec 16) :
    (barrettReduceElementBV v).toInt = barrettReduceElement v.toInt := by
  have ⟨hvlo, hvhi⟩ := toInt_bounds_16 v
  have hse : (v.signExtend 32).toInt = v.toInt := toInt_signExtend_16_32 v
  have ht : (v.signExtend 32 * 20159#32 + 33554432#32).toInt = barrettT v.toInt := by
    unfold barrettT BARRETT_MULTIPLIER BARRETT_HALF_R
    rw [BitVec.toInt_add, BitVec.toInt_mul, hse]
    have hc1 : (20159#32).toInt = 20159 := by decide
    have hc2 : (33554432#32).toInt = 33554432 := by decide
    rw [hc1, hc2]
    have hmul : (v.toInt * 20159).bmod (2 ^ 32) = v.toInt * 20159 :=
      bmod_pow32_eq_self (by omega) (by omega)
    rw [hmul]
    exact bmod_pow32_eq_self (by omega) (by omega)
  have hshift :
      ((v.signExtend 32 * 20159#32 + 33554432#32).sshiftRight 26).toInt =
        barrettQuotient v.toInt := by
    rw [toInt_sshiftRight_32, ht]
    rfl
  have hq :
      (((v.signExtend 32 * 20159#32 + 33554432#32).sshiftRight 26).truncate 16).toInt =
        barrettQuotient v.toInt := by
    let w := (v.signExtend 32 * 20159#32 + 33554432#32).sshiftRight 26
    have hw : w.toInt = barrettQuotient v.toInt := hshift
    have hqb := barrettQuotient_bounds_all_i16 v.toInt ⟨hvlo, hvhi⟩
    change (w.truncate 16).toInt = barrettQuotient v.toInt
    rw [BitVec.toInt_setWidth, Int.bmod_def]
    have hwnat : (w.toNat : Int) % ↑(2 ^ 16 : Nat) = w.toInt % ↑(2 ^ 16 : Nat) := by
      rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_def]
      generalize (w.toNat : Int) = n
      omega
    rw [hwnat, hw]
    generalize barrettQuotient v.toInt = q at hqb ⊢
    omega
  unfold barrettReduceElementBV
  dsimp only
  rw [BitVec.toInt_sub, BitVec.toInt_mul, hq]
  have hQ : (3329#16).toInt = 3329 := by decide
  rw [hQ]
  have hres := barrettReduceElement_tight_bounds v.toInt ⟨hvlo, hvhi⟩
  unfold barrettReduceElement Q at hres ⊢
  generalize barrettQuotient v.toInt = q at hres ⊢
  rw [Int.bmod_def, Int.bmod_def]
  omega

/-! ## 3. Signed Montgomery Reduction & Multiplication (`montgomery_reduce_element`) -/

/-- Exact intermediate `k = (value as i16 as i32) * 62209`. -/
def montK (t : Int) : Int :=
  signedMod16 t * INVERSE_OF_MODULUS_MOD_MONTGOMERY_R

/-- Exact intermediate `k_times_modulus = (k as i16 as i32) * 3329`. -/
def montKTimesQ (t : Int) : Int :=
  signedMod16 (montK t) * Q

/-- Exact intermediate `c = (k_times_modulus >> 16) as i16`. -/
def montC (t : Int) : Int :=
  montKTimesQ t / MONTGOMERY_R

/-- Exact high word `value_high = (value >> 16) as i16`. -/
def montHigh (t : Int) : Int :=
  t / MONTGOMERY_R

/-- Exact mathematical model of `montgomery_reduce_element`. -/
def montgomeryReduceElement (t : Int) : Int :=
  montHigh t - montC t

/-- Exact mathematical model of `montgomery_multiply_fe_by_fer`. -/
def montgomeryMultiplyFeByFer (fe fer : Int) : Int :=
  montgomeryReduceElement (fe * fer)

/-- `k = (value as i16 as i32) * 62209` never overflows `i32` for any input `t`. -/
theorem montK_panic_free (t : Int) :
    -2038464512 ≤ montK t ∧ montK t ≤ 2038402303 ∧ isI32 (montK t) := by
  have h := signedMod16_isI16 t
  unfold isI16 at h
  unfold isI32 montK INVERSE_OF_MODULUS_MOD_MONTGOMERY_R
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- `k_times_modulus = (k as i16 as i32) * 3329` never overflows `i32` for any input `t`. -/
theorem montKTimesQ_panic_free (t : Int) :
    -109084672 ≤ montKTimesQ t ∧ montKTimesQ t ≤ 109081343 ∧ isI32 (montKTimesQ t) := by
  have h := signedMod16_isI16 (montK t)
  unfold isI16 at h
  unfold isI32 montKTimesQ Q
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Exact tight bounds on `c = k_times_modulus >> 16`: `c ∈ [-1665, 1664]`. -/
theorem montC_bounds (t : Int) :
    -1665 ≤ montC t ∧ montC t ≤ 1664 ∧ isI16 (montC t) := by
  have h := montKTimesQ_panic_free t
  unfold isI16 montC MONTGOMERY_R
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Exact algebraic identity: `montgomeryReduceElement t * 2^16 = t - (k as i16) * 3329`. -/
theorem montgomeryReduceElement_exact_identity (t : Int) :
    montgomeryReduceElement t * MONTGOMERY_R = t - signedMod16 (montK t) * Q := by
  have hdiv : (t - montKTimesQ t) % MONTGOMERY_R = 0 := by
    have hk1 : signedMod16 (montK t) % 65536 = montK t % 65536 := signedMod16_mod_eq (montK t)
    have ht1 : signedMod16 t % 65536 = t % 65536 := signedMod16_mod_eq t
    have hmul : (signedMod16 (montK t) * 3329) % 65536 = t % 65536 := by
      calc (signedMod16 (montK t) * 3329) % 65536
          = ((signedMod16 (montK t) % 65536) * (3329 % 65536)) % 65536 := Int.mul_emod _ _ _
        _ = ((montK t % 65536) * (3329 % 65536)) % 65536 := by rw [hk1]
        _ = (montK t * 3329) % 65536 := (Int.mul_emod _ _ _).symm
        _ = (signedMod16 t * (62209 * 3329)) % 65536 := by
              unfold montK INVERSE_OF_MODULUS_MOD_MONTGOMERY_R
              rw [Int.mul_assoc]
        _ = ((signedMod16 t % 65536) * ((62209 * 3329) % 65536)) % 65536 := Int.mul_emod _ _ _
        _ = ((t % 65536) * 1) % 65536 := by rw [ht1]; rfl
        _ = t % 65536 := by rw [Int.mul_one, Int.emod_emod]
    unfold montKTimesQ Q MONTGOMERY_R
    omega
  unfold montKTimesQ Q MONTGOMERY_R at hdiv
  unfold montgomeryReduceElement montHigh montC montKTimesQ Q MONTGOMERY_R
  omega

/-- Exact congruence `mont_reduce t * 2^16 ≡ t (mod 3329)` for all integers `t`. -/
theorem montgomeryReduceElement_congruent (t : Int) :
    (montgomeryReduceElement t * MONTGOMERY_R) % Q = t % Q := by
  rw [montgomeryReduceElement_exact_identity t]
  unfold Q
  omega

/-- Equivalent inverse-R congruence `mont_reduce t ≡ t * 169 (mod 3329)` for all integers `t`. -/
theorem montgomeryReduceElement_congruent_inv (t : Int) :
    montgomeryReduceElement t % Q = (t * MONTGOMERY_R_INV_MOD_Q) % Q := by
  have h1 := montgomeryReduceElement_congruent t
  have hinv : (MONTGOMERY_R * MONTGOMERY_R_INV_MOD_Q) % Q = 1 :=
    montgomery_inv_identities.2
  calc montgomeryReduceElement t % Q
      = ((montgomeryReduceElement t % Q) * ((MONTGOMERY_R * MONTGOMERY_R_INV_MOD_Q) % Q)) % Q := by
          rw [hinv, Int.mul_one, Int.emod_emod]
    _ = (montgomeryReduceElement t * (MONTGOMERY_R * MONTGOMERY_R_INV_MOD_Q)) % Q :=
          (Int.mul_emod _ _ _).symm
    _ = ((montgomeryReduceElement t * MONTGOMERY_R) * MONTGOMERY_R_INV_MOD_Q) % Q := by
          rw [Int.mul_assoc]
    _ = (((montgomeryReduceElement t * MONTGOMERY_R) % Q) * (MONTGOMERY_R_INV_MOD_Q % Q)) % Q :=
          Int.mul_emod _ _ _
    _ = ((t % Q) * (MONTGOMERY_R_INV_MOD_Q % Q)) % Q := by rw [h1]
    _ = (t * MONTGOMERY_R_INV_MOD_Q) % Q := (Int.mul_emod _ _ _).symm

/-- Tight exact output bound `[-4992, 4992]` and panic-freedom under upstream's
general precondition `|t| ≤ 3328 * 2^16` (strictly tighter than upstream's `4993`). -/
theorem montgomeryReduceElement_tight_bounds_general (t : Int)
    (ht : -3328 * MONTGOMERY_R ≤ t ∧ t ≤ 3328 * MONTGOMERY_R) :
    isI32 t ∧ isI16 (montHigh t) ∧ isI16 (montC t) ∧
    -4992 ≤ montgomeryReduceElement t ∧ montgomeryReduceElement t ≤ 4992 ∧
    isI16 (montgomeryReduceElement t) := by
  have hc := montC_bounds t
  have htop : t = 3328 * MONTGOMERY_R → montC t = 0 := by
    intro heq
    subst heq
    unfold montC montKTimesQ montK signedMod16 MONTGOMERY_R
      INVERSE_OF_MODULUS_MOD_MONTGOMERY_R Q
    omega
  unfold MONTGOMERY_R at ht htop
  unfold isI32 isI16 montgomeryReduceElement montHigh MONTGOMERY_R
  have hlo : -4992 ≤ t / 65536 - montC t := by omega
  have hhi : t / 65536 - montC t ≤ 4992 := by
    by_cases hmax : t = 3328 * 65536
    · have hc0 : montC t = 0 := htop hmax
      omega
    · omega
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    hlo, hhi, ⟨by omega, by omega⟩⟩

/-- Witnessing sharpness of `[-4992, 4992]` on `|t| ≤ 3328 * 2^16`. -/
theorem montgomeryReduceElement_bounds_general_sharp :
    montgomeryReduceElement (-3328 * 65536 + 29439) = -4992 ∧
    montgomeryReduceElement (3327 * 65536 + 32768) = 4992 := by
  unfold montgomeryReduceElement montHigh montC montKTimesQ montK signedMod16
    MONTGOMERY_R INVERSE_OF_MODULUS_MOD_MONTGOMERY_R Q
  exact ⟨by omega, by omega⟩

/-- Tight output bound `[-3328, 3328]` under upstream's NTT precondition `|t| ≤ 3328 * 2^15`. -/
theorem montgomeryReduceElement_tight_bounds_half (t : Int)
    (ht : -3328 * 32768 ≤ t ∧ t ≤ 3328 * 32768) :
    -3328 ≤ montgomeryReduceElement t ∧ montgomeryReduceElement t ≤ 3328 := by
  have hc := montC_bounds t
  have htop : t = 1664 * MONTGOMERY_R → montC t = 0 := by
    intro heq
    subst heq
    unfold montC montKTimesQ montK signedMod16 MONTGOMERY_R
      INVERSE_OF_MODULUS_MOD_MONTGOMERY_R Q
    omega
  unfold MONTGOMERY_R at htop
  unfold montgomeryReduceElement montHigh MONTGOMERY_R
  constructor
  · omega
  · by_cases hmax : t = 1664 * 65536
    · have hc0 : montC t = 0 := htop hmax
      omega
    · omega

private theorem abs_mul_le_of_bounds {a b A B : Int}
    (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) (hA : 0 ≤ A) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  by_cases hbn : 0 ≤ b
  · have h1 : (-A) * b ≤ a * b := Int.mul_le_mul_of_nonneg_right ha.1 hbn
    have h2 : a * b ≤ A * b := Int.mul_le_mul_of_nonneg_right ha.2 hbn
    have h3 : A * b ≤ A * B := Int.mul_le_mul_of_nonneg_left hb.2 hA
    have h4 : (-A) * B ≤ (-A) * b := Int.mul_le_mul_of_nonpos_left (by omega) hb.2
    constructor
    · calc -(A * B) = (-A) * B := (Int.neg_mul A B).symm
        _ ≤ (-A) * b := h4
        _ ≤ a * b := h1
    · exact Int.le_trans h2 h3
  · have hbneg : b ≤ 0 := by omega
    have h1 : A * b ≤ a * b := Int.mul_le_mul_of_nonpos_right ha.2 hbneg
    have h2 : a * b ≤ (-A) * b := Int.mul_le_mul_of_nonpos_right ha.1 hbneg
    have h3 : A * (-B) ≤ A * b := Int.mul_le_mul_of_nonneg_left hb.1 hA
    have h4 : (-A) * b ≤ (-A) * (-B) := Int.mul_le_mul_of_nonpos_left (by omega) hb.1
    constructor
    · calc -(A * B) = A * (-B) := (Int.mul_neg A B).symm
        _ ≤ A * b := h3
        _ ≤ a * b := h1
    · calc a * b ≤ (-A) * b := h2
        _ ≤ (-A) * (-B) := h4
        _ = A * B := Int.neg_mul_neg A B

/-- Full panic-freedom, congruence, and sharp `[-2496, 2496]` output bound for
`montgomery_multiply_fe_by_fer(fe, fer)` with `fe ∈ i16` and `|fer| ≤ 1664`. -/
theorem montgomeryMultiplyFeByFer_spec (fe fer : Int)
    (hfe : isI16 fe) (hfer : -1664 ≤ fer ∧ fer ≤ 1664) :
    isI32 (fe * fer) ∧
    -2496 ≤ montgomeryMultiplyFeByFer fe fer ∧ montgomeryMultiplyFeByFer fe fer ≤ 2496 ∧
    -3328 ≤ montgomeryMultiplyFeByFer fe fer ∧ montgomeryMultiplyFeByFer fe fer ≤ 3328 ∧
    (montgomeryMultiplyFeByFer fe fer * MONTGOMERY_R) % Q = (fe * fer) % Q ∧
    montgomeryMultiplyFeByFer fe fer % Q = (fe * fer * MONTGOMERY_R_INV_MOD_Q) % Q := by
  have hprod : -54525952 ≤ fe * fer ∧ fe * fer ≤ 54525952 := by
    unfold isI16 at hfe
    have h := abs_mul_le_of_bounds (A := 32768) (B := 1664)
      ⟨hfe.1, by omega⟩ hfer (by omega)
    exact ⟨by omega, by omega⟩
  have hc := montC_bounds (fe * fer)
  have htop : fe * fer = 832 * MONTGOMERY_R → montC (fe * fer) = 0 := by
    intro heq
    rw [heq]
    unfold montC montKTimesQ montK signedMod16 MONTGOMERY_R
      INVERSE_OF_MODULUS_MOD_MONTGOMERY_R Q
    omega
  have hlo : -2496 ≤ montgomeryMultiplyFeByFer fe fer := by
    unfold montgomeryMultiplyFeByFer montgomeryReduceElement montHigh MONTGOMERY_R
    omega
  have hhi : montgomeryMultiplyFeByFer fe fer ≤ 2496 := by
    unfold MONTGOMERY_R at htop
    unfold montgomeryMultiplyFeByFer montgomeryReduceElement montHigh MONTGOMERY_R
    by_cases hmax : fe * fer = 832 * 65536
    · have hc0 : montC (fe * fer) = 0 := htop hmax
      omega
    · omega
  exact ⟨⟨by omega, by omega⟩, hlo, hhi, by omega, by omega,
    montgomeryReduceElement_congruent (fe * fer),
    montgomeryReduceElement_congruent_inv (fe * fer)⟩

/-! ## 4. Branchless Canonicalization (`cond_subtract_3329` & `to_unsigned_representative`) -/

private theorem sshiftRight_15_eq (x : BitVec 16) :
    x.sshiftRight 15 = if x.toInt < 0 then BitVec.allOnes 16 else 0#16 := by
  apply BitVec.eq_of_toInt_eq
  rw [toInt_sshiftRight_16_15]
  have ⟨hlo, hhi⟩ := toInt_bounds_16 x
  by_cases h : x.toInt < 0
  · simp only [h, ↓reduceIte]
    have hall : (BitVec.allOnes 16).toInt = -1 := by decide
    rw [hall]
    omega
  · simp only [h, ↓reduceIte]
    have hz : (0#16).toInt = 0 := by decide
    rw [hz]
    omega

/-- Branchless mask implementation of `cond_subtract_3329`
(`libcrux-ml-kem/src/vector/avx2/arithmetic.rs:140-179`). -/
def condSubtract3329Branchless (x : BitVec 16) : BitVec 16 :=
  let d := x - 3329#16
  let signMask := d.sshiftRight 15
  d + (signMask &&& 3329#16)

/-- Reference conditional specification of `cond_subtract_3329`
(`libcrux-ml-kem/src/vector/portable/arithmetic.rs:234-236`). -/
def condSubtract3329Spec (x : BitVec 16) : BitVec 16 :=
  if 3329 ≤ x.toInt then x - 3329#16 else x

/-- Branchless mask equivalence for `cond_subtract_3329` whenever `x - 3329` does not
underflow `i16` (`x ≥ -29439`, which strictly covers upstream's `|x| ≤ 4095`). -/
theorem condSubtract3329_branchless_eq (x : BitVec 16) (hx : -29439 ≤ x.toInt) :
    condSubtract3329Branchless x = condSubtract3329Spec x := by
  have ⟨_, hhi⟩ := toInt_bounds_16 x
  have hd : (x - 3329#16).toInt = x.toInt - 3329 := by
    rw [BitVec.toInt_sub]
    have hq : (3329#16).toInt = 3329 := by decide
    rw [hq]
    exact bmod_pow16_eq_self (by omega) (by omega)
  unfold condSubtract3329Branchless condSubtract3329Spec
  dsimp only
  rw [sshiftRight_15_eq, hd]
  by_cases hge : 3329 ≤ x.toInt
  · have hnotlt : ¬ (x.toInt - 3329 < 0) := by omega
    simp only [hnotlt, hge, ↓reduceIte, zero_and_c, add_zero_c]
  · have hlt : x.toInt - 3329 < 0 := by omega
    simp only [hlt, hge, ↓reduceIte, allOnes_and_c]
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_add, hd]
    have hq : (3329#16).toInt = 3329 := by decide
    rw [hq]
    have hsum : x.toInt - 3329 + 3329 = x.toInt := by omega
    rw [hsum]
    exact bmod_pow16_eq_self (by omega) (by omega)

/-- Canonical range `[0, 3328]` and congruence mod `3329` for `cond_subtract_3329`
on all `x ∈ [0, 6657]` (covering upstream's `[0, 4095]`). -/
theorem condSubtract3329_canonical (x : BitVec 16) (hx : 0 ≤ x.toInt ∧ x.toInt ≤ 6657) :
    0 ≤ (condSubtract3329Branchless x).toInt ∧
    (condSubtract3329Branchless x).toInt ≤ 3328 ∧
    (condSubtract3329Branchless x).toInt % Q = x.toInt % Q := by
  rw [condSubtract3329_branchless_eq x (by omega)]
  unfold condSubtract3329Spec Q
  by_cases hge : 3329 ≤ x.toInt
  · simp only [hge, ↓reduceIte]
    have hsub : (x - 3329#16).toInt = x.toInt - 3329 := by
      rw [BitVec.toInt_sub]
      have hq : (3329#16).toInt = 3329 := by decide
      rw [hq]
      exact bmod_pow16_eq_self (by omega) (by omega)
    rw [hsub]
    exact ⟨by omega, by omega, by omega⟩
  · simp only [hge, ↓reduceIte]
    exact ⟨hx.1, by omega, trivial⟩

/-- Exact branchless model of `to_unsigned_representative`
(`libcrux-ml-kem/src/vector/portable/arithmetic.rs:528-552`). -/
def toUnsignedRep (a : BitVec 16) : BitVec 16 :=
  let t := a.sshiftRight 15
  let fm := t &&& 3329#16
  a + fm

/-- Mathematical conditional specification of `to_unsigned_representative`. -/
def toUnsignedRepSpec (a : BitVec 16) : BitVec 16 :=
  if a.toInt < 0 then a + 3329#16 else a

/-- Exact branchless mask equivalence for `to_unsigned_representative` on ALL 65,536 `BitVec 16` values. -/
theorem toUnsignedRep_branchless_eq (a : BitVec 16) :
    toUnsignedRep a = toUnsignedRepSpec a := by
  unfold toUnsignedRep toUnsignedRepSpec
  dsimp only
  rw [sshiftRight_15_eq]
  by_cases h : a.toInt < 0
  · simp only [h, ↓reduceIte, allOnes_and_c]
  · simp only [h, ↓reduceIte, zero_and_c, add_zero_c]

/-- Signed `i16` panic-freedom of `a + fm` in `to_unsigned_representative` for ALL 65,536 `i16` inputs. -/
theorem toUnsignedRep_panic_free (a : BitVec 16) :
    isI16 (a.toInt + if a.toInt < 0 then Q else 0) := by
  have ⟨hlo, hhi⟩ := toInt_bounds_16 a
  unfold isI16 Q
  by_cases h : a.toInt < 0
  · simp only [h, ↓reduceIte]; exact ⟨by omega, by omega⟩
  · simp only [h, ↓reduceIte]; exact ⟨by omega, by omega⟩

/-- Canonical range `[0, 3328]`, exact congruence mod `3329`, and equality to `a.toInt % 3329`
for `to_unsigned_representative` on upstream's domain `|a| ≤ 3328`. -/
theorem toUnsignedRep_canonical (a : BitVec 16) (ha : -3328 ≤ a.toInt ∧ a.toInt ≤ 3328) :
    0 ≤ (toUnsignedRep a).toInt ∧
    (toUnsignedRep a).toInt ≤ 3328 ∧
    (toUnsignedRep a).toInt % Q = a.toInt % Q ∧
    (toUnsignedRep a).toInt = a.toInt % Q := by
  rw [toUnsignedRep_branchless_eq]
  unfold toUnsignedRepSpec Q
  by_cases h : a.toInt < 0
  · simp only [h, ↓reduceIte]
    have hadd : (a + 3329#16).toInt = a.toInt + 3329 := by
      rw [BitVec.toInt_add]
      have hq : (3329#16).toInt = 3329 := by decide
      rw [hq]
      exact bmod_pow16_eq_self (by omega) (by omega)
    rw [hadd]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · simp only [h, ↓reduceIte]
    exact ⟨by omega, ha.2, trivial, by omega⟩

/-! ## 5. End-to-End Composition Theorems -/

/-- `barrett_reduce_element` followed by `to_unsigned_representative` yields the unique
canonical representative `x % 3329 ∈ [0, 3328]` for every `i16` input. -/
theorem barrett_then_toUnsignedRep_canonical (x : Int) (hx : isI16 x) :
    let b := BitVec.ofInt 16 (barrettReduceElement x)
    0 ≤ (toUnsignedRep b).toInt ∧
    (toUnsignedRep b).toInt ≤ 3328 ∧
    (toUnsignedRep b).toInt = x % Q := by
  dsimp only
  have hb := barrettReduceElement_tight_bounds x hx
  have hbi : (BitVec.ofInt 16 (barrettReduceElement x)).toInt = barrettReduceElement x := by
    rw [BitVec.toInt_ofInt]
    exact bmod_pow16_eq_self (by omega) (by omega)
  have hcan := toUnsignedRep_canonical (BitVec.ofInt 16 (barrettReduceElement x))
    ⟨by omega, by omega⟩
  have hcong := barrettReduceElement_congruent x
  refine ⟨hcan.1, hcan.2.1, ?_⟩
  rw [hcan.2.2.2, hbi, hcong]

/-- `montgomery_multiply_fe_by_fer` followed by `to_unsigned_representative` yields the unique
canonical representative `(fe * fer * 169) % 3329 ∈ [0, 3328]`. -/
theorem montgomeryMul_then_toUnsignedRep_canonical (fe fer : Int)
    (hfe : isI16 fe) (hfer : -1664 ≤ fer ∧ fer ≤ 1664) :
    let m := BitVec.ofInt 16 (montgomeryMultiplyFeByFer fe fer)
    0 ≤ (toUnsignedRep m).toInt ∧
    (toUnsignedRep m).toInt ≤ 3328 ∧
    (toUnsignedRep m).toInt = (fe * fer * MONTGOMERY_R_INV_MOD_Q) % Q := by
  dsimp only
  have hm := montgomeryMultiplyFeByFer_spec fe fer hfe hfer
  have hmi : (BitVec.ofInt 16 (montgomeryMultiplyFeByFer fe fer)).toInt =
      montgomeryMultiplyFeByFer fe fer := by
    rw [BitVec.toInt_ofInt]
    exact bmod_pow16_eq_self (by omega) (by omega)
  have hcan := toUnsignedRep_canonical (BitVec.ofInt 16 (montgomeryMultiplyFeByFer fe fer))
    ⟨by omega, by omega⟩
  refine ⟨hcan.1, hcan.2.1, ?_⟩
  rw [hcan.2.2.2, hmi, hm.2.2.2.2.2.2]

end LibcruxVerify.MlKemArithmetic
