-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

import CompositionalGridSynth.Grid

/-!
# Spatial, Histogram, Area, and Palette Invariants

Constructive finite-sum, color-histogram, foreground-mass, area, shape, and
distinct-palette invariants for 2D grid synthesis pruning (`0` `sorryAx`,
`0` `Classical.choice`).
-/

namespace CompositionalGridSynth

/-- Finite sum `f 0 + f 1 + ... + f (n - 1)`. -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_congr {n : Nat} {f1 f2 : Nat → Nat}
    (h : ∀ i, i < n → f1 i = f2 i) :
    sumRange n f1 = sumRange n f2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumRange, ih]

theorem sumRange_add (n : Nat) (f1 f2 : Nat → Nat) :
    sumRange n (fun i => f1 i + f2 i) = sumRange n f1 + sumRange n f2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_le {n : Nat} {f1 f2 : Nat → Nat}
    (h : ∀ i, i < n → f1 i ≤ f2 i) :
    sumRange n f1 ≤ sumRange n f2 := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumRange]
    have hprev := ih (fun i hi => h i (by omega))
    have hk := h k (by omega)
    omega

theorem sumRange_succ_left (n : Nat) (f : Nat → Nat) :
    f 0 + sumRange n (fun i => f (i + 1)) = sumRange (n + 1) f := by
  induction n with
  | zero =>
    simp only [sumRange]
    omega
  | succ k ih =>
    simp only [sumRange] at ih ⊢
    omega

/-- Reversing the summation index over `[0, n)` preserves any finite sum. -/
theorem sumRange_rev (n : Nat) (f : Nat → Nat) :
    sumRange n (fun i => f (n - 1 - i)) = sumRange n f := by
  induction n generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, Nat.add_sub_cancel]
    have hshift : sumRange k (fun i => f (k - i)) =
        sumRange k (fun i => f ((k - 1 - i) + 1)) := by
      apply sumRange_congr
      intro i hi
      have hidx : k - i = (k - 1 - i) + 1 := by omega
      rw [hidx]
    rw [hshift, ih (fun j => f (j + 1))]
    have hcomm : sumRange k (fun j => f (j + 1)) + f (k - k) =
        f 0 + sumRange k (fun j => f (j + 1)) := by
      have hkk : k - k = 0 := Nat.sub_self k
      rw [hkk]
      omega
    rw [hcomm, sumRange_succ_left]
    rfl

/-- Discrete Fubini theorem: swapping nested finite sums over `H x W`. -/
theorem sumRange_comm (h w : Nat) (f : Nat → Nat → Nat) :
    sumRange h (fun r => sumRange w (fun c => f r c)) =
      sumRange w (fun c => sumRange h (fun r => f r c)) := by
  induction h with
  | zero =>
    simp only [sumRange]
    exact (sumRange_zero w).symm
  | succ k ih =>
    simp only [sumRange]
    rw [ih, ← sumRange_add]

theorem sumRange_pos_iff (n : Nat) (f : Nat → Nat) :
    0 < sumRange n f ↔ ∃ i, i < n ∧ 0 < f i := by
  induction n with
  | zero =>
    simp only [sumRange]
    constructor
    · intro h
      omega
    · intro ⟨_, hi, _⟩
      omega
  | succ k ih =>
    simp only [sumRange]
    constructor
    · intro hpos
      if hfk : 0 < f k then
        exact ⟨k, by omega, hfk⟩
      else
        have hsum : 0 < sumRange k f := by omega
        obtain ⟨i, hi, hfi⟩ := ih.mp hsum
        exact ⟨i, by omega, hfi⟩
    · intro ⟨i, hi, hfi⟩
      if hlt : i < k then
        have hsum : 0 < sumRange k f := ih.mpr ⟨i, hlt, hfi⟩
        omega
      else
        have heq : i = k := by omega
        subst heq
        omega

/-- Weighted additive statistic over all in-bounds cells of `g`. -/
def sumGrid (w : Nat → Nat) (g : Grid) : Nat :=
  sumRange g.height (fun r => sumRange g.width (fun c => w (g.cell r c)))

/-- Unified invariance of any cell statistic `sumGrid w` across all 8 `D4` isometries. -/
theorem sumGrid_applyD4Code (swap negR negC : Bool) (w : Nat → Nat) (g : Grid) :
    sumGrid w (applyD4Code swap negR negC g) = sumGrid w g := by
  cases swap with
  | false =>
    unfold sumGrid applyD4Code
    change
      sumRange g.height (fun r =>
        sumRange g.width (fun c =>
          w ((Grid.ofFn g.height g.width (fun r' c' =>
            g.cell (cond negR (g.height - 1 - r') r')
                   (cond negC (g.width - 1 - c') c'))).cell r c))) =
      sumRange g.height (fun r => sumRange g.width (fun c => w (g.cell r c)))
    have hin :
        sumRange g.height (fun r =>
          sumRange g.width (fun c =>
            w ((Grid.ofFn g.height g.width (fun r' c' =>
              g.cell (cond negR (g.height - 1 - r') r')
                     (cond negC (g.width - 1 - c') c'))).cell r c))) =
        sumRange g.height (fun r =>
          sumRange g.width (fun c =>
            w (g.cell (cond negR (g.height - 1 - r) r)
                      (cond negC (g.width - 1 - c) c)))) := by
      apply sumRange_congr
      intro r hr
      apply sumRange_congr
      intro c hc
      rw [Grid.cell_ofFn_in _ hr hc]
    rw [hin]
    have hcol :
        sumRange g.height (fun r =>
          sumRange g.width (fun c =>
            w (g.cell (cond negR (g.height - 1 - r) r)
                      (cond negC (g.width - 1 - c) c)))) =
        sumRange g.height (fun r =>
          sumRange g.width (fun c =>
            w (g.cell (cond negR (g.height - 1 - r) r) c))) := by
      apply sumRange_congr
      intro r _
      cases negC with
      | false => rfl
      | true => exact sumRange_rev g.width (fun c => w (g.cell (cond negR (g.height - 1 - r) r) c))
    rw [hcol]
    cases negR with
    | false => rfl
    | true => exact sumRange_rev g.height (fun r => sumRange g.width (fun c => w (g.cell r c)))
  | true =>
    unfold sumGrid applyD4Code
    change
      sumRange g.width (fun r =>
        sumRange g.height (fun c =>
          w ((Grid.ofFn g.width g.height (fun r' c' =>
            g.cell (cond negR (g.height - 1 - c') c')
                   (cond negC (g.width - 1 - r') r'))).cell r c))) =
      sumRange g.height (fun r => sumRange g.width (fun c => w (g.cell r c)))
    have hin :
        sumRange g.width (fun r =>
          sumRange g.height (fun c =>
            w ((Grid.ofFn g.width g.height (fun r' c' =>
              g.cell (cond negR (g.height - 1 - c') c')
                     (cond negC (g.width - 1 - r') r'))).cell r c))) =
        sumRange g.width (fun r =>
          sumRange g.height (fun c =>
            w (g.cell (cond negR (g.height - 1 - c) c)
                      (cond negC (g.width - 1 - r) r)))) := by
      apply sumRange_congr
      intro r hr
      apply sumRange_congr
      intro c hc
      rw [Grid.cell_ofFn_in _ hr hc]
    rw [hin, sumRange_comm]
    have hcol :
        sumRange g.height (fun c =>
          sumRange g.width (fun r =>
            w (g.cell (cond negR (g.height - 1 - c) c)
                      (cond negC (g.width - 1 - r) r)))) =
        sumRange g.height (fun c =>
          sumRange g.width (fun r =>
            w (g.cell (cond negR (g.height - 1 - c) c) r))) := by
      apply sumRange_congr
      intro c _
      cases negC with
      | false => rfl
      | true => exact sumRange_rev g.width (fun r => w (g.cell (cond negR (g.height - 1 - c) c) r))
    rw [hcol]
    cases negR with
    | false => rfl
    | true => exact sumRange_rev g.height (fun c => sumRange g.width (fun r => w (g.cell c r)))

/-- Exact count (histogram entry) of cells with value `color` in `g`. -/
def colorCount (color : Nat) (g : Grid) : Nat :=
  sumGrid (fun v => cond (v == color) 1 0) g

/-- Count of nonzero foreground cells in `g`. -/
def nonzeroCount (g : Grid) : Nat :=
  sumGrid (fun v => cond (v == 0) 0 1) g

theorem colorCount_rot90 (color : Nat) (g : Grid) :
    colorCount color (rot90Grid g) = colorCount color g :=
  sumGrid_applyD4Code true true false _ g

theorem colorCount_rot180 (color : Nat) (g : Grid) :
    colorCount color (rot180Grid g) = colorCount color g :=
  sumGrid_applyD4Code false true true _ g

theorem colorCount_rot270 (color : Nat) (g : Grid) :
    colorCount color (rot270Grid g) = colorCount color g :=
  sumGrid_applyD4Code true false true _ g

theorem colorCount_flipH (color : Nat) (g : Grid) :
    colorCount color (flipHGrid g) = colorCount color g :=
  sumGrid_applyD4Code false false true _ g

theorem colorCount_flipV (color : Nat) (g : Grid) :
    colorCount color (flipVGrid g) = colorCount color g :=
  sumGrid_applyD4Code false true false _ g

theorem colorCount_transpose (color : Nat) (g : Grid) :
    colorCount color (transposeGrid g) = colorCount color g :=
  sumGrid_applyD4Code true false false _ g

theorem nonzeroCount_applyD4Code (swap negR negC : Bool) (g : Grid) :
    nonzeroCount (applyD4Code swap negR negC g) = nonzeroCount g :=
  sumGrid_applyD4Code swap negR negC _ g

/-- Every `D4` spatial isometry preserves `Grid.area` (`height * width`). -/
theorem isometry_area_invariant (swap negR negC : Bool) (g : Grid) :
    (applyD4Code swap negR negC g).area = g.area := by
  cases swap <;> simp [applyD4Code, Grid.area, Nat.mul_comm]

/-- Masking to a single color never increases the count of nonzero foreground cells. -/
theorem maskColor_nonzero_le (c : Nat) (g : Grid) :
    nonzeroCount (maskColorGrid c g) ≤ nonzeroCount g := by
  unfold nonzeroCount sumGrid maskColorGrid
  simp only [Grid.height_map, Grid.width_map]
  apply sumRange_le
  intro r hr
  apply sumRange_le
  intro col hc
  rw [Grid.cell_map_in _ g hr hc]
  cases hv0 : (g.cell r col == 0) with
  | true =>
    dsimp only [cond]
    have hz : g.cell r col = 0 := (nat_beq_eq_true_iff _ _).mp hv0
    rw [hz]
    cases hc0 : (0 == c) with
    | false => exact Nat.le_refl 0
    | true =>
      dsimp only [cond]
      have hcz : 0 = c := (nat_beq_eq_true_iff _ _).mp hc0
      rw [← hcz, nat_beq_self]
      exact Nat.le_refl 0
  | false =>
    cases ((cond (g.cell r col == c) c 0) == 0) <;> dsimp only [cond] <;> omega

/-- Recoloring any nonzero source color never increases the nonzero cell count. -/
theorem recolor_nonzero_le {src : Nat} (hsrc : src ≠ 0) (dst : Nat) (g : Grid) :
    nonzeroCount (recolorGrid src dst g) ≤ nonzeroCount g := by
  unfold nonzeroCount sumGrid recolorGrid
  simp only [Grid.height_map, Grid.width_map]
  apply sumRange_le
  intro r hr
  apply sumRange_le
  intro col hc
  rw [Grid.cell_map_in _ g hr hc]
  cases hv0 : (g.cell r col == 0) with
  | true =>
    dsimp only [cond]
    have hz : g.cell r col = 0 := (nat_beq_eq_true_iff _ _).mp hv0
    rw [hz, nat_beq_eq_false_of_ne hsrc.symm]
    exact Nat.le_refl 0
  | false =>
    cases ((cond (g.cell r col == src) dst (g.cell r col)) == 0) <;> dsimp only [cond] <;> omega

/-- Dimension compatibility up to `D4` orientation (`(H, W)` or `(W, H)`). -/
def shapeCompatible (src dst : Grid) : Bool :=
  ((dst.height == src.height) && (dst.width == src.width)) ||
  ((dst.height == src.width) && (dst.width == src.height))

theorem shapeCompatible_refl (g : Grid) : shapeCompatible g g = true := by
  unfold shapeCompatible
  rw [nat_beq_self g.height, nat_beq_self g.width]
  rfl

theorem shapeCompatible_symm (g1 g2 : Grid) :
    shapeCompatible g1 g2 = shapeCompatible g2 g1 := by
  apply Bool.eq_iff_iff.mpr
  simp only [shapeCompatible, Bool.or_eq_true, Bool.and_eq_true, nat_beq_eq_true_iff]
  constructor
  · intro h
    rcases h with ⟨hh, hw⟩ | ⟨hh, hw⟩
    · exact Or.inl ⟨hh.symm, hw.symm⟩
    · exact Or.inr ⟨hw.symm, hh.symm⟩
  · intro h
    rcases h with ⟨hh, hw⟩ | ⟨hh, hw⟩
    · exact Or.inl ⟨hh.symm, hw.symm⟩
    · exact Or.inr ⟨hw.symm, hh.symm⟩

theorem shapeCompatible_trans {g1 g2 g3 : Grid}
    (h12 : shapeCompatible g1 g2 = true)
    (h23 : shapeCompatible g2 g3 = true) :
    shapeCompatible g1 g3 = true := by
  simp only [shapeCompatible, Bool.or_eq_true, Bool.and_eq_true, nat_beq_eq_true_iff] at h12 h23 ⊢
  rcases h12 with ⟨hh12, hw12⟩ | ⟨hh12, hw12⟩ <;>
  rcases h23 with ⟨hh23, hw23⟩ | ⟨hh23, hw23⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩

theorem shapeCompatible_applyD4Code (swap negR negC : Bool) (g : Grid) :
    shapeCompatible g (applyD4Code swap negR negC g) = true := by
  cases swap <;>
  · unfold shapeCompatible applyD4Code
    dsimp only [cond, Grid.height_ofFn, Grid.width_ofFn]
    rw [nat_beq_self g.height, nat_beq_self g.width]
    simp

theorem shapeCompatible_map (f : Nat → Nat) (g : Grid) :
    shapeCompatible g (Grid.map f g) = true := by
  unfold shapeCompatible Grid.map
  dsimp only [Grid.height_ofFn, Grid.width_ofFn]
  rw [nat_beq_self g.height, nat_beq_self g.width]
  rfl

/-!
## Constructive Distinct-Color Palette Bound (`paletteBound`)
-/

def rangeUp : Nat → List Nat
  | 0 => []
  | n + 1 => n :: rangeUp n

theorem mem_rangeUp_iff (i n : Nat) : i ∈ rangeUp n ↔ i < n := by
  induction n with
  | zero =>
    simp only [rangeUp, List.not_mem_nil, false_iff]
    omega
  | succ k ih =>
    simp only [rangeUp, List.mem_cons, ih]
    constructor
    · intro h
      rcases h with rfl | hlt <;> omega
    · intro hlt
      if hik : i < k then
        exact Or.inr hik
      else
        exact Or.inl (by omega)

def concatMap {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ concatMap f xs

def hasNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || hasNat x ys

theorem hasNat_append (x : Nat) (l1 l2 : List Nat) :
    hasNat x (l1 ++ l2) = (hasNat x l1 || hasNat x l2) := by
  induction l1 with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.cons_append, hasNat, ih, Bool.or_assoc]

theorem hasNat_eq_true_iff (x : Nat) (xs : List Nat) :
    hasNat x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [hasNat]
  | cons y ys ih =>
    simp only [hasNat, Bool.or_eq_true, nat_beq_eq_true_iff, ih, List.mem_cons]

theorem hasNat_map_of_hasNat (f : Nat → Nat) {x : Nat} {xs : List Nat}
    (h : hasNat x xs = true) :
    hasNat (f x) (xs.map f) = true := by
  induction xs with
  | nil => simp [hasNat] at h
  | cons y ys ih =>
    simp only [hasNat, Bool.or_eq_true, nat_beq_eq_true_iff] at h
    simp only [List.map, hasNat, Bool.or_eq_true, nat_beq_eq_true_iff]
    rcases h with rfl | hmem
    · exact Or.inl rfl
    · exact Or.inr (ih hmem)

def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let rest := dedupNat xs
    cond (hasNat x rest) rest (x :: rest)

theorem hasNat_dedupNat (x : Nat) (xs : List Nat) :
    hasNat x (dedupNat xs) = hasNat x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    simp only [dedupNat]
    cases hy : hasNat y (dedupNat ys) with
    | true =>
      dsimp only [cond]
      rw [ih x]
      have hy' : hasNat y ys = true := by rw [← ih y]; exact hy
      cases hxy : (x == y) with
      | false =>
        rw [hasNat, hxy, Bool.false_or]
      | true =>
        have heq : x = y := (nat_beq_eq_true_iff _ _).mp hxy
        subst heq
        rw [hasNat, nat_beq_self, Bool.true_or, hy']
    | false =>
      dsimp only [cond]
      rw [hasNat, hasNat, ih x]

/-- Applying any function `f : Nat -> Nat` never increases distinct value count. -/
theorem dedupNat_map_length_le (f : Nat → Nat) (xs : List Nat) :
    (dedupNat (xs.map f)).length ≤ (dedupNat xs).length := by
  induction xs with
  | nil => simp [dedupNat]
  | cons x xs ih =>
    simp only [List.map, dedupNat]
    cases hx : hasNat x (dedupNat xs) with
    | true =>
      have hxin : hasNat x xs = true := by rw [← hasNat_dedupNat]; exact hx
      have hfx : hasNat (f x) (xs.map f) = true := hasNat_map_of_hasNat f hxin
      have hfx_dedup : hasNat (f x) (dedupNat (xs.map f)) = true := by
        rw [hasNat_dedupNat]
        exact hfx
      rw [hfx_dedup]
      exact ih
    | false =>
      dsimp only [cond]
      simp only [List.length_cons]
      cases hasNat (f x) (dedupNat (xs.map f)) <;> dsimp only [cond, List.length_cons] <;> omega

inductive NoDupNat : List Nat → Prop where
  | nil : NoDupNat []
  | cons {x : Nat} {xs : List Nat} : hasNat x xs = false → NoDupNat xs → NoDupNat (x :: xs)

theorem noDupNat_dedupNat (xs : List Nat) : NoDupNat (dedupNat xs) := by
  induction xs with
  | nil => exact NoDupNat.nil
  | cons x xs ih =>
    simp only [dedupNat]
    cases hx : hasNat x (dedupNat xs) with
    | true => exact ih
    | false => exact NoDupNat.cons hx ih

def removeNat (target : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => cond (target == y) ys (y :: removeNat target ys)

theorem hasNat_removeNat_other {target z : Nat} (hne : z ≠ target) (ys : List Nat)
    (hnd : NoDupNat ys) :
    hasNat z (removeNat target ys) = hasNat z ys := by
  induction hnd with
  | nil => rfl
  | @cons y rest hy hrest ih =>
    simp only [removeNat]
    cases hty : (target == y) with
    | true =>
      dsimp only [cond]
      have heq : target = y := (nat_beq_eq_true_iff _ _).mp hty
      subst heq
      rw [hasNat, nat_beq_eq_false_of_ne hne]
      rfl
    | false =>
      dsimp only [cond]
      simp only [hasNat, ih]

theorem hasNat_removeNat_self (target : Nat) (ys : List Nat) (hnd : NoDupNat ys) :
    hasNat target (removeNat target ys) = false := by
  induction hnd with
  | nil => rfl
  | @cons y rest hy hrest ih =>
    simp only [removeNat]
    cases hty : (target == y) with
    | true =>
      dsimp only [cond]
      have heq : target = y := (nat_beq_eq_true_iff _ _).mp hty
      subst heq
      exact hy
    | false =>
      dsimp only [cond]
      simp only [hasNat, hty, ih]
      rfl

theorem noDupNat_removeNat (target : Nat) (ys : List Nat) (hnd : NoDupNat ys) :
    NoDupNat (removeNat target ys) := by
  induction hnd with
  | nil => exact NoDupNat.nil
  | @cons y rest hy hrest ih =>
    simp only [removeNat]
    cases hty : (target == y) with
    | true => exact hrest
    | false =>
      dsimp only [cond]
      have hne : y ≠ target := fun heq =>
        nat_ne_of_beq_eq_false hty heq.symm
      apply NoDupNat.cons _ ih
      rw [hasNat_removeNat_other hne rest hrest]
      exact hy

theorem length_removeNat_add_one {target : Nat} {ys : List Nat}
    (hin : hasNat target ys = true) :
    (removeNat target ys).length + 1 = ys.length := by
  induction ys with
  | nil => simp [hasNat] at hin
  | cons y rest ih =>
    simp only [removeNat]
    cases hty : (target == y) with
    | true => rfl
    | false =>
      dsimp only [cond]
      simp only [hasNat, hty, Bool.false_or] at hin
      simp only [List.length_cons]
      have hlen := ih hin
      omega

theorem noDupNat_length_le {l1 l2 : List Nat}
    (hnd1 : NoDupNat l1) (hnd2 : NoDupNat l2)
    (hsub : ∀ x, hasNat x l1 = true → hasNat x l2 = true) :
    l1.length ≤ l2.length := by
  induction hnd1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | @cons x xs hx hxs ih =>
    have hxl2 : hasNat x l2 = true := hsub x (by rw [hasNat, nat_beq_self]; rfl)
    have hlen : (removeNat x l2).length + 1 = l2.length := length_removeNat_add_one hxl2
    have hnd2' : NoDupNat (removeNat x l2) := noDupNat_removeNat x l2 hnd2
    have hsub' : ∀ z, hasNat z xs = true → hasNat z (removeNat x l2) = true := by
      intro z hz
      have hne : z ≠ x := by
        intro heq
        subst heq
        rw [hx] at hz
        contradiction
      rw [hasNat_removeNat_other hne l2 hnd2]
      exact hsub z (by rw [hasNat, hz, Bool.or_true])
    have hih := ih hnd2' hsub'
    simp only [List.length_cons]
    omega

/-- Flatten all in-bounds cell values of `g` into a finite list. -/
def gridCells (g : Grid) : List Nat :=
  concatMap (fun r => (rangeUp g.width).map (fun c => g.cell r c)) (rangeUp g.height)

/-- Number of distinct cell colors present in `g`. -/
def distinctColors (g : Grid) : Nat :=
  (dedupNat (gridCells g)).length

/-- Over-approximating distinct-palette reachability bound `distinctColors dst <= distinctColors src`. -/
def paletteBound (src dst : Grid) : Bool :=
  decide (distinctColors dst ≤ distinctColors src)

private theorem concatMap_map_rangeUp (rs cs : List Nat) (f : Nat → Nat)
    (cell1 cell2 : Nat → Nat → Nat)
    (hcell : ∀ r ∈ rs, ∀ c ∈ cs, cell2 r c = f (cell1 r c)) :
    concatMap (fun r => cs.map (fun c => cell2 r c)) rs =
      (concatMap (fun r => cs.map (fun c => cell1 r c)) rs).map f := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    simp only [concatMap, List.map_append]
    have hhead : cs.map (fun c => cell2 r c) = (cs.map (fun c => cell1 r c)).map f := by
      rw [List.map_map]
      apply List.map_congr_left
      intro c hc
      exact hcell r (List.Mem.head rest) c hc
    rw [hhead, ih (fun r' hr' c hc => hcell r' (List.Mem.tail r hr') c hc)]

theorem gridCells_map (f : Nat → Nat) (g : Grid) :
    gridCells (Grid.map f g) = (gridCells g).map f := by
  unfold gridCells
  simp only [Grid.height_map, Grid.width_map]
  apply concatMap_map_rangeUp
  intro r hr c hc
  have hr' : r < g.height := (mem_rangeUp_iff r g.height).mp hr
  have hc' : c < g.width := (mem_rangeUp_iff c g.width).mp hc
  exact Grid.cell_map_in f g hr' hc'

/-- Pointwise color maps (`recolor`, `maskColor`) never increase `distinctColors`. -/
theorem distinctColors_map_le (f : Nat → Nat) (g : Grid) :
    distinctColors (Grid.map f g) ≤ distinctColors g := by
  unfold distinctColors
  rw [gridCells_map]
  exact dedupNat_map_length_le f (gridCells g)

private theorem mem_concatMap_iff {α β : Type} (f : α → List β) (xs : List α) (y : β) :
    y ∈ concatMap f xs ↔ ∃ x ∈ xs, y ∈ f x := by
  induction xs with
  | nil => simp [concatMap]
  | cons x rest ih =>
    simp only [concatMap, List.mem_append, ih]
    constructor
    · intro h
      rcases h with hx | ⟨x', hx', hy⟩
      · exact ⟨x, List.Mem.head rest, hx⟩
      · exact ⟨x', List.Mem.tail x hx', hy⟩
    · intro ⟨x', hx', hy⟩
      cases hx' with
      | head => exact Or.inl hy
      | tail _ hmem => exact Or.inr ⟨x', hmem, hy⟩

theorem hasNat_gridCells_iff_colorCount_pos (color : Nat) (g : Grid) :
    hasNat color (gridCells g) = true ↔ 0 < colorCount color g := by
  rw [hasNat_eq_true_iff]
  unfold gridCells colorCount sumGrid
  rw [mem_concatMap_iff, sumRange_pos_iff]
  constructor
  · intro ⟨r, hr, hcol⟩
    have hr' : r < g.height := (mem_rangeUp_iff r g.height).mp hr
    rw [List.mem_map] at hcol
    obtain ⟨c, hc, hval⟩ := hcol
    have hc' : c < g.width := (mem_rangeUp_iff c g.width).mp hc
    refine ⟨r, hr', ?_⟩
    rw [sumRange_pos_iff]
    refine ⟨c, hc', ?_⟩
    dsimp only
    rw [hval, nat_beq_self]
    exact Nat.zero_lt_one
  · intro ⟨r, hr', hrow⟩
    rw [sumRange_pos_iff] at hrow
    obtain ⟨c, hc', hval⟩ := hrow
    dsimp only at hval
    have heq : g.cell r c = color := by
      cases h : (g.cell r c == color) with
      | true => exact (nat_beq_eq_true_iff _ _).mp h
      | false =>
        rw [h] at hval
        dsimp only [cond] at hval
        omega
    refine ⟨r, (mem_rangeUp_iff r g.height).mpr hr', ?_⟩
    rw [List.mem_map]
    exact ⟨c, (mem_rangeUp_iff c g.width).mpr hc', heq⟩

/-- Every `D4` spatial isometry preserves the exact number of distinct colors. -/
theorem distinctColors_applyD4Code (swap negR negC : Bool) (g : Grid) :
    distinctColors (applyD4Code swap negR negC g) = distinctColors g := by
  unfold distinctColors
  have hnd1 := noDupNat_dedupNat (gridCells (applyD4Code swap negR negC g))
  have hnd2 := noDupNat_dedupNat (gridCells g)
  have hsame : ∀ c,
      hasNat c (dedupNat (gridCells (applyD4Code swap negR negC g))) =
        hasNat c (dedupNat (gridCells g)) := by
    intro c
    rw [hasNat_dedupNat, hasNat_dedupNat]
    if hc : hasNat c (gridCells g) = true then
      have hpos : 0 < colorCount c g := (hasNat_gridCells_iff_colorCount_pos c g).mp hc
      have hpos' : 0 < colorCount c (applyD4Code swap negR negC g) := by
        unfold colorCount at hpos ⊢
        rw [sumGrid_applyD4Code]
        exact hpos
      have hc' : hasNat c (gridCells (applyD4Code swap negR negC g)) = true :=
        (hasNat_gridCells_iff_colorCount_pos c _).mpr hpos'
      rw [hc', hc]
    else
      have hcf : hasNat c (gridCells g) = false := Bool.eq_false_iff.mpr hc
      if hc' : hasNat c (gridCells (applyD4Code swap negR negC g)) = true then
        have hpos' := (hasNat_gridCells_iff_colorCount_pos c _).mp hc'
        unfold colorCount at hpos'
        rw [sumGrid_applyD4Code] at hpos'
        have hcontra := (hasNat_gridCells_iff_colorCount_pos c g).mpr hpos'
        exact absurd hcontra hc
      else
        have hc'f : hasNat c (gridCells (applyD4Code swap negR negC g)) = false :=
          Bool.eq_false_iff.mpr hc'
        rw [hc'f, hcf]
  have hle1 :
      (dedupNat (gridCells (applyD4Code swap negR negC g))).length ≤
        (dedupNat (gridCells g)).length := by
    apply noDupNat_length_le hnd1 hnd2
    intro x hx
    rwa [← hsame x]
  have hle2 :
      (dedupNat (gridCells g)).length ≤
        (dedupNat (gridCells (applyD4Code swap negR negC g))).length := by
    apply noDupNat_length_le hnd2 hnd1
    intro x hx
    rwa [hsame x]
  omega

end CompositionalGridSynth
