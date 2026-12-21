-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

/-!
# Finite 2D Discrete Grids and Dihedral Isometries

Constructive representation of finite 2D discrete grids with canonical zero
padding outside `[0, height) x [0, width)`, decidable extensional equality,
full dihedral group `D4` spatial transformations, and pointwise color maps.
Every definition and theorem avoids `Classical.choice` and `sorryAx`.
-/

namespace CompositionalGridSynth

theorem nat_beq_eq_true_iff (a b : Nat) : (a == b) = true ↔ a = b :=
  iff_of_eq Nat.beq_eq

theorem nat_beq_self (a : Nat) : (a == a) = true :=
  Nat.beq_refl a

theorem nat_beq_eq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases hbeq : (a == b) with
  | false => rfl
  | true => exact False.elim (h ((nat_beq_eq_true_iff a b).mp hbeq))

theorem nat_ne_of_beq_eq_false {a b : Nat} (h : (a == b) = false) : a ≠ b := by
  intro heq
  rw [heq, nat_beq_self] at h
  contradiction

theorem nat_bne_eq_true_of_ne {a b : Nat} (h : a ≠ b) : (a != b) = true := by
  show !(a == b) = true
  rw [nat_beq_eq_false_of_ne h]
  rfl

theorem nat_ne_of_bne_eq_true {a b : Nat} (h : (a != b) = true) : a ≠ b := by
  intro heq
  have htrue : (a == b) = true := heq ▸ nat_beq_self a
  change !(a == b) = true at h
  rw [htrue] at h
  contradiction

/-- Finite 2D discrete grid over `Nat` colors, canonically zero outside bounds. -/
structure Grid where
  height : Nat
  width : Nat
  cell : Nat → Nat → Nat
  oob : ∀ r c, (height ≤ r ∨ width ≤ c) → cell r c = 0

/-- Bounded universal Bool check over `[0, n)`. -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allBelow n p && p n

theorem allBelow_eq_true_iff (n : Nat) (p : Nat → Bool) :
    allBelow n p = true ↔ ∀ i, i < n → p i = true := by
  induction n with
  | zero =>
    constructor
    · intro _ i hi
      omega
    · intro _
      rfl
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · intro ⟨hprev, hk⟩ i hi
      if hlt : i < k then
        exact hprev i hlt
      else
        have heq : i = k := by omega
        subst heq
        exact hk
    · intro hall
      exact ⟨fun i hi => hall i (by omega), hall k (by omega)⟩

namespace Grid

/-- Extensional equality of finite 2D grids on in-bounds coordinates. -/
theorem ext {g1 g2 : Grid}
    (hh : g1.height = g2.height)
    (hw : g1.width = g2.width)
    (hcell : ∀ r c, r < g1.height → c < g1.width → g1.cell r c = g2.cell r c) :
    g1 = g2 := by
  cases g1 with
  | mk h1 w1 c1 oob1 =>
    cases g2 with
    | mk h2 w2 c2 oob2 =>
      simp only at hh hw hcell
      subst hh
      subst hw
      have hfun : c1 = c2 := by
        funext r c
        if hr : r < h1 then
          if hc : c < w1 then
            exact hcell r c hr hc
          else
            have ho1 : c1 r c = 0 := oob1 r c (Or.inr (by omega))
            have ho2 : c2 r c = 0 := oob2 r c (Or.inr (by omega))
            rw [ho1, ho2]
        else
          have ho1 : c1 r c = 0 := oob1 r c (Or.inl (by omega))
          have ho2 : c2 r c = 0 := oob2 r c (Or.inl (by omega))
          rw [ho1, ho2]
      subst hfun
      rfl

/-- Constructive boolean equality check on `Grid`. -/
def eqBool (g1 g2 : Grid) : Bool :=
  (g1.height == g2.height) &&
  (g1.width == g2.width) &&
  allBelow g1.height (fun r => allBelow g1.width (fun c => g1.cell r c == g2.cell r c))

theorem eqBool_eq_true_iff (g1 g2 : Grid) : eqBool g1 g2 = true ↔ g1 = g2 := by
  simp only [eqBool, Bool.and_eq_true, nat_beq_eq_true_iff, allBelow_eq_true_iff]
  constructor
  · intro ⟨⟨hh, hw⟩, hcell⟩
    exact ext hh hw (fun r c hr hc => hcell r hr c hc)
  · intro heq
    subst heq
    exact ⟨⟨rfl, rfl⟩, fun _ _ _ _ => rfl⟩

instance : DecidableEq Grid := fun g1 g2 =>
  if h : eqBool g1 g2 = true then
    isTrue ((eqBool_eq_true_iff g1 g2).mp h)
  else
    isFalse (fun heq => h ((eqBool_eq_true_iff g1 g2).mpr heq))

/-- Build a `Grid` of shape `h x w` from an arbitrary coordinate function `f`. -/
def ofFn (h w : Nat) (f : Nat → Nat → Nat) : Grid where
  height := h
  width := w
  cell := fun r c => if r < h && c < w then f r c else 0
  oob := by
    intro r c hoob
    cases hoob with
    | inl hr =>
      have hcond : (decide (r < h) && decide (c < w)) = false := by
        cases hlt : decide (r < h) with
        | false => rfl
        | true =>
          have hlt' : r < h := of_decide_eq_true hlt
          omega
      simp [hcond]
    | inr hc =>
      have hcond : (decide (r < h) && decide (c < w)) = false := by
        cases hlt : decide (c < w) with
        | false => simp
        | true =>
          have hlt' : c < w := of_decide_eq_true hlt
          omega
      simp [hcond]

def empty : Grid := ofFn 0 0 (fun _ _ => 0)

instance : Inhabited Grid := ⟨empty⟩

@[simp]
theorem height_ofFn (h w : Nat) (f : Nat → Nat → Nat) :
    (ofFn h w f).height = h := rfl

@[simp]
theorem width_ofFn (h w : Nat) (f : Nat → Nat → Nat) :
    (ofFn h w f).width = w := rfl

theorem cell_ofFn_in {h w r c : Nat} (f : Nat → Nat → Nat) (hr : r < h) (hc : c < w) :
    (ofFn h w f).cell r c = f r c := by
  simp [ofFn, hr, hc]

theorem cell_ofFn_oob {h w r c : Nat} (f : Nat → Nat → Nat) (hoob : h ≤ r ∨ w ≤ c) :
    (ofFn h w f).cell r c = 0 :=
  (ofFn h w f).oob r c hoob

/-- Pointwise cell transformation preserving grid dimensions. -/
def map (f : Nat → Nat) (g : Grid) : Grid :=
  ofFn g.height g.width (fun r c => f (g.cell r c))

@[simp]
theorem height_map (f : Nat → Nat) (g : Grid) : (map f g).height = g.height := rfl

@[simp]
theorem width_map (f : Nat → Nat) (g : Grid) : (map f g).width = g.width := rfl

theorem cell_map_in (f : Nat → Nat) (g : Grid) {r c : Nat}
    (hr : r < g.height) (hc : c < g.width) :
    (map f g).cell r c = f (g.cell r c) :=
  cell_ofFn_in _ hr hc

theorem map_id (g : Grid) : map (fun v => v) g = g := by
  apply ext
  · rfl
  · rfl
  · intro r c hr hc
    exact cell_ofFn_in _ hr hc

theorem map_comp (f1 f2 : Nat → Nat) (g : Grid) :
    map f2 (map f1 g) = map (fun v => f2 (f1 v)) g := by
  apply ext
  · rfl
  · rfl
  · intro r c hr hc
    rw [cell_map_in f2 (map f1 g) hr hc, cell_map_in f1 g hr hc, cell_map_in _ g hr hc]

end Grid

/--Total area `height * width` of a 2D grid. -/
def Grid.area (g : Grid) : Nat :=
  g.height * g.width

/-- Pure structural Boolean XOR reducing definitionally on concrete Booleans. -/
def bxor : Bool → Bool → Bool
  | false, b => b
  | true, false => true
  | true, true => false

/-- Semi-direct product coordinate encoding `(swap, negR, negC)` of `D4` on grids. -/
def applyD4Code (swap negR negC : Bool) (g : Grid) : Grid :=
  let outH := cond swap g.width g.height
  let outW := cond swap g.height g.width
  Grid.ofFn outH outW (fun r c =>
    let r0 := cond swap c r
    let c0 := cond swap r c
    let sr := cond negR (g.height - 1 - r0) r0
    let sc := cond negC (g.width - 1 - c0) c0
    g.cell sr sc)

/-- Clockwise 90-degree rotation (`(H, W) -> (W, H)`). -/
def rot90Grid (g : Grid) : Grid :=
  applyD4Code true true false g

/-- 180-degree rotation (`(H, W) -> (H, W)`). -/
def rot180Grid (g : Grid) : Grid :=
  applyD4Code false true true g

/-- Clockwise 270-degree rotation (`(H, W) -> (W, H)`). -/
def rot270Grid (g : Grid) : Grid :=
  applyD4Code true false true g

/-- Horizontal (left-right) mirror reflection (`(H, W) -> (H, W)`). -/
def flipHGrid (g : Grid) : Grid :=
  applyD4Code false false true g

/-- Vertical (top-bottom) mirror reflection (`(H, W) -> (H, W)`). -/
def flipVGrid (g : Grid) : Grid :=
  applyD4Code false true false g

/-- Main-diagonal transpose (`(H, W) -> (W, H)`). -/
def transposeGrid (g : Grid) : Grid :=
  applyD4Code true false false g

/-- Anti-diagonal reflection (`(H, W) -> (W, H)`). -/
def antiTransposeGrid (g : Grid) : Grid :=
  applyD4Code true true true g

/-- Pointwise color replacement mapping `src` to `dst`. -/
def recolorGrid (src dst : Nat) (g : Grid) : Grid :=
  Grid.map (fun v => cond (v == src) dst v) g

/-- Pointwise foreground color mask keeping `c` and zeroing all other colors. -/
def maskColorGrid (c : Nat) (g : Grid) : Grid :=
  Grid.map (fun v => cond (v == c) c 0) g

@[simp]
theorem height_rot90 (g : Grid) : (rot90Grid g).height = g.width := rfl

@[simp]
theorem width_rot90 (g : Grid) : (rot90Grid g).width = g.height := rfl

@[simp]
theorem height_rot180 (g : Grid) : (rot180Grid g).height = g.height := rfl

@[simp]
theorem width_rot180 (g : Grid) : (rot180Grid g).width = g.width := rfl

@[simp]
theorem height_rot270 (g : Grid) : (rot270Grid g).height = g.width := rfl

@[simp]
theorem width_rot270 (g : Grid) : (rot270Grid g).width = g.height := rfl

@[simp]
theorem height_flipH (g : Grid) : (flipHGrid g).height = g.height := rfl

@[simp]
theorem width_flipH (g : Grid) : (flipHGrid g).width = g.width := rfl

@[simp]
theorem height_flipV (g : Grid) : (flipVGrid g).height = g.height := rfl

@[simp]
theorem width_flipV (g : Grid) : (flipVGrid g).width = g.width := rfl

@[simp]
theorem height_transpose (g : Grid) : (transposeGrid g).height = g.width := rfl

@[simp]
theorem width_transpose (g : Grid) : (transposeGrid g).width = g.height := rfl

theorem applyD4Code_id (g : Grid) : applyD4Code false false false g = g := by
  apply Grid.ext
  · rfl
  · rfl
  · intro r c hr hc
    exact Grid.cell_ofFn_in _ hr hc

/-- Unified dihedral composition law on `(swap, negR, negC)` grid transformations. -/
theorem applyD4Code_comp (s1 nr1 nc1 s2 nr2 nc2 : Bool) (g : Grid) :
    applyD4Code s2 nr2 nc2 (applyD4Code s1 nr1 nc1 g) =
      applyD4Code
        (bxor s1 s2)
        (cond s1 (bxor nr1 nc2) (bxor nr1 nr2))
        (cond s1 (bxor nc1 nr2) (bxor nc1 nc2))
        g := by
  cases s1 <;> cases s2 <;> cases nr1 <;> cases nc1 <;> cases nr2 <;> cases nc2 <;>
  · apply Grid.ext
    · rfl
    · rfl
    · intro r c hr hc
      dsimp only [applyD4Code, bxor, cond, Grid.height_ofFn, Grid.width_ofFn] at hr hc ⊢
      (rw [Grid.cell_ofFn_in _ hr hc])
        <;> (try rw [Grid.cell_ofFn_in _ hr hc])
        <;> (try rw [Grid.cell_ofFn_in _ (by omega) (by omega)])
        <;> (try (congr 1 <;> try omega))

/-- `D4` composition: two clockwise 90-degree rotations equal `rot180`. -/
theorem rot90_rot90_eq_rot180 (g : Grid) : rot90Grid (rot90Grid g) = rot180Grid g := by
  unfold rot90Grid rot180Grid
  rw [applyD4Code_comp]
  rfl

/-- `D4` composition: `rot180` followed by `rot90` equals `rot270`. -/
theorem rot90_rot180_eq_rot270 (g : Grid) : rot90Grid (rot180Grid g) = rot270Grid g := by
  unfold rot90Grid rot180Grid rot270Grid
  rw [applyD4Code_comp]
  rfl

/-- `D4` inverse law: `rot270` followed by `rot90` is the identity. -/
theorem rot90_rot270_id (g : Grid) : rot90Grid (rot270Grid g) = g := by
  unfold rot90Grid rot270Grid
  rw [applyD4Code_comp]
  exact applyD4Code_id g

/-- `D4` cyclic order-4 law: four 90-degree rotations return the exact input grid. -/
theorem rot90_four_id (g : Grid) :
    rot90Grid (rot90Grid (rot90Grid (rot90Grid g))) = g := by
  rw [rot90_rot90_eq_rot180, rot90_rot90_eq_rot180]
  unfold rot180Grid
  rw [applyD4Code_comp]
  exact applyD4Code_id g

/-- `D4` involution law: `rot180` is self-inverse. -/
theorem rot180_rot180_id (g : Grid) : rot180Grid (rot180Grid g) = g := by
  unfold rot180Grid
  rw [applyD4Code_comp]
  exact applyD4Code_id g

/-- `D4` involution law: horizontal reflection is self-inverse. -/
theorem flipH_flipH_id (g : Grid) : flipHGrid (flipHGrid g) = g := by
  unfold flipHGrid
  rw [applyD4Code_comp]
  exact applyD4Code_id g

/-- `D4` involution law: vertical reflection is self-inverse. -/
theorem flipV_flipV_id (g : Grid) : flipVGrid (flipVGrid g) = g := by
  unfold flipVGrid
  rw [applyD4Code_comp]
  exact applyD4Code_id g

/-- `D4` involution law: matrix transpose is self-inverse. -/
theorem transpose_transpose_id (g : Grid) : transposeGrid (transposeGrid g) = g := by
  unfold transposeGrid
  rw [applyD4Code_comp]
  exact applyD4Code_id g

/-- Dihedral presentation relation `r * s = s * r^3` (`rot90 ∘ flipH = flipH ∘ rot270`). -/
theorem rot90_flipH_eq_flipH_rot270 (g : Grid) :
    rot90Grid (flipHGrid g) = flipHGrid (rot270Grid g) := by
  unfold rot90Grid flipHGrid rot270Grid
  rw [applyD4Code_comp, applyD4Code_comp]
  rfl

/-- `flipH ∘ rot90` collapses to single-primitive `transpose`. -/
theorem flipH_rot90_eq_transpose (g : Grid) :
    flipHGrid (rot90Grid g) = transposeGrid g := by
  unfold flipHGrid rot90Grid transposeGrid
  rw [applyD4Code_comp]
  rfl

/-- `rot180 ∘ flipH` collapses to single-primitive `flipV`. -/
theorem rot180_flipH_eq_flipV (g : Grid) :
    rot180Grid (flipHGrid g) = flipVGrid g := by
  unfold rot180Grid flipHGrid flipVGrid
  rw [applyD4Code_comp]
  rfl

/-- Generator decomposition: `rot90 = transpose ∘ flipV`. -/
theorem transpose_flipV_eq_rot90 (g : Grid) :
    transposeGrid (flipVGrid g) = rot90Grid g := by
  unfold transposeGrid flipVGrid rot90Grid
  rw [applyD4Code_comp]
  rfl

/-- Generator decomposition: `rot270 = flipV ∘ transpose`. -/
theorem flipV_transpose_eq_rot270 (g : Grid) :
    flipVGrid (transposeGrid g) = rot270Grid g := by
  unfold flipVGrid transposeGrid rot270Grid
  rw [applyD4Code_comp]
  rfl

/-- Every `D4` spatial transformation commutes with every pointwise cell map. -/
theorem applyD4Code_map_comm (swap negR negC : Bool) (f : Nat → Nat) (g : Grid) :
    applyD4Code swap negR negC (Grid.map f g) =
      Grid.map f (applyD4Code swap negR negC g) := by
  cases swap <;> cases negR <;> cases negC <;>
  · apply Grid.ext
    · rfl
    · rfl
    · intro r c hr hc
      dsimp only [applyD4Code, Grid.map, cond, Grid.height_ofFn, Grid.width_ofFn] at hr hc ⊢
      (rw [Grid.cell_ofFn_in _ hr hc])
        <;> (try rw [Grid.cell_ofFn_in _ (by omega) (by omega)])
        <;> (try rw [Grid.cell_ofFn_in _ hr hc])
        <;> (try rw [Grid.cell_ofFn_in _ hr hc])

/-- Recoloring a color to itself is the identity on all grids. -/
theorem recolorGrid_self_id (c : Nat) (g : Grid) : recolorGrid c c g = g := by
  unfold recolorGrid
  apply Grid.ext
  · rfl
  · rfl
  · intro r col hr hc
    rw [Grid.cell_map_in _ g hr hc]
    cases hv : (g.cell r col == c) with
    | false => rfl
    | true => exact ((nat_beq_eq_true_iff _ _).mp hv).symm

/-- After recoloring `a` to `b` (`a ≠ b`), a subsequent recolor from `a` is a no-op. -/
theorem recolorGrid_shadow {a b : Nat} (hab : a ≠ b) (c : Nat) (g : Grid) :
    recolorGrid a c (recolorGrid a b g) = recolorGrid a b g := by
  unfold recolorGrid
  rw [Grid.map_comp]
  apply Grid.ext
  · rfl
  · rfl
  · intro r col hr hc
    rw [Grid.cell_map_in _ g hr hc, Grid.cell_map_in _ g hr hc]
    cases hva : (g.cell r col == a) with
    | false =>
      dsimp only [cond]
      rw [hva]
    | true =>
      dsimp only [cond]
      rw [nat_beq_eq_false_of_ne (Ne.symm hab)]

/-- `maskColorGrid c` is idempotent for every color `c`. -/
theorem maskColorGrid_idem (c : Nat) (g : Grid) :
    maskColorGrid c (maskColorGrid c g) = maskColorGrid c g := by
  unfold maskColorGrid
  rw [Grid.map_comp]
  apply Grid.ext
  · rfl
  · rfl
  · intro r col hr hc
    rw [Grid.cell_map_in _ g hr hc, Grid.cell_map_in _ g hr hc]
    cases hvc : (g.cell r col == c) with
    | true =>
      dsimp only [cond]
      rw [nat_beq_self c]
    | false =>
      dsimp only [cond]
      cases hc0 : (0 == c) with
      | false => rfl
      | true =>
        dsimp only [cond]
        exact ((nat_beq_eq_true_iff 0 c).mp hc0).symm

/-- Masking two distinct colors `c1 ≠ c2` collapses to the zero mask `maskColorGrid 0`. -/
theorem maskColorGrid_diff_zero {c1 c2 : Nat} (hne : c1 ≠ c2) (g : Grid) :
    maskColorGrid c2 (maskColorGrid c1 g) = maskColorGrid 0 g := by
  unfold maskColorGrid
  rw [Grid.map_comp]
  apply Grid.ext
  · rfl
  · rfl
  · intro r col hr hc
    rw [Grid.cell_map_in _ g hr hc, Grid.cell_map_in _ g hr hc]
    have hrhs : cond (g.cell r col == 0) 0 0 = 0 := by
      cases (g.cell r col == 0) <;> rfl
    rw [hrhs]
    cases hvc1 : (g.cell r col == c1) with
    | true =>
      dsimp only [cond]
      rw [nat_beq_eq_false_of_ne hne]
    | false =>
      dsimp only [cond]
      cases hc20 : (0 == c2) with
      | false => rfl
      | true =>
        dsimp only [cond]
        exact ((nat_beq_eq_true_iff 0 c2).mp hc20).symm

/-- After `maskColorGrid c`, recoloring any absent color `src ∉ {0, c}` is a no-op. -/
theorem recolorGrid_after_maskColor_noop {c src : Nat}
    (hsrc_c : src ≠ c) (hsrc_0 : src ≠ 0) (dst : Nat) (g : Grid) :
    recolorGrid src dst (maskColorGrid c g) = maskColorGrid c g := by
  unfold recolorGrid maskColorGrid
  rw [Grid.map_comp]
  apply Grid.ext
  · rfl
  · rfl
  · intro r col hr hc
    rw [Grid.cell_map_in _ g hr hc, Grid.cell_map_in _ g hr hc]
    cases hvc : (g.cell r col == c) with
    | true =>
      dsimp only [cond]
      rw [nat_beq_eq_false_of_ne (Ne.symm hsrc_c)]
    | false =>
      dsimp only [cond]
      rw [nat_beq_eq_false_of_ne (Ne.symm hsrc_0)]

end CompositionalGridSynth
