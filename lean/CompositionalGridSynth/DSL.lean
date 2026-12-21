-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

import CompositionalGridSynth.Invariants

/-!
# Compositional 2D Grid Program DSL and Dihedral Group Algebra

Defines the finite dihedral symmetry algebra `D4Op`, the compositional 2D grid
program AST `Prog`, operational semantics `eval`, strictly positive non-`id`
description-length `cost`, and structural reachability invariants (`shapeCompatible`
and `paletteBound`).
-/

namespace CompositionalGridSynth

/-- Explicit 8-element dihedral symmetry group `D4` on finite 2D grids. -/
inductive D4Op where
  | id
  | rot90
  | rot180
  | rot270
  | flipH
  | flipV
  | transpose
  | antiTranspose
  deriving DecidableEq, Repr

namespace D4Op

/-- Bijective semi-direct product encoding `(swap, negR, negC)`. -/
def toCode : D4Op → Bool × Bool × Bool
  | .id => (false, false, false)
  | .flipH => (false, false, true)
  | .flipV => (false, true, false)
  | .rot180 => (false, true, true)
  | .transpose => (true, false, false)
  | .rot270 => (true, false, true)
  | .rot90 => (true, true, false)
  | .antiTranspose => (true, true, true)

/-- Inverse of `toCode`. -/
def ofCode : Bool → Bool → Bool → D4Op
  | false, false, false => .id
  | false, false, true => .flipH
  | false, true, false => .flipV
  | false, true, true => .rot180
  | true, false, false => .transpose
  | true, false, true => .rot270
  | true, true, false => .rot90
  | true, true, true => .antiTranspose

theorem ofCode_toCode (d : D4Op) :
    let (s, nr, nc) := d.toCode
    ofCode s nr nc = d := by
  cases d <;> rfl

theorem toCode_ofCode (s nr nc : Bool) :
    (ofCode s nr nc).toCode = (s, nr, nc) := by
  cases s <;> cases nr <;> cases nc <;> rfl

/-- Pipeline composition in `D4Op` (`seq a b` applies `a` first, then `b`). -/
def seq (a b : D4Op) : D4Op :=
  let (s1, nr1, nc1) := a.toCode
  let (s2, nr2, nc2) := b.toCode
  ofCode
    (bxor s1 s2)
    (cond s1 (bxor nr1 nc2) (bxor nr1 nr2))
    (cond s1 (bxor nc1 nr2) (bxor nc1 nc2))

/-- Group inverse in `D4Op`. -/
def inv : D4Op → D4Op
  | .id => .id
  | .rot90 => .rot270
  | .rot180 => .rot180
  | .rot270 => .rot90
  | .flipH => .flipH
  | .flipV => .flipV
  | .transpose => .transpose
  | .antiTranspose => .antiTranspose

/-- Action of `D4Op` on a `Grid`. -/
def eval (d : D4Op) (g : Grid) : Grid :=
  let (s, nr, nc) := d.toCode
  applyD4Code s nr nc g

/-- Number of DSL primitive tokens required to emit `d`. -/
def primCount : D4Op → Nat
  | .id => 0
  | .antiTranspose => 2
  | _ => 1

theorem seq_assoc (a b c : D4Op) : seq (seq a b) c = seq a (seq b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem seq_id_left (a : D4Op) : seq .id a = a := by
  cases a <;> rfl

theorem seq_id_right (a : D4Op) : seq a .id = a := by
  cases a <;> rfl

theorem seq_inv_left (a : D4Op) : seq a.inv a = .id := by
  cases a <;> rfl

theorem seq_inv_right (a : D4Op) : seq a a.inv = .id := by
  cases a <;> rfl

theorem primCount_seq_le (a b : D4Op) : (seq a b).primCount ≤ a.primCount + b.primCount := by
  cases a <;> cases b <;> decide

theorem eval_id (g : Grid) : D4Op.id.eval g = g :=
  applyD4Code_id g

theorem eval_seq (a b : D4Op) (g : Grid) :
    (seq a b).eval g = b.eval (a.eval g) := by
  cases a <;> cases b <;>
  · unfold eval seq toCode ofCode
    dsimp only
    rw [applyD4Code_comp]
    rfl

theorem eval_map_comm (a : D4Op) (f : Nat → Nat) (g : Grid) :
    a.eval (Grid.map f g) = Grid.map f (a.eval g) := by
  cases a <;> exact applyD4Code_map_comm _ _ _ f g

end D4Op

/-- Compositional 2D grid transformation DSL. -/
inductive Prog where
  | id
  | rot90
  | rot180
  | rot270
  | flipH
  | flipV
  | transpose
  | recolor (src dst : Nat)
  | maskColor (c : Nat)
  | seq (p1 p2 : Prog)
  deriving DecidableEq, Repr

/-- Operational semantics of `Prog` (`seq p1 p2` executes `p1` then `p2`). -/
def eval : Prog → Grid → Grid
  | .id, g => g
  | .rot90, g => rot90Grid g
  | .rot180, g => rot180Grid g
  | .rot270, g => rot270Grid g
  | .flipH, g => flipHGrid g
  | .flipV, g => flipVGrid g
  | .transpose, g => transposeGrid g
  | .recolor src dst, g => recolorGrid src dst g
  | .maskColor c, g => maskColorGrid c g
  | .seq p1 p2, g => eval p2 (eval p1 g)

/-- Description-length AST cost (`0` on `id`, strictly positive on every non-`id` program). -/
def cost : Prog → Nat
  | .id => 0
  | .rot90 | .rot180 | .rot270 | .flipH | .flipV | .transpose => 1
  | .recolor _ _ | .maskColor _ => 1
  | .seq p1 p2 => cost p1 + cost p2 + 1

/-- Count of primitive leaf operations in `p`. -/
def stepCount : Prog → Nat
  | .id => 0
  | .rot90 | .rot180 | .rot270 | .flipH | .flipV | .transpose => 1
  | .recolor _ _ | .maskColor _ => 1
  | .seq p1 p2 => stepCount p1 + stepCount p2

theorem cost_eq_zero_iff (p : Prog) : cost p = 0 ↔ p = .id := by
  cases p <;> simp [cost]

theorem cost_pos_iff (p : Prog) : 0 < cost p ↔ p ≠ .id := by
  cases p <;> simp [cost]

theorem stepCount_le_cost (p : Prog) : stepCount p ≤ cost p := by
  induction p with
  | seq p1 p2 ih1 ih2 =>
    simp only [stepCount, cost]
    omega
  | _ => simp [stepCount, cost]

theorem eval_seq_assoc (p1 p2 p3 : Prog) (g : Grid) :
    eval (.seq (.seq p1 p2) p3) g = eval (.seq p1 (.seq p2 p3)) g := rfl

/-- Every program in `Prog` preserves dimension compatibility up to orientation. -/
theorem shapeCompatible_eval (p : Prog) (g : Grid) :
    shapeCompatible g (eval p g) = true := by
  induction p generalizing g with
  | id => exact shapeCompatible_refl g
  | rot90 => exact shapeCompatible_applyD4Code true true false g
  | rot180 => exact shapeCompatible_applyD4Code false true true g
  | rot270 => exact shapeCompatible_applyD4Code true false true g
  | flipH => exact shapeCompatible_applyD4Code false false true g
  | flipV => exact shapeCompatible_applyD4Code false true false g
  | transpose => exact shapeCompatible_applyD4Code true false false g
  | recolor src dst => exact shapeCompatible_map _ g
  | maskColor c => exact shapeCompatible_map _ g
  | seq p1 p2 ih1 ih2 =>
    exact shapeCompatible_trans (ih1 g) (ih2 (eval p1 g))

/-- Every program in `Prog` never increases the count of distinct cell colors. -/
theorem distinctColors_eval_le (p : Prog) (g : Grid) :
    distinctColors (eval p g) ≤ distinctColors g := by
  induction p generalizing g with
  | id =>
    simp only [eval]
    exact Nat.le_refl _
  | rot90 =>
    simp only [eval, rot90Grid]
    rw [distinctColors_applyD4Code]
    exact Nat.le_refl _
  | rot180 =>
    simp only [eval, rot180Grid]
    rw [distinctColors_applyD4Code]
    exact Nat.le_refl _
  | rot270 =>
    simp only [eval, rot270Grid]
    rw [distinctColors_applyD4Code]
    exact Nat.le_refl _
  | flipH =>
    simp only [eval, flipHGrid]
    rw [distinctColors_applyD4Code]
    exact Nat.le_refl _
  | flipV =>
    simp only [eval, flipVGrid]
    rw [distinctColors_applyD4Code]
    exact Nat.le_refl _
  | transpose =>
    simp only [eval, transposeGrid]
    rw [distinctColors_applyD4Code]
    exact Nat.le_refl _
  | recolor src dst =>
    simp only [eval, recolorGrid]
    exact distinctColors_map_le _ g
  | maskColor c =>
    simp only [eval, maskColorGrid]
    exact distinctColors_map_le _ g
  | seq p1 p2 ih1 ih2 =>
    simp only [eval]
    exact Nat.le_trans (ih2 (eval p1 g)) (ih1 g)

/-- Reachability invariant: `paletteBound g (eval p g) = true` for all `p` and `g`. -/
theorem paletteBound_eval (p : Prog) (g : Grid) :
    paletteBound g (eval p g) = true :=
  decide_eq_true (distinctColors_eval_le p g)

end CompositionalGridSynth
