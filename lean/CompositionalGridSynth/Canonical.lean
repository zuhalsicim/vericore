-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

import CompositionalGridSynth.DSL

/-!
# Algebraic Normal-Form Rewriter (`canonicalize`)

Compiles arbitrary `Prog` trees into a canonical right-associated normal form by:
1. Commuting all dihedral spatial symmetries `D4Op` ahead of pointwise color maps,
2. Collapsing arbitrary `D4` chains into a unique minimal-cost representative
   (`0` tokens for `id`, `1` token for the 6 single-primitive symmetries, and
   `seq rot270 flipH` for anti-diagonal reflection),
3. Eliminating identity compositions, self-recolors (`recolor c c -> id`),
   shadowed recolors, redundant mask chains (`maskColor c ∘ maskColor c -> maskColor c`,
   `maskColor c2 ∘ maskColor c1 -> maskColor 0`), and dead post-mask recolors.

Proves semantic soundness (`canonicalize_sound`), monotonic MDL reduction
(`canonicalize_cost_le` and `canonicalize_stepCount_le`), and idempotence
(`canonicalize_idempotent`).
-/

namespace CompositionalGridSynth

/-- Pointwise color primitive extracted during algebraic normalization. -/
inductive ColorOp where
  | recolor (src dst : Nat)
  | maskColor (c : Nat)
  deriving DecidableEq, Repr

namespace ColorOp

def eval : ColorOp → Grid → Grid
  | .recolor src dst, g => recolorGrid src dst g
  | .maskColor c, g => maskColorGrid c g

def toProg : ColorOp → Prog
  | .recolor src dst => .recolor src dst
  | .maskColor c => .maskColor c

@[simp]
theorem eval_toProg (op : ColorOp) (g : Grid) :
    CompositionalGridSynth.eval op.toProg g = op.eval g := by
  cases op <;> rfl

@[simp]
theorem cost_toProg (op : ColorOp) : cost op.toProg = 1 := by
  cases op <;> rfl

@[simp]
theorem stepCount_toProg (op : ColorOp) : stepCount op.toProg = 1 := by
  cases op <;> rfl

end ColorOp

/-- Left-to-right sequential execution of a list of pointwise color primitives. -/
def evalColorOps : List ColorOp → Grid → Grid
  | [], g => g
  | op :: ops, g => evalColorOps ops (op.eval g)

theorem evalColorOps_append (l1 l2 : List ColorOp) (g : Grid) :
    evalColorOps (l1 ++ l2) g = evalColorOps l2 (evalColorOps l1 g) := by
  induction l1 generalizing g with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.cons_append, evalColorOps]
    exact ih (op.eval g)

theorem d4_comm_colorOp (d : D4Op) (op : ColorOp) (g : Grid) :
    d.eval (op.eval g) = op.eval (d.eval g) := by
  cases op <;> exact D4Op.eval_map_comm d _ g

theorem d4_comm_colorOps (d : D4Op) (ops : List ColorOp) (g : Grid) :
    d.eval (evalColorOps ops g) = evalColorOps ops (d.eval g) := by
  induction ops generalizing g with
  | nil => rfl
  | cons op rest ih =>
    simp only [evalColorOps]
    rw [ih (op.eval g), d4_comm_colorOp]

/-- Prepend a single `ColorOp` onto an already-reduced suffix, applying local algebraic laws. -/
def insertColorOp : List ColorOp → ColorOp → List ColorOp
  | [], .recolor src dst =>
    cond (src == dst) [] [.recolor src dst]
  | [], .maskColor c =>
    [.maskColor c]
  | head :: tail, .recolor src dst =>
    cond (src == dst)
      (head :: tail)
      (match head with
      | .recolor src2 _ =>
        cond (src == src2)
          (insertColorOp tail (.recolor src dst))
          (.recolor src dst :: head :: tail)
      | .maskColor c =>
        .recolor src dst :: .maskColor c :: tail)
  | head :: tail, .maskColor c1 =>
    match head with
    | .maskColor c2 =>
      cond (c1 == c2)
        (.maskColor c1 :: tail)
        (insertColorOp tail (.maskColor 0))
    | .recolor src dst =>
      cond ((src != c1) && (src != 0))
        (insertColorOp tail (.maskColor c1))
        (.maskColor c1 :: .recolor src dst :: tail)

theorem evalColorOps_insertColorOp (rest : List ColorOp) (op : ColorOp) (g : Grid) :
    evalColorOps (insertColorOp rest op) g = evalColorOps rest (op.eval g) := by
  induction rest generalizing op g with
  | nil =>
    cases op with
    | recolor src dst =>
      simp only [insertColorOp]
      cases hsd : (src == dst) with
      | true =>
        dsimp only [cond]
        have heq : src = dst := (nat_beq_eq_true_iff _ _).mp hsd
        subst heq
        simp only [evalColorOps, ColorOp.eval, recolorGrid_self_id]
      | false =>
        rfl
    | maskColor c => rfl
  | cons head tail ih =>
    cases op with
    | recolor src dst =>
      simp only [insertColorOp]
      cases hsd : (src == dst) with
      | true =>
        dsimp only [cond]
        have heq : src = dst := (nat_beq_eq_true_iff _ _).mp hsd
        subst heq
        simp only [ColorOp.eval, recolorGrid_self_id]
      | false =>
        dsimp only [cond]
        have hne : src ≠ dst := nat_ne_of_beq_eq_false hsd
        cases head with
        | recolor src2 dst2 =>
          dsimp only
          cases hss : (src == src2) with
          | true =>
            dsimp only [cond]
            have hsseq : src = src2 := (nat_beq_eq_true_iff _ _).mp hss
            subst hsseq
            rw [ih]
            simp only [evalColorOps, ColorOp.eval, recolorGrid_shadow hne]
          | false => rfl
        | maskColor c => rfl
    | maskColor c1 =>
      cases head with
      | maskColor c2 =>
        simp only [insertColorOp]
        cases hcc : (c1 == c2) with
        | true =>
          dsimp only [cond]
          have heq : c1 = c2 := (nat_beq_eq_true_iff _ _).mp hcc
          subst heq
          simp only [evalColorOps, ColorOp.eval, maskColorGrid_idem]
        | false =>
          dsimp only [cond]
          have hne : c1 ≠ c2 := nat_ne_of_beq_eq_false hcc
          rw [ih]
          simp only [evalColorOps, ColorOp.eval, maskColorGrid_diff_zero hne]
      | recolor src dst =>
        simp only [insertColorOp]
        cases hdead : ((src != c1) && (src != 0)) with
        | true =>
          dsimp only [cond]
          have hparts : (src != c1) = true ∧ (src != 0) = true :=
            (Bool.and_eq_true (src != c1) (src != 0)).mp hdead
          have hsc : src ≠ c1 := nat_ne_of_bne_eq_true hparts.1
          have hs0 : src ≠ 0 := nat_ne_of_bne_eq_true hparts.2
          rw [ih]
          simp only [evalColorOps, ColorOp.eval, recolorGrid_after_maskColor_noop hsc hs0]
        | false => rfl

theorem length_insertColorOp_le (rest : List ColorOp) (op : ColorOp) :
    (insertColorOp rest op).length ≤ rest.length + 1 := by
  induction rest generalizing op with
  | nil =>
    cases op with
    | recolor src dst =>
      simp only [insertColorOp]
      cases (src == dst) <;> simp [cond]
    | maskColor c => simp [insertColorOp]
  | cons head tail ih =>
    cases op with
    | recolor src dst =>
      simp only [insertColorOp]
      cases hsd : (src == dst) with
      | true =>
        dsimp only [cond]
        exact Nat.le_succ _
      | false =>
        dsimp only [cond]
        cases head with
        | recolor src2 dst2 =>
          dsimp only
          cases hss : (src == src2) with
          | true =>
            dsimp only [cond]
            simp only [List.length_cons]
            have hih := ih (.recolor src dst)
            omega
          | false => exact Nat.le_refl _
        | maskColor c => exact Nat.le_refl _
    | maskColor c1 =>
      cases head with
      | maskColor c2 =>
        simp only [insertColorOp]
        cases hcc : (c1 == c2) with
        | true => exact Nat.le_succ _
        | false =>
          dsimp only [cond]
          simp only [List.length_cons]
          have hih := ih (.maskColor 0)
          omega
      | recolor src dst =>
        simp only [insertColorOp]
        cases hdead : ((src != c1) && (src != 0)) with
        | true =>
          dsimp only [cond]
          simp only [List.length_cons]
          have hih := ih (.maskColor c1)
          omega
        | false => exact Nat.le_refl _

/-- Right-to-left algebraic reduction of a `ColorOp` list. -/
def reduceColorOps : List ColorOp → List ColorOp
  | [] => []
  | op :: ops => insertColorOp (reduceColorOps ops) op

theorem evalColorOps_reduceColorOps (ops : List ColorOp) (g : Grid) :
    evalColorOps (reduceColorOps ops) g = evalColorOps ops g := by
  induction ops generalizing g with
  | nil => rfl
  | cons op rest ih =>
    simp only [reduceColorOps, evalColorOps_insertColorOp, evalColorOps]
    exact ih (op.eval g)

theorem length_reduceColorOps_le (ops : List ColorOp) :
    (reduceColorOps ops).length ≤ ops.length := by
  induction ops with
  | nil => exact Nat.le_refl 0
  | cons op rest ih =>
    simp only [reduceColorOps, List.length_cons]
    have hins := length_insertColorOp_le (reduceColorOps rest) op
    omega

/-- Normal-form adjacency predicate for reduced `ColorOp` chains. -/
def validColorPair : ColorOp → ColorOp → Bool
  | .recolor s1 d1, .recolor s2 _ => (s1 != d1) && (s1 != s2)
  | .recolor s1 d1, .maskColor _ => s1 != d1
  | .maskColor _, .maskColor _ => false
  | .maskColor c, .recolor s _ => !((s != c) && (s != 0))

def isReducedColorOps : List ColorOp → Bool
  | [] => true
  | [.recolor s d] => s != d
  | [.maskColor _] => true
  | op1 :: op2 :: tail => validColorPair op1 op2 && isReducedColorOps (op2 :: tail)

theorem isReducedColorOps_tail {head : ColorOp} {tail : List ColorOp}
    (h : isReducedColorOps (head :: tail) = true) :
    isReducedColorOps tail = true := by
  cases tail with
  | nil => rfl
  | cons next rest =>
    simp only [isReducedColorOps, Bool.and_eq_true] at h
    exact h.2

theorem isReducedColorOps_head_nonid {s d : Nat} {tail : List ColorOp}
    (h : isReducedColorOps (.recolor s d :: tail) = true) :
    (s != d) = true := by
  cases tail with
  | nil => exact h
  | cons next rest =>
    simp only [isReducedColorOps, Bool.and_eq_true] at h
    cases next with
    | recolor s2 d2 =>
      simp only [validColorPair, Bool.and_eq_true] at h
      exact h.1.1
    | maskColor c =>
      simp only [validColorPair] at h
      exact h.1

theorem isReducedColorOps_insertColorOp (rest : List ColorOp) (op : ColorOp)
    (hred : isReducedColorOps rest = true) :
    isReducedColorOps (insertColorOp rest op) = true := by
  induction rest generalizing op with
  | nil =>
    cases op with
    | recolor src dst =>
      simp only [insertColorOp]
      cases hsd : (src == dst) with
      | true => rfl
      | false =>
        dsimp only [cond, isReducedColorOps]
        show !(src == dst) = true
        rw [hsd]
        rfl
    | maskColor c => rfl
  | cons head tail ih =>
    have htail : isReducedColorOps tail = true := isReducedColorOps_tail hred
    cases op with
    | recolor src dst =>
      simp only [insertColorOp]
      cases hsd : (src == dst) with
      | true => exact hred
      | false =>
        have hbne : (src != dst) = true := by
          show !(src == dst) = true
          rw [hsd]
          rfl
        dsimp only [cond]
        cases head with
        | recolor src2 dst2 =>
          dsimp only
          cases hss : (src == src2) with
          | true => exact ih (.recolor src dst) htail
          | false =>
            have hbne2 : (src != src2) = true := by
              show !(src == src2) = true
              rw [hss]
              rfl
            dsimp only [cond, isReducedColorOps, validColorPair]
            rw [hbne, hbne2, hred]
            rfl
        | maskColor c =>
          dsimp only [isReducedColorOps, validColorPair]
          rw [hbne, hred]
          rfl
    | maskColor c1 =>
      cases head with
      | maskColor c2 =>
        simp only [insertColorOp]
        cases hcc : (c1 == c2) with
        | true =>
          have heq : c1 = c2 := (nat_beq_eq_true_iff _ _).mp hcc
          subst heq
          exact hred
        | false => exact ih (.maskColor 0) htail
      | recolor src dst =>
        simp only [insertColorOp]
        cases hdead : ((src != c1) && (src != 0)) with
        | true => exact ih (.maskColor c1) htail
        | false =>
          dsimp only [cond, isReducedColorOps, validColorPair]
          rw [hdead, hred]
          rfl

theorem isReducedColorOps_reduceColorOps (ops : List ColorOp) :
    isReducedColorOps (reduceColorOps ops) = true := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    exact isReducedColorOps_insertColorOp (reduceColorOps rest) op ih

theorem insertColorOp_of_valid {op : ColorOp} {rest : List ColorOp}
    (hred : isReducedColorOps (op :: rest) = true) :
    insertColorOp rest op = op :: rest := by
  cases rest with
  | nil =>
    cases op with
    | recolor src dst =>
      simp only [isReducedColorOps] at hred
      change !(src == dst) = true at hred
      cases hsd : (src == dst) with
      | true =>
        rw [hsd] at hred
        contradiction
      | false =>
        simp only [insertColorOp, hsd]
        rfl
    | maskColor c => rfl
  | cons head tail =>
    simp only [isReducedColorOps, Bool.and_eq_true] at hred
    obtain ⟨hpair, _⟩ := hred
    cases op with
    | recolor src dst =>
      cases head with
      | recolor src2 dst2 =>
        simp only [validColorPair, Bool.and_eq_true] at hpair
        obtain ⟨hbne1, hbne2⟩ := hpair
        change !(src == dst) = true at hbne1
        change !(src == src2) = true at hbne2
        cases hsd : (src == dst) with
        | true =>
          rw [hsd] at hbne1
          contradiction
        | false =>
          cases hss : (src == src2) with
          | true =>
            rw [hss] at hbne2
            contradiction
          | false =>
            simp only [insertColorOp, hsd, hss]
            rfl
      | maskColor c =>
        simp only [validColorPair] at hpair
        change !(src == dst) = true at hpair
        cases hsd : (src == dst) with
        | true =>
          rw [hsd] at hpair
          contradiction
        | false =>
          simp only [insertColorOp, hsd]
          rfl
    | maskColor c1 =>
      cases head with
      | maskColor c2 =>
        simp only [validColorPair] at hpair
        contradiction
      | recolor src dst =>
        simp only [validColorPair] at hpair
        cases hdead : ((src != c1) && (src != 0)) with
        | true =>
          rw [hdead] at hpair
          contradiction
        | false =>
          simp only [insertColorOp, hdead]
          rfl

theorem reduceColorOps_of_isReduced {ops : List ColorOp}
    (hred : isReducedColorOps ops = true) :
    reduceColorOps ops = ops := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    have htail : isReducedColorOps rest = true := isReducedColorOps_tail hred
    simp only [reduceColorOps, ih htail]
    exact insertColorOp_of_valid hred

/-- Extract accumulated `D4Op` and flat `ColorOp` list from any `Prog` tree. -/
def extract : Prog → D4Op × List ColorOp
  | .id => (.id, [])
  | .rot90 => (.rot90, [])
  | .rot180 => (.rot180, [])
  | .rot270 => (.rot270, [])
  | .flipH => (.flipH, [])
  | .flipV => (.flipV, [])
  | .transpose => (.transpose, [])
  | .recolor src dst => (.id, [.recolor src dst])
  | .maskColor c => (.id, [.maskColor c])
  | .seq p1 p2 =>
    let (d1, c1) := extract p1
    let (d2, c2) := extract p2
    (D4Op.seq d1 d2, c1 ++ c2)

theorem extract_sound (p : Prog) (g : Grid) :
    let (d, ops) := extract p
    evalColorOps ops (d.eval g) = eval p g := by
  induction p generalizing g with
  | id => exact D4Op.eval_id g
  | rot90 | rot180 | rot270 | flipH | flipV | transpose => rfl
  | recolor src dst =>
    simp only [extract, evalColorOps, D4Op.eval_id, ColorOp.eval, eval]
  | maskColor c =>
    simp only [extract, evalColorOps, D4Op.eval_id, ColorOp.eval, eval]
  | seq p1 p2 ih1 ih2 =>
    simp only [extract, eval]
    have h1 := ih1 g
    have h2 := ih2 (eval p1 g)
    revert h1 h2
    cases extract p1 with
    | mk d1 c1 =>
      cases extract p2 with
      | mk d2 c2 =>
        dsimp only
        intro h1 h2
        rw [← h2, ← h1]
        rw [evalColorOps_append, D4Op.eval_seq, d4_comm_colorOps]

theorem extract_primCount_le (p : Prog) :
    let (d, ops) := extract p
    d.primCount + ops.length ≤ stepCount p := by
  induction p with
  | id => simp [extract, D4Op.primCount, stepCount]
  | rot90 | rot180 | rot270 | flipH | flipV | transpose =>
    simp [extract, D4Op.primCount, stepCount]
  | recolor _ _ | maskColor _ =>
    simp [extract, D4Op.primCount, stepCount]
  | seq p1 p2 ih1 ih2 =>
    simp only [extract, stepCount]
    revert ih1 ih2
    cases extract p1 with
    | mk d1 c1 =>
      cases extract p2 with
      | mk d2 c2 =>
        dsimp only
        intro ih1 ih2
        have hseq := D4Op.primCount_seq_le d1 d2
        rw [List.length_append]
        omega

/-- Emit canonical primitive list for a `D4Op` element. -/
def D4Op.toProgs : D4Op → List Prog
  | .id => []
  | .rot90 => [.rot90]
  | .rot180 => [.rot180]
  | .rot270 => [.rot270]
  | .flipH => [.flipH]
  | .flipV => [.flipV]
  | .transpose => [.transpose]
  | .antiTranspose => [.rot270, .flipH]

theorem D4Op.length_toProgs (d : D4Op) : d.toProgs.length = d.primCount := by
  cases d <;> rfl

/-- Right-associated sequential reification of a primitive token list. -/
def ofPrims : List Prog → Prog
  | [] => .id
  | [q] => q
  | q1 :: q2 :: rest => .seq q1 (ofPrims (q2 :: rest))

def evalList : List Prog → Grid → Grid
  | [], g => g
  | q :: qs, g => evalList qs (eval q g)

theorem evalList_append (l1 l2 : List Prog) (g : Grid) :
    evalList (l1 ++ l2) g = evalList l2 (evalList l1 g) := by
  induction l1 generalizing g with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.cons_append, evalList]
    exact ih (eval q g)

theorem eval_ofPrims (qs : List Prog) (g : Grid) :
    eval (ofPrims qs) g = evalList qs g := by
  match qs with
  | [] => rfl
  | [q] => rfl
  | q1 :: q2 :: rest =>
    simp only [ofPrims, eval, evalList]
    exact eval_ofPrims (q2 :: rest) (eval q1 g)

theorem D4Op.evalList_toProgs (d : D4Op) (g : Grid) :
    evalList d.toProgs g = d.eval g := by
  cases d with
  | id => exact (D4Op.eval_id g).symm
  | rot90 | rot180 | rot270 | flipH | flipV | transpose => rfl
  | antiTranspose =>
    simp only [D4Op.toProgs, evalList, CompositionalGridSynth.eval, D4Op.eval, D4Op.toCode,
      rot270Grid, flipHGrid, applyD4Code_comp]
    rfl

theorem evalList_map_toProg (ops : List ColorOp) (g : Grid) :
    evalList (ops.map ColorOp.toProg) g = evalColorOps ops g := by
  induction ops generalizing g with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.map, evalList, ColorOp.eval_toProg, evalColorOps]
    exact ih (op.eval g)

/-- Cost of a right-associated chain of `n` single-primitive operations. -/
def chainCost : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * n + 1

theorem chainCost_mono {a b : Nat} (h : a ≤ b) : chainCost a ≤ chainCost b := by
  cases a with
  | zero => exact Nat.zero_le _
  | succ a' =>
    cases b with
    | zero => omega
    | succ b' =>
      simp only [chainCost]
      omega

theorem chainCost_add_le (a b : Nat) :
    chainCost (a + b) ≤ chainCost a + chainCost b + 1 := by
  cases a with
  | zero =>
    rw [Nat.zero_add]
    simp [chainCost]
  | succ a' =>
    cases b with
    | zero =>
      rw [Nat.add_zero]
      simp [chainCost]
    | succ b' =>
      have hsum : (a' + 1) + (b' + 1) = (a' + b' + 1) + 1 := by omega
      rw [hsum]
      simp only [chainCost]
      omega

theorem chainCost_stepCount_le_cost (p : Prog) :
    chainCost (stepCount p) ≤ cost p := by
  induction p with
  | id => simp [stepCount, chainCost, cost]
  | rot90 | rot180 | rot270 | flipH | flipV | transpose =>
    simp [stepCount, chainCost, cost]
  | recolor _ _ | maskColor _ =>
    simp [stepCount, chainCost, cost]
  | seq p1 p2 ih1 ih2 =>
    simp only [stepCount, cost]
    have hadd := chainCost_add_le (stepCount p1) (stepCount p2)
    omega

theorem cost_ofPrims_unit (qs : List Prog) (hunit : ∀ q ∈ qs, cost q = 1) :
    cost (ofPrims qs) = chainCost qs.length := by
  match qs with
  | [] => rfl
  | [q] =>
    simp only [ofPrims, List.length_singleton, chainCost]
    exact hunit q (List.Mem.head [])
  | q1 :: q2 :: rest =>
    simp only [ofPrims, cost, List.length_cons]
    have hq1 : cost q1 = 1 := hunit q1 (List.Mem.head _)
    have ih := cost_ofPrims_unit (q2 :: rest) (fun q hq => hunit q (List.Mem.tail q1 hq))
    simp only [List.length_cons] at ih
    rw [hq1, ih]
    simp only [chainCost]
    omega

theorem stepCount_ofPrims_unit (qs : List Prog) (hunit : ∀ q ∈ qs, stepCount q = 1) :
    stepCount (ofPrims qs) = qs.length := by
  match qs with
  | [] => rfl
  | [q] =>
    simp only [ofPrims, List.length_singleton]
    exact hunit q (List.Mem.head [])
  | q1 :: q2 :: rest =>
    simp only [ofPrims, stepCount, List.length_cons]
    have hq1 : stepCount q1 = 1 := hunit q1 (List.Mem.head _)
    have ih := stepCount_ofPrims_unit (q2 :: rest) (fun q hq => hunit q (List.Mem.tail q1 hq))
    rw [hq1, ih]
    simp only [List.length_cons]
    omega

theorem D4Op.unit_cost_toProgs (d : D4Op) : ∀ q ∈ d.toProgs, cost q = 1 := by
  cases d <;> intro q hq <;> simp [D4Op.toProgs] at hq <;> rcases hq with rfl | rfl <;> rfl

theorem D4Op.unit_stepCount_toProgs (d : D4Op) : ∀ q ∈ d.toProgs, stepCount q = 1 := by
  cases d <;> intro q hq <;> simp [D4Op.toProgs] at hq <;> rcases hq with rfl | rfl <;> rfl

/-- Reify a normalized `(D4Op, List ColorOp)` pair into its unique canonical `Prog`. -/
def reify (d : D4Op) (ops : List ColorOp) : Prog :=
  ofPrims (d.toProgs ++ ops.map ColorOp.toProg)

/-- Algebraic normal-form rewriter collapsing `D4` symmetries, identities, and redundant color ops. -/
def canonicalize (p : Prog) : Prog :=
  let (d, rawOps) := extract p
  reify d (reduceColorOps rawOps)

/-- Semantic soundness: `canonicalize p` evaluates identically to `p` on every grid `g`. -/
theorem canonicalize_sound (p : Prog) (g : Grid) :
    eval (canonicalize p) g = eval p g := by
  unfold canonicalize reify
  have hex := extract_sound p g
  revert hex
  cases extract p with
  | mk d rawOps =>
    dsimp only
    intro hex
    rw [eval_ofPrims, evalList_append, D4Op.evalList_toProgs, evalList_map_toProg,
      evalColorOps_reduceColorOps]
    exact hex

private theorem unit_cost_reify_tokens (d : D4Op) (ops : List ColorOp) :
    ∀ q ∈ d.toProgs ++ ops.map ColorOp.toProg, cost q = 1 := by
  intro q hq
  rw [List.mem_append] at hq
  rcases hq with hd | hc
  · exact D4Op.unit_cost_toProgs d q hd
  · rw [List.mem_map] at hc
    obtain ⟨op, _, rfl⟩ := hc
    exact op.cost_toProg

private theorem unit_stepCount_reify_tokens (d : D4Op) (ops : List ColorOp) :
    ∀ q ∈ d.toProgs ++ ops.map ColorOp.toProg, stepCount q = 1 := by
  intro q hq
  rw [List.mem_append] at hq
  rcases hq with hd | hc
  · exact D4Op.unit_stepCount_toProgs d q hd
  · rw [List.mem_map] at hc
    obtain ⟨op, _, rfl⟩ := hc
    exact op.stepCount_toProg

/-- Description-length monotonicity: `canonicalize` never increases program `cost`. -/
theorem canonicalize_cost_le (p : Prog) :
    cost (canonicalize p) ≤ cost p := by
  unfold canonicalize reify
  have hprim := extract_primCount_le p
  revert hprim
  cases extract p with
  | mk d rawOps =>
    dsimp only
    intro hprim
    rw [cost_ofPrims_unit _ (unit_cost_reify_tokens d (reduceColorOps rawOps))]
    rw [List.length_append, D4Op.length_toProgs, List.length_map]
    have hred := length_reduceColorOps_le rawOps
    have hlen : d.primCount + (reduceColorOps rawOps).length ≤ stepCount p := by omega
    exact Nat.le_trans (chainCost_mono hlen) (chainCost_stepCount_le_cost p)

/-- Primitive-count monotonicity: `canonicalize` never increases `stepCount`. -/
theorem canonicalize_stepCount_le (p : Prog) :
    stepCount (canonicalize p) ≤ stepCount p := by
  unfold canonicalize reify
  have hprim := extract_primCount_le p
  revert hprim
  cases extract p with
  | mk d rawOps =>
    dsimp only
    intro hprim
    rw [stepCount_ofPrims_unit _ (unit_stepCount_reify_tokens d (reduceColorOps rawOps))]
    rw [List.length_append, D4Op.length_toProgs, List.length_map]
    have hred := length_reduceColorOps_le rawOps
    omega

private theorem extract_ofPrims_tokens (qs : List Prog) :
    extract (ofPrims qs) =
      qs.foldl (fun acc q =>
        let (d1, c1) := acc
        let (d2, c2) := extract q
        (D4Op.seq d1 d2, c1 ++ c2)) (.id, []) := by
  have hgen : ∀ (qs : List Prog) (dAcc : D4Op) (cAcc : List ColorOp),
      (let (d, c) := extract (ofPrims qs); (D4Op.seq dAcc d, cAcc ++ c)) =
        qs.foldl (fun acc q =>
          let (d1, c1) := acc
          let (d2, c2) := extract q
          (D4Op.seq d1 d2, c1 ++ c2)) (dAcc, cAcc) := by
    intro qs
    induction qs with
    | nil =>
      intro dAcc cAcc
      simp [ofPrims, extract, D4Op.seq_id_right]
    | cons q1 rest ih =>
      cases rest with
      | nil =>
        intro dAcc cAcc
        simp only [ofPrims, List.foldl]
      | cons q2 tail =>
        intro dAcc cAcc
        simp only [ofPrims, extract, List.foldl]
        have ihStep := ih
        revert ihStep
        cases hq1 : extract q1 with
        | mk d1 c1 =>
          intro ihStep
          have hcall := ihStep (D4Op.seq dAcc d1) (cAcc ++ c1)
          simp only [List.foldl] at hcall
          revert hcall
          cases extract (ofPrims (q2 :: tail)) with
          | mk dRest cRest =>
            dsimp only
            intro hcall
            rw [← D4Op.seq_assoc, ← List.append_assoc, hcall]
  have h0 := hgen qs .id []
  revert h0
  cases extract (ofPrims qs) with
  | mk d c =>
    dsimp only
    rw [D4Op.seq_id_left, List.nil_append]
    exact fun h => h

private theorem foldl_colorProg_tokens (ops : List ColorOp) (dAcc : D4Op) (cAcc : List ColorOp) :
    (ops.map ColorOp.toProg).foldl (fun acc q =>
      let (d1, c1) := acc
      let (d2, c2) := extract q
      (D4Op.seq d1 d2, c1 ++ c2)) (dAcc, cAcc) = (dAcc, cAcc ++ ops) := by
  induction ops generalizing cAcc with
  | nil => simp
  | cons op rest ih =>
    cases op <;>
    · simp only [List.map, ColorOp.toProg, List.foldl, extract, D4Op.seq_id_right]
      rw [ih (cAcc ++ [_]), List.append_assoc]
      rfl

private theorem extract_reify (d : D4Op) (ops : List ColorOp) :
    extract (reify d ops) = (d, ops) := by
  unfold reify
  rw [extract_ofPrims_tokens, List.foldl_append]
  have hd :
      d.toProgs.foldl (fun acc q =>
        let (d1, c1) := acc
        let (d2, c2) := extract q
        (D4Op.seq d1 d2, c1 ++ c2)) (.id, []) = (d, []) := by
    cases d <;> rfl
  rw [hd, foldl_colorProg_tokens, List.nil_append]

/-- Normal-form idempotence: canonicalizing an already canonical program leaves it unchanged. -/
theorem canonicalize_idempotent (p : Prog) :
    canonicalize (canonicalize p) = canonicalize p := by
  unfold canonicalize
  cases extract p with
  | mk d rawOps =>
    dsimp only
    rw [extract_reify]
    dsimp only
    rw [reduceColorOps_of_isReduced (isReducedColorOps_reduceColorOps rawOps)]

/-- Concrete normal-form check: `rot90^4` collapses syntactically to `Prog.id`. -/
theorem canonicalize_rot90_four :
    canonicalize (.seq .rot90 (.seq .rot90 (.seq .rot90 .rot90))) = .id := rfl

/-- Concrete normal-form check: `rot90 ∘ flipH` (`seq flipH rot90`) rewrites to `seq rot270 flipH`. -/
theorem canonicalize_rot90_flipH :
    canonicalize (.seq .flipH .rot90) = .seq .rot270 .flipH := rfl

/-- Concrete normal-form check: `recolor c c` collapses syntactically to `Prog.id`. -/
theorem canonicalize_recolor_self (c : Nat) :
    canonicalize (.recolor c c) = .id := by
  simp only [canonicalize, extract, reduceColorOps, insertColorOp, nat_beq_self]
  rfl

/-- Concrete normal-form check: `maskColor c ∘ maskColor c` collapses to `maskColor c`. -/
theorem canonicalize_maskColor_idem (c : Nat) :
    canonicalize (.seq (.maskColor c) (.maskColor c)) = .maskColor c := by
  simp only [canonicalize, extract, List.cons_append, List.nil_append, reduceColorOps,
    insertColorOp, nat_beq_self]
  rfl

end CompositionalGridSynth
