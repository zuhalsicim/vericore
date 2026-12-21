-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reversible Operator Algebra and Verified Gate-Circuit Optimization

## Physical Meaning
In reversible classical and stabilizer quantum mechanics, physical evolution is composed of discrete,
bijective, local operator gates (`X`, `Z`, `CNOT`, `SWAP`) acting on finite wire registers.
Unlike dissipative continuum approximations or unverified floating-point matrix exponentials
`exp(-i H t)` that lose unitarity via truncation error, algebraic circuit compilers optimize
operator sequences by exploiting two exact finitary symmetries:
1. **Involutive Self-Inversion** (`G · G = I`): back-to-back identical reversible gates cancel
   with zero residual error.
2. **Spacelike / Disjoint-Support Commutativity** (`G₁ · G₂ = G₂ · G₁`): operators acting on
   disjoint wire supports commute, allowing non-adjacent inverse pairs separated by spacelike
   operations to migrate together and annihilate.

## Why Synthetic Continuum Math Fails
Representing an `n`-wire operator as a dense `2^n × 2^n` complex floating-point matrix incurs
exponential memory blowup and accumulates `O(L · ε_mach)` unitarity drift across circuit depth `L`.
Symbolic rewriting over exact algebraic involutions and disjoint-wire commutators executes in
polynomial time in gate count while preserving exact microscopic semantics bit-for-bit.

## Constructive Proof Strategy
We formalize `Gate` (`notGate`, `phaseGate`, `cnotGate`, `swapGate`) acting on `State` (computational
wire map plus `ℤ₂` phase parity), prove `evalGate_involutive` and linear-size support-factorized
`disjointSupport_commute`, and verify both linear peephole cancellation (`cancelAdjacent`) and
commutation-driven canonical optimization (`optimize`): both passes preserve exact functional
semantics (`evalCircuit (optimize c) = evalCircuit c`) and never increase gate count
(`(optimize c).length ≤ c.length`).
-/

namespace Finitum.Operators

/-- Concrete reversible / stabilizer gate primitives over natural-number wire indices. -/
inductive Gate where
  | notGate (target : Nat)
  | phaseGate (target : Nat)
  | cnotGate (control : Nat) (target : Nat)
  | swapGate (w1 : Nat) (w2 : Nat)
  deriving DecidableEq, Repr

/-- Register state consisting of boolean wire occupancies and a global `ℤ₂` phase-parity bit. -/
structure State where
  wires : Nat → Bool
  phase : Bool

/-- Structural extensionality for `State`. -/
theorem State.ext {s1 s2 : State}
    (hWires : ∀ x : Nat, s1.wires x = s2.wires x)
    (hPhase : s1.phase = s2.phase) : s1 = s2 := by
  cases s1
  cases s2
  simp only [mk.injEq]
  exact ⟨funext hWires, hPhase⟩

/-- Exact reversible state transition semantics of a single `Gate`. -/
def evalGate (g : Gate) (s : State) : State :=
  match g with
  | .notGate t =>
    { wires := fun x => if x = t then !(s.wires x) else s.wires x
      phase := s.phase }
  | .phaseGate t =>
    { wires := s.wires
      phase := bne s.phase (s.wires t) }
  | .cnotGate c t =>
    if c = t then
      s
    else
      { wires := fun x => if x = t then bne (s.wires t) (s.wires c) else s.wires x
        phase := s.phase }
  | .swapGate u v =>
    { wires := fun x =>
        if x = u then s.wires v
        else if x = v then s.wires u
        else s.wires x
      phase := s.phase }

/-- XOR associativity-commutativity swap helper on `Bool`. -/
theorem bne_right_comm (p a b : Bool) : bne (bne p a) b = bne (bne p b) a := by
  cases p <;> cases a <;> cases b <;> rfl

/-- XOR self-cancellation helper on `Bool`. -/
theorem bne_cancel_right (p a : Bool) : bne (bne p a) a = p := by
  cases p <;> cases a <;> rfl

/-- **Exact Gate Involution Theorem**:
Every gate `g : Gate` is its own exact two-sided inverse (`evalGate g (evalGate g s) = s`). -/
theorem evalGate_involutive (g : Gate) (s : State) :
    evalGate g (evalGate g s) = s := by
  cases g with
  | notGate t =>
    apply State.ext
    · intro x
      simp only [evalGate]
      cases Decidable.em (x = t) with
      | inl hxt =>
        simp only [hxt, ↓reduceIte]
        cases s.wires t <;> rfl
      | inr hxt =>
        simp [hxt]
    · rfl
  | phaseGate t =>
    apply State.ext
    · intro _; rfl
    · simp only [evalGate, bne_cancel_right]
  | cnotGate c t =>
    rcases Decidable.em (c = t) with hEq | hEq
    · simp [evalGate, hEq]
    · apply State.ext
      · intro x
        simp only [evalGate, hEq, ↓reduceIte]
        rcases Decidable.em (x = t) with hxt | hxt
        · subst hxt
          simp only [↓reduceIte, bne_cancel_right]
        · simp [hxt]
      · simp [evalGate, hEq]
  | swapGate u v =>
    apply State.ext
    · intro x
      simp only [evalGate]
      rcases Decidable.em (x = u) with hxu | hxu
      · subst hxu
        rcases Decidable.em (x = v) with huv | huv
        · subst huv; simp
        · have hvu : v ≠ x := fun h => huv h.symm
          simp [hvu]
      · rcases Decidable.em (x = v) with hxv | hxv
        · subst hxv
          simp [hxu]
        · simp [hxu, hxv]
    · rfl

/-- Decidable predicate testing whether wire `x` lies in the active support of gate `g`. -/
def touchesWire (x : Nat) : Gate → Bool
  | .notGate t => x == t
  | .phaseGate t => x == t
  | .cnotGate c t => (x == c) || (x == t)
  | .swapGate u v => (x == u) || (x == v)

/-- Decidable test checking that two gates act on strictly disjoint sets of wires. -/
def disjointSupport (g1 g2 : Gate) : Bool :=
  match g1 with
  | .notGate t => !(touchesWire t g2)
  | .phaseGate t => !(touchesWire t g2)
  | .cnotGate c t => !(touchesWire c g2) && !(touchesWire t g2)
  | .swapGate u v => !(touchesWire u g2) && !(touchesWire v g2)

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

/-- Constructive `x == x = true` on `Nat` (`Nat.beq_refl`, zero axioms). -/
theorem nat_beq_self (x : Nat) : (x == x) = true :=
  Nat.beq_refl x

/-- Constructive boolean negation inversion `(!b) = true → b = false` (zero axioms). -/
theorem bool_eq_false_of_not_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b
  · rfl
  · contradiction

/-- If `touchesWire x g = false`, `evalGate g` leaves wire `x` completely untouched. -/
theorem evalGate_untouched (g : Gate) (s : State) (x : Nat)
    (hUntouched : touchesWire x g = false) :
    (evalGate g s).wires x = s.wires x := by
  cases g with
  | notGate t =>
    have hNe : x ≠ t := Nat.ne_of_beq_eq_false hUntouched
    change (if x = t then !(s.wires x) else s.wires x) = s.wires x
    exact ite_false_eq _ _ hNe
  | phaseGate _ =>
    rfl
  | cnotGate c t =>
    have hPair : (x == c) = false ∧ (x == t) = false := Bool.or_eq_false_iff.mp hUntouched
    have hNeT : x ≠ t := Nat.ne_of_beq_eq_false hPair.2
    rcases Decidable.em (c = t) with hct | hct
    · change (if c = t then s else _).wires x = s.wires x
      rw [ite_true_eq _ _ hct]
    · change (if c = t then s else _).wires x = s.wires x
      rw [ite_false_eq _ _ hct]
      dsimp only
      exact ite_false_eq _ _ hNeT
  | swapGate u v =>
    have hPair : (x == u) = false ∧ (x == v) = false := Bool.or_eq_false_iff.mp hUntouched
    have hNeU : x ≠ u := Nat.ne_of_beq_eq_false hPair.1
    have hNeV : x ≠ v := Nat.ne_of_beq_eq_false hPair.2
    change (if x = u then s.wires v else if x = v then s.wires u else s.wires x) = s.wires x
    rw [ite_false_eq _ _ hNeU, ite_false_eq _ _ hNeV]

/-- If two states `s1` and `s2` agree on every wire touched by `g`, then `evalGate g s1` and
`evalGate g s2` agree on all wires touched by `g`. -/
theorem evalGate_congr_touched (g : Gate) (s1 s2 : State) (x : Nat)
    (hAgree : ∀ y : Nat, touchesWire y g = true → s1.wires y = s2.wires y)
    (hTouchX : touchesWire x g = true) :
    (evalGate g s1).wires x = (evalGate g s2).wires x := by
  cases g with
  | notGate t =>
    have hEq : x = t := Nat.eq_of_beq_eq_true hTouchX
    subst hEq
    have ht : s1.wires x = s2.wires x := hAgree x (nat_beq_self x)
    change (if x = x then !(s1.wires x) else s1.wires x) =
      (if x = x then !(s2.wires x) else s2.wires x)
    rw [ite_true_eq _ _ rfl, ite_true_eq _ _ rfl, ht]
  | phaseGate t =>
    have hEq : x = t := Nat.eq_of_beq_eq_true hTouchX
    subst hEq
    exact hAgree x (nat_beq_self x)
  | cnotGate c t =>
    have hc : s1.wires c = s2.wires c :=
      hAgree c (by dsimp only [touchesWire]; rw [nat_beq_self c, Bool.true_or])
    have ht : s1.wires t = s2.wires t :=
      hAgree t (by dsimp only [touchesWire]; rw [nat_beq_self t, Bool.or_true])
    have hOr : (x == c) = true ∨ (x == t) = true := (Bool.or_eq_true _ _).mp hTouchX
    rcases Decidable.em (c = t) with hct | hct
    · change (if c = t then s1 else _).wires x = (if c = t then s2 else _).wires x
      rw [ite_true_eq _ _ hct, ite_true_eq _ _ hct]
      rcases hOr with hxc | hxt
      · rw [Nat.eq_of_beq_eq_true hxc]; exact hc
      · rw [Nat.eq_of_beq_eq_true hxt]; exact ht
    · change (if c = t then s1 else _).wires x = (if c = t then s2 else _).wires x
      rw [ite_false_eq _ _ hct, ite_false_eq _ _ hct]
      dsimp only
      rcases hOr with hxc | hxt
      · rw [Nat.eq_of_beq_eq_true hxc, ite_false_eq _ _ hct, ite_false_eq _ _ hct]
        exact hc
      · rw [Nat.eq_of_beq_eq_true hxt, ite_true_eq _ _ rfl, ite_true_eq _ _ rfl, hc, ht]
  | swapGate u v =>
    have hu : s1.wires u = s2.wires u :=
      hAgree u (by dsimp only [touchesWire]; rw [nat_beq_self u, Bool.true_or])
    have hv : s1.wires v = s2.wires v :=
      hAgree v (by dsimp only [touchesWire]; rw [nat_beq_self v, Bool.or_true])
    have hOr : (x == u) = true ∨ (x == v) = true := (Bool.or_eq_true _ _).mp hTouchX
    change (if x = u then s1.wires v else if x = v then s1.wires u else s1.wires x) =
      (if x = u then s2.wires v else if x = v then s2.wires u else s2.wires x)
    rcases hOr with hxu | hxv
    · rw [Nat.eq_of_beq_eq_true hxu, ite_true_eq _ _ rfl, ite_true_eq _ _ rfl]
      exact hv
    · rw [Nat.eq_of_beq_eq_true hxv]
      rcases Decidable.em (v = u) with hvu | hvu
      · rw [ite_true_eq _ _ hvu, ite_true_eq _ _ hvu]
        exact hv
      · rw [ite_false_eq _ _ hvu, ite_false_eq _ _ hvu, ite_true_eq _ _ rfl, ite_true_eq _ _ rfl]
        exact hu

/-- Every wire touched by `g1` is untouched by `g2` whenever `disjointSupport g1 g2 = true`. -/
theorem disjointSupport_separates {g1 g2 : Gate} (hDisj : disjointSupport g1 g2 = true)
    (y : Nat) (hTouch1 : touchesWire y g1 = true) :
    touchesWire y g2 = false := by
  cases g1 with
  | notGate t =>
    rw [Nat.eq_of_beq_eq_true hTouch1]
    exact bool_eq_false_of_not_true hDisj
  | phaseGate t =>
    rw [Nat.eq_of_beq_eq_true hTouch1]
    exact bool_eq_false_of_not_true hDisj
  | cnotGate c t =>
    have hPair : (!touchesWire c g2) = true ∧ (!touchesWire t g2) = true :=
      (Bool.and_eq_true _ _).mp hDisj
    rcases (Bool.or_eq_true _ _).mp hTouch1 with hyc | hyt
    · rw [Nat.eq_of_beq_eq_true hyc]; exact bool_eq_false_of_not_true hPair.1
    · rw [Nat.eq_of_beq_eq_true hyt]; exact bool_eq_false_of_not_true hPair.2
  | swapGate u v =>
    have hPair : (!touchesWire u g2) = true ∧ (!touchesWire v g2) = true :=
      (Bool.and_eq_true _ _).mp hDisj
    rcases (Bool.or_eq_true _ _).mp hTouch1 with hyu | hyv
    · rw [Nat.eq_of_beq_eq_true hyu]; exact bool_eq_false_of_not_true hPair.1
    · rw [Nat.eq_of_beq_eq_true hyv]; exact bool_eq_false_of_not_true hPair.2

/-- Phase increment contributed by a gate `g` applied to `s`. -/
def phaseDelta (g : Gate) (s : State) : Bool :=
  match g with
  | .phaseGate t => s.wires t
  | _ => false

/-- Characterization of `(evalGate g s).phase` via `phaseDelta`. -/
theorem evalGate_phase (g : Gate) (s : State) :
    (evalGate g s).phase = bne s.phase (phaseDelta g s) := by
  cases g with
  | notGate _ => simp [evalGate, phaseDelta]
  | phaseGate _ => rfl
  | cnotGate c t =>
    rcases Decidable.em (c = t) with hct | hct <;> simp [evalGate, phaseDelta, hct]
  | swapGate _ _ => simp [evalGate, phaseDelta]

/-- `phaseDelta g` is unaffected by another gate acting on disjoint wires. -/
theorem phaseDelta_invariant_of_untouched (g1 g2 : Gate) (s : State)
    (hSep : ∀ y : Nat, touchesWire y g1 = true → touchesWire y g2 = false) :
    phaseDelta g1 (evalGate g2 s) = phaseDelta g1 s := by
  cases g1 with
  | phaseGate t =>
    simp only [phaseDelta]
    apply evalGate_untouched g2 s t
    exact hSep t (nat_beq_self t)
  | notGate _ => rfl
  | cnotGate _ _ => rfl
  | swapGate _ _ => rfl

/-- **Spacelike Disjoint-Support Commutation Theorem**:
Any two gates acting on disjoint wire sets strictly commute (`g1 ∘ g2 = g2 ∘ g1`). -/
theorem disjointSupport_commute {g1 g2 : Gate} (hDisj : disjointSupport g1 g2 = true)
    (s : State) :
    evalGate g1 (evalGate g2 s) = evalGate g2 (evalGate g1 s) := by
  have hSep12 : ∀ y : Nat, touchesWire y g1 = true → touchesWire y g2 = false :=
    disjointSupport_separates hDisj
  have hSep21 : ∀ y : Nat, touchesWire y g2 = true → touchesWire y g1 = false := by
    intro y hy2
    cases h1 : touchesWire y g1 with
    | false => rfl
    | true =>
      have hFalse := hSep12 y h1
      rw [hy2] at hFalse
      contradiction
  apply State.ext
  · intro x
    cases hx1 : touchesWire x g1 with
    | true =>
      have hx2 : touchesWire x g2 = false := hSep12 x hx1
      rw [evalGate_untouched g2 (evalGate g1 s) x hx2]
      apply evalGate_congr_touched g1 (evalGate g2 s) s x _ hx1
      intro y hy1
      exact evalGate_untouched g2 s y (hSep12 y hy1)
    | false =>
      cases hx2 : touchesWire x g2 with
      | true =>
        rw [evalGate_untouched g1 (evalGate g2 s) x hx1]
        symm
        apply evalGate_congr_touched g2 (evalGate g1 s) s x _ hx2
        intro y hy2
        exact evalGate_untouched g1 s y (hSep21 y hy2)
      | false =>
        rw [evalGate_untouched g1 (evalGate g2 s) x hx1]
        rw [evalGate_untouched g2 s x hx2]
        rw [evalGate_untouched g2 (evalGate g1 s) x hx2]
        rw [evalGate_untouched g1 s x hx1]
  · rw [evalGate_phase, evalGate_phase, evalGate_phase, evalGate_phase]
    rw [phaseDelta_invariant_of_untouched g1 g2 s hSep12]
    rw [phaseDelta_invariant_of_untouched g2 g1 s hSep21]
    exact bne_right_comm s.phase (phaseDelta g2 s) (phaseDelta g1 s)

/-- Sequential left-to-right circuit execution over a list of reversible gates. -/
def evalCircuit : List Gate → State → State
  | [], s => s
  | g :: rest, s => evalCircuit rest (evalGate g s)

/-- Linear-time adjacent involutive peephole step (`g :: g :: rest ↦ rest`). -/
def pushAdjacent (g : Gate) : List Gate → List Gate
  | [] => [g]
  | h :: rest => if g == h then rest else g :: h :: rest

/-- Stack-based adjacent-pair cancellation pass. -/
def cancelAdjacent (c : List Gate) : List Gate :=
  c.foldr pushAdjacent []

/-- Semantics lemma for `pushAdjacent`. -/
theorem evalCircuit_pushAdjacent (g : Gate) (acc : List Gate) (s : State) :
    evalCircuit (pushAdjacent g acc) s = evalCircuit (g :: acc) s := by
  cases acc with
  | nil => rfl
  | cons h rest =>
    unfold pushAdjacent
    rcases Decidable.em ((g == h) = true) with hEq | hEq
    · simp only [hEq, ↓reduceIte]
      have hgEq : g = h := beq_iff_eq.mp hEq
      subst hgEq
      simp only [evalCircuit, evalGate_involutive]
    · simp [hEq]

/-- Length bound for `pushAdjacent`. -/
theorem length_pushAdjacent_le (g : Gate) (acc : List Gate) :
    (pushAdjacent g acc).length ≤ acc.length + 1 := by
  cases acc with
  | nil => simp [pushAdjacent]
  | cons h rest =>
    unfold pushAdjacent
    rcases Decidable.em ((g == h) = true) with hEq | hEq <;> simp [hEq] <;> omega

/-- **Peephole Semantics Preservation Theorem**: `cancelAdjacent` preserves exact circuit semantics. -/
theorem evalCircuit_cancelAdjacent (c : List Gate) :
    evalCircuit (cancelAdjacent c) = evalCircuit c := by
  funext s
  induction c generalizing s with
  | nil => rfl
  | cons g rest ih =>
    unfold cancelAdjacent
    simp only [List.foldr, evalCircuit_pushAdjacent, evalCircuit]
    exact ih (evalGate g s)

/-- **Peephole Gate-Count Bound**: `cancelAdjacent` never increases circuit length. -/
theorem length_cancelAdjacent_le (c : List Gate) :
    (cancelAdjacent c).length ≤ c.length := by
  induction c with
  | nil => decide
  | cons g rest ih =>
    simp only [cancelAdjacent] at ih ⊢
    simp only [List.foldr, List.length_cons]
    have hStep := length_pushAdjacent_le g (rest.foldr pushAdjacent [])
    omega

/-- Deterministic canonical ordering key enabling spacelike gates to sort into canonical order
so separated matching gates become adjacent and annihilate. -/
def gateRank : Gate → Nat
  | .notGate t => 4 * t
  | .phaseGate t => 4 * t + 1
  | .cnotGate c t => 4 * (c + t) + 2
  | .swapGate u v => 4 * (u + v) + 3

/-- Commutation-aware canonical insertion with immediate involutive annihilation. -/
def insertOrCancel (g : Gate) : List Gate → List Gate
  | [] => [g]
  | h :: rest =>
    if g == h then
      rest
    else if disjointSupport g h && decide (gateRank g < gateRank h) then
      h :: insertOrCancel g rest
    else
      g :: h :: rest

/-- Full algebraic circuit optimizer combining disjoint-wire commutation and `G² = I` cancellation. -/
def optimize (c : List Gate) : List Gate :=
  c.foldr insertOrCancel []

/-- Semantics preservation of `insertOrCancel` across involutive cancellation and commutation. -/
theorem evalCircuit_insertOrCancel (g : Gate) (acc : List Gate) (s : State) :
    evalCircuit (insertOrCancel g acc) s = evalCircuit (g :: acc) s := by
  induction acc generalizing s with
  | nil => rfl
  | cons h rest ih =>
    unfold insertOrCancel
    cases hEq : (g == h) with
    | true =>
      simp only [↓reduceIte]
      have hgEq : g = h := beq_iff_eq.mp hEq
      subst hgEq
      simp only [evalCircuit, evalGate_involutive]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hComm : (disjointSupport g h && decide (gateRank g < gateRank h)) with
      | true =>
        simp only [↓reduceIte, evalCircuit]
        rw [ih (evalGate h s)]
        simp only [evalCircuit]
        have hDisj : disjointSupport g h = true := (Bool.and_eq_true _ _).mp hComm |>.1
        rw [disjointSupport_commute hDisj s]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]

/-- Gate-count bound for `insertOrCancel`. -/
theorem length_insertOrCancel_le (g : Gate) (acc : List Gate) :
    (insertOrCancel g acc).length ≤ acc.length + 1 := by
  induction acc with
  | nil => simp [insertOrCancel]
  | cons h rest ih =>
    unfold insertOrCancel
    cases hEq : (g == h) with
    | true =>
      simp only [↓reduceIte, List.length_cons]; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hComm : (disjointSupport g h && decide (gateRank g < gateRank h)) with
      | true =>
        simp only [↓reduceIte, List.length_cons]
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega

/-- **Verified Optimizer Semantics Theorem**:
`optimize` preserves the exact state-to-state operator of every circuit `c`. -/
theorem evalCircuit_optimize (c : List Gate) :
    evalCircuit (optimize c) = evalCircuit c := by
  funext s
  induction c generalizing s with
  | nil => rfl
  | cons g rest ih =>
    unfold optimize
    simp only [List.foldr, evalCircuit_insertOrCancel, evalCircuit]
    exact ih (evalGate g s)

/-- **Verified Optimizer Gate-Count Theorem**:
`optimize` never increases the gate count of any circuit `c`. -/
theorem optimize_length_le (c : List Gate) :
    (optimize c).length ≤ c.length := by
  induction c with
  | nil => decide
  | cons g rest ih =>
    simp only [optimize] at ih ⊢
    simp only [List.foldr, List.length_cons]
    have hStep := length_insertOrCancel_le g (rest.foldr insertOrCancel [])
    omega

/-- Concrete witness: `optimize` commutes spacelike gates across 4 wires and annihilates two
nested non-adjacent inverse pairs, shrinking a 5-gate circuit down to 1 gate. -/
theorem nonlocal_commutation_cancellation_witness :
    optimize [.notGate 0, .phaseGate 2, .cnotGate 3 4, .phaseGate 2, .notGate 0] =
      [.cnotGate 3 4] := by
  decide

end Finitum.Operators
