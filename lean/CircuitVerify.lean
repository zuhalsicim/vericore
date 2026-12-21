-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

/-!
# Constructive Verification of 3-Qubit Self-Inverse Circuit Cancellation & Pass Ordering

Formalizes computational-basis reversible 1-, 2-, and 3-qubit self-inverse gates (`x`, `cx`, `swap`,
`ccx` Toffoli, and `cswap` Fredkin) together with Qiskit `init_stage` pass-ordering semantics
(inspired by `Qiskit/qiskit#17753`, running `InverseCancellation` prior to `generate_unroll_3q`).

All proofs are 100% constructive (`zero sorryAx`, `zero Classical.choice`, `zero Lean.ofReduceBool`,
`zero Lean.trustCompiler`).
-/

namespace CircuitVerify

/-- Computational basis state mapping each natural-number wire index to its boolean occupancy. -/
abbrev State := Nat → Bool

/-- Reversible 1-, 2-, and 3-qubit computational-basis self-inverse gates. -/
inductive Gate where
  | x (q : Nat)
  | cx (c t : Nat)
  | swap (a b : Nat)
  | ccx (c1 c2 t : Nat)
  | cswap (c a b : Nat)
  deriving DecidableEq, Repr

/-- Decidable well-formedness check ensuring control wires are distinct from target wires. -/
def wellFormedGate : Gate → Bool
  | .x _ => true
  | .cx c t => c != t
  | .swap _ _ => true
  | .ccx c1 c2 t => (c1 != t) && (c2 != t)
  | .cswap c a b => (c != a) && (c != b)

/-- Propositional well-formedness predicate for reversible gates. -/
abbrev WellFormedGate (g : Gate) : Prop :=
  wellFormedGate g = true

/-- Helper wire transposition operator exchanging wires `a` and `b`. -/
def swapMap (a b : Nat) (s : State) : State :=
  fun i =>
    if i = a then s b
    else if i = b then s a
    else s i

/-- Computational-basis transition semantics for a single reversible gate. -/
def applyGate (g : Gate) (s : State) : State :=
  match g with
  | .x q =>
    fun i => if i = q then !(s q) else s i
  | .cx c t =>
    fun i => if i = t then bne (s t) (s c) else s i
  | .swap a b =>
    swapMap a b s
  | .ccx c1 c2 t =>
    fun i => if i = t then bne (s t) (s c1 && s c2) else s i
  | .cswap c a b =>
    match s c with
    | true => swapMap a b s
    | false => s

/-- Constructive `if`-reduction when `c` holds (`Decidable.rec`, zero axioms). -/
theorem ite_true_eq {α : Sort u} {c : Prop} [inst : Decidable c] (u v : α) (h : c) :
    (if c then u else v) = u :=
  match inst with
  | isTrue _ => rfl
  | isFalse hn => absurd h hn

/-- Constructive `if`-reduction when `¬ c` holds (`Decidable.rec`, zero axioms). -/
theorem ite_false_eq {α : Sort u} {c : Prop} [inst : Decidable c] (u v : α) (hn : ¬ c) :
    (if c then u else v) = v :=
  match inst with
  | isTrue h => absurd h hn
  | isFalse _ => rfl

/-- Boolean XOR self-cancellation `bne (bne a b) b = a`. -/
theorem bne_self_right (a b : Bool) : bne (bne a b) b = a := by
  cases a <;> cases b <;> rfl

/-- `swapMap a b` is involutive for all wire indices `a, b`. -/
theorem swapMap_involutive (a b : Nat) (s : State) :
    swapMap a b (swapMap a b s) = s := by
  funext i
  dsimp only [swapMap]
  rcases Decidable.em (i = a) with hia | hia
  · subst hia
    rw [ite_true_eq _ _ rfl]
    rcases Decidable.em (b = i) with hbi | hbi
    · subst hbi
      rw [ite_true_eq _ _ rfl]
    · rw [ite_false_eq _ _ hbi, ite_true_eq _ _ rfl]
  · rw [ite_false_eq _ _ hia]
    rcases Decidable.em (i = b) with hib | hib
    · subst hib
      rw [ite_true_eq _ _ rfl, ite_true_eq _ _ rfl]
    · rw [ite_false_eq _ _ hib, ite_false_eq _ _ hia, ite_false_eq _ _ hib]

/-! ### Section 1: Gate Involution Theorems -/

/-- Pauli-`X` (`NOT`) is unconditionally involutive. -/
theorem x_involutive (q : Nat) (s : State) :
    applyGate (.x q) (applyGate (.x q) s) = s := by
  funext i
  dsimp only [applyGate]
  rcases Decidable.em (i = q) with hiq | hiq
  · subst hiq
    rw [ite_true_eq _ _ rfl, ite_true_eq _ _ rfl]
    cases s i <;> rfl
  · rw [ite_false_eq _ _ hiq, ite_false_eq _ _ hiq]

/-- Controlled-NOT (`cx c t`) is involutive whenever `c ≠ t`. -/
theorem cx_involutive (c t : Nat) (hct : c ≠ t) (s : State) :
    applyGate (.cx c t) (applyGate (.cx c t) s) = s := by
  funext i
  dsimp only [applyGate]
  rcases Decidable.em (i = t) with hit | hit
  · subst hit
    rw [ite_true_eq _ _ rfl, ite_true_eq _ _ rfl, ite_false_eq _ _ hct]
    exact bne_self_right (s i) (s c)
  · rw [ite_false_eq _ _ hit, ite_false_eq _ _ hit]

/-- Two-wire `swap` is unconditionally involutive. -/
theorem swap_involutive (a b : Nat) (s : State) :
    applyGate (.swap a b) (applyGate (.swap a b) s) = s :=
  swapMap_involutive a b s

/-- Three-qubit Toffoli (`ccx c1 c2 t`) is involutive whenever `c1 ≠ t` and `c2 ≠ t`. -/
theorem ccx_involutive (c1 c2 t : Nat) (h1 : c1 ≠ t) (h2 : c2 ≠ t) (s : State) :
    applyGate (.ccx c1 c2 t) (applyGate (.ccx c1 c2 t) s) = s := by
  funext i
  dsimp only [applyGate]
  rcases Decidable.em (i = t) with hit | hit
  · subst hit
    rw [ite_true_eq _ _ rfl, ite_true_eq _ _ rfl, ite_false_eq _ _ h1, ite_false_eq _ _ h2]
    exact bne_self_right (s i) (s c1 && s c2)
  · rw [ite_false_eq _ _ hit, ite_false_eq _ _ hit]

/-- Three-qubit Fredkin (`cswap c a b`) is involutive whenever `c ≠ a` and `c ≠ b`. -/
theorem cswap_involutive (c a b : Nat) (hca : c ≠ a) (hcb : c ≠ b) (s : State) :
    applyGate (.cswap c a b) (applyGate (.cswap c a b) s) = s := by
  dsimp only [applyGate]
  cases hsc : s c with
  | false =>
    dsimp only
    rw [hsc]
  | true =>
    dsimp only
    have hsc' : swapMap a b s c = true := by
      dsimp only [swapMap]
      rw [ite_false_eq _ _ hca, ite_false_eq _ _ hcb]
      exact hsc
    rw [hsc']
    exact swapMap_involutive a b s

/-- Constructive `(x == x) = true` on `Nat` (`Nat.beq_refl`, zero axioms). -/
theorem nat_beq_self (x : Nat) : (x == x) = true :=
  Nat.beq_refl x

/-- Constructive `(u == v) = false` from `u ≠ v` on `Nat` (zero `Classical.choice`). -/
theorem nat_beq_false_of_ne {u v : Nat} (hne : u ≠ v) : (u == v) = false := by
  cases h : (u == v) with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true h) hne

/-- Constructive `(u != v) = true` from `u ≠ v` on `Nat` (zero `Classical.choice`). -/
theorem nat_bne_true_of_ne {u v : Nat} (hne : u ≠ v) : (u != v) = true := by
  change (!(u == v)) = true
  rw [nat_beq_false_of_ne hne]
  rfl

/-- Helper converting `(u != v) = true` on `Nat` into `u ≠ v` (zero `Classical.choice`). -/
theorem ne_of_bne_true {u v : Nat} (h : (u != v) = true) : u ≠ v := by
  intro heq
  subst heq
  change (!(u == u)) = true at h
  rw [nat_beq_self u] at h
  contradiction

/-- Master involution theorem: every `WellFormedGate g` satisfies `applyGate g (applyGate g s) = s`. -/
theorem applyGate_involutive (g : Gate) (hwf : WellFormedGate g) (s : State) :
    applyGate g (applyGate g s) = s := by
  cases g with
  | x q =>
    exact x_involutive q s
  | cx c t =>
    exact cx_involutive c t (ne_of_bne_true hwf) s
  | swap a b =>
    exact swap_involutive a b s
  | ccx c1 c2 t =>
    have hPair := (Bool.and_eq_true _ _).mp hwf
    exact ccx_involutive c1 c2 t (ne_of_bne_true hPair.1) (ne_of_bne_true hPair.2) s
  | cswap c a b =>
    have hPair := (Bool.and_eq_true _ _).mp hwf
    exact cswap_involutive c a b (ne_of_bne_true hPair.1) (ne_of_bne_true hPair.2) s

/-- Every well-formed reversible gate acts injectively on `State`. -/
theorem applyGate_injective (g : Gate) (hwf : WellFormedGate g) {s1 s2 : State}
    (hEq : applyGate g s1 = applyGate g s2) : s1 = s2 := by
  have h := congrArg (applyGate g) hEq
  rw [applyGate_involutive g hwf s1, applyGate_involutive g hwf s2] at h
  exact h

/-- Witness demonstrating why `WellFormedGate` is strictly required: an ill-formed `cx 0 0`
zeroes an active wire and fails to invert itself. -/
theorem illFormed_cx_not_involutive :
    ∃ (q : Nat) (s : State), applyGate (.cx q q) (applyGate (.cx q q) s) ≠ s := by
  refine ⟨0, (fun _ => true), ?_⟩
  intro hEq
  have h0 := congrFun hEq 0
  contradiction

/-! ### Section 2: Sequential Circuit Semantics & Stack-Based Adjacent Inverse Cancellation -/

/-- Left-to-right sequential circuit evaluation. -/
def evalCircuit : List Gate → State → State
  | [], s => s
  | g :: rest, s => evalCircuit rest (applyGate g s)

/-- Evaluating an empty circuit is the identity on `State`. -/
theorem evalCircuit_nil (s : State) :
    evalCircuit [] s = s :=
  rfl

/-- Circuit concatenation composes state transitions left-to-right. -/
theorem evalCircuit_append (c1 c2 : List Gate) (s : State) :
    evalCircuit (c1 ++ c2) s = evalCircuit c2 (evalCircuit c1 s) := by
  induction c1 generalizing s with
  | nil => rfl
  | cons g rest ih =>
    exact ih (applyGate g s)

/-- Back-to-back identical well-formed gates cancel in any circuit context. -/
theorem evalCircuit_cancel_pair (g : Gate) (rest : List Gate) (s : State)
    (hwf : WellFormedGate g) :
    evalCircuit (g :: g :: rest) s = evalCircuit rest s := by
  simp only [evalCircuit, applyGate_involutive g hwf s]

/-- Constructive boolean equality on `Gate` via `decEq` (zero `Classical.choice`). -/
def gateEq (g1 g2 : Gate) : Bool :=
  match decEq g1 g2 with
  | isTrue _  => true
  | isFalse _ => false

/-- `gateEq` is reflexive (`zero` axioms). -/
theorem gateEq_self (g : Gate) : gateEq g g = true := by
  unfold gateEq
  cases decEq g g with
  | isTrue _ => rfl
  | isFalse hn => exact absurd rfl hn

/-- Soundness of `gateEq` (`zero` axioms). -/
theorem eq_of_gateEq_true {g1 g2 : Gate} (h : gateEq g1 g2 = true) : g1 = g2 := by
  unfold gateEq at h
  revert h
  cases decEq g1 g2 with
  | isTrue heq => intro _; exact heq
  | isFalse _ => intro h; cases h

/-- Stack push step for single-pass adjacent self-inverse cancellation. -/
def pushCancel (g : Gate) : List Gate → List Gate
  | [] => [g]
  | top :: rest =>
    match wellFormedGate g && gateEq g top with
    | true => rest
    | false => g :: top :: rest

/-- Single-pass linear-time stack-based self-inverse cancellation pass. -/
def cancelAdjacentInverses (circ : List Gate) : List Gate :=
  circ.foldr pushCancel []

/-- `pushCancel` preserves exact circuit evaluation semantics on all inputs. -/
theorem evalCircuit_pushCancel (g : Gate) (acc : List Gate) (s : State) :
    evalCircuit (pushCancel g acc) s = evalCircuit (g :: acc) s := by
  cases acc with
  | nil => rfl
  | cons top rest =>
    dsimp only [pushCancel]
    cases hCond : (wellFormedGate g && gateEq g top) with
    | true =>
      dsimp only
      have hBoth := (Bool.and_eq_true _ _).mp hCond
      have hEq : g = top := eq_of_gateEq_true hBoth.2
      subst hEq
      exact (evalCircuit_cancel_pair g rest s hBoth.1).symm
    | false =>
      rfl

/-- `pushCancel` increases stack depth by at most 1 gate. -/
theorem pushCancel_length_le (g : Gate) (acc : List Gate) :
    (pushCancel g acc).length ≤ acc.length + 1 := by
  cases acc with
  | nil => simp [pushCancel]
  | cons top rest =>
    dsimp only [pushCancel]
    cases (wellFormedGate g && gateEq g top) <;> simp <;> omega

/-- **Optimizer Soundness**: `cancelAdjacentInverses` preserves exact semantics for all circuits. -/
theorem evalCircuit_cancelAdjacentInverses (circ : List Gate) (s : State) :
    evalCircuit (cancelAdjacentInverses circ) s = evalCircuit circ s := by
  induction circ generalizing s with
  | nil => rfl
  | cons g rest ih =>
    unfold cancelAdjacentInverses
    simp only [List.foldr, evalCircuit_pushCancel, evalCircuit]
    exact ih (applyGate g s)

/-- **Gate-Count Monotonicity**: `cancelAdjacentInverses` never increases gate count. -/
theorem cancelAdjacentInverses_length_le (circ : List Gate) :
    (cancelAdjacentInverses circ).length ≤ circ.length := by
  induction circ with
  | nil => decide
  | cons g rest ih =>
    simp only [cancelAdjacentInverses] at ih ⊢
    simp only [List.foldr, List.length_cons]
    have hStep := pushCancel_length_le g (rest.foldr pushCancel [])
    omega

/-- Any well-formed adjacent pair `[g, g]` annihilates completely to `[]`. -/
theorem cancelAdjacentInverses_pair_eq_nil (g : Gate) (hwf : WellFormedGate g) :
    cancelAdjacentInverses [g, g] = [] := by
  unfold cancelAdjacentInverses pushCancel
  simp only [List.foldr, hwf, gateEq_self g, Bool.true_and]

/-! ### Section 3: Disjoint-Wire Commutation -/

/-- Decidable check testing whether wire `q` belongs to the active support of gate `g`. -/
def gateTouches (q : Nat) : Gate → Bool
  | .x target => q == target
  | .cx c t => (q == c) || (q == t)
  | .swap a b => (q == a) || (q == b)
  | .ccx c1 c2 t => (q == c1) || (q == c2) || (q == t)
  | .cswap c a b => (q == c) || (q == a) || (q == b)

/-- Decidable check testing whether gates `g1` and `g2` act on disjoint wire supports. -/
def disjointWires (g1 g2 : Gate) : Bool :=
  match g1 with
  | .x t => !(gateTouches t g2)
  | .cx c t => !(gateTouches c g2) && !(gateTouches t g2)
  | .swap a b => !(gateTouches a g2) && !(gateTouches b g2)
  | .ccx c1 c2 t => !(gateTouches c1 g2) && !(gateTouches c2 g2) && !(gateTouches t g2)
  | .cswap c a b => !(gateTouches c g2) && !(gateTouches a g2) && !(gateTouches b g2)

/-- Constructive boolean negation helper `(!b) = true → b = false`. -/
theorem eq_false_of_not_eq_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b
  · rfl
  · contradiction

/-- Applying `g` leaves every wire outside `gateTouches _ g` invariant. -/
theorem applyGate_untouched (g : Gate) (s : State) (q : Nat)
    (hUntouched : gateTouches q g = false) :
    applyGate g s q = s q := by
  cases g with
  | x t =>
    have hNe : q ≠ t := Nat.ne_of_beq_eq_false hUntouched
    dsimp only [applyGate]
    exact ite_false_eq _ _ hNe
  | cx c t =>
    have hPair := Bool.or_eq_false_iff.mp hUntouched
    have hNeT : q ≠ t := Nat.ne_of_beq_eq_false hPair.2
    dsimp only [applyGate]
    exact ite_false_eq _ _ hNeT
  | swap a b =>
    have hPair := Bool.or_eq_false_iff.mp hUntouched
    have hNeA : q ≠ a := Nat.ne_of_beq_eq_false hPair.1
    have hNeB : q ≠ b := Nat.ne_of_beq_eq_false hPair.2
    dsimp only [applyGate, swapMap]
    rw [ite_false_eq _ _ hNeA, ite_false_eq _ _ hNeB]
  | ccx c1 c2 t =>
    have h12_t := Bool.or_eq_false_iff.mp hUntouched
    have hNeT : q ≠ t := Nat.ne_of_beq_eq_false h12_t.2
    dsimp only [applyGate]
    exact ite_false_eq _ _ hNeT
  | cswap c a b =>
    have hca_b := Bool.or_eq_false_iff.mp hUntouched
    have hca := Bool.or_eq_false_iff.mp hca_b.1
    have hNeA : q ≠ a := Nat.ne_of_beq_eq_false hca.2
    have hNeB : q ≠ b := Nat.ne_of_beq_eq_false hca_b.2
    dsimp only [applyGate]
    cases s c with
    | false => rfl
    | true =>
      dsimp only [swapMap]
      rw [ite_false_eq _ _ hNeA, ite_false_eq _ _ hNeB]

/-- Gate outputs on touched wires depend exclusively on input values on touched wires. -/
theorem applyGate_congr_on_support (g : Gate) (s1 s2 : State)
    (hAgree : ∀ w : Nat, gateTouches w g = true → s1 w = s2 w)
    (q : Nat) (hq : gateTouches q g = true) :
    applyGate g s1 q = applyGate g s2 q := by
  have hqEq : s1 q = s2 q := hAgree q hq
  cases g with
  | x t =>
    have ht : s1 t = s2 t := hAgree t (nat_beq_self t)
    dsimp only [applyGate]
    rcases Decidable.em (q = t) with hqt | hqt
    · rw [ite_true_eq _ _ hqt, ite_true_eq _ _ hqt, ht]
    · rw [ite_false_eq _ _ hqt, ite_false_eq _ _ hqt, hqEq]
  | cx c t =>
    have hc : s1 c = s2 c :=
      hAgree c (by dsimp only [gateTouches]; rw [nat_beq_self c, Bool.true_or])
    have ht : s1 t = s2 t :=
      hAgree t (by dsimp only [gateTouches]; rw [nat_beq_self t, Bool.or_true])
    dsimp only [applyGate]
    rcases Decidable.em (q = t) with hqt | hqt
    · rw [ite_true_eq _ _ hqt, ite_true_eq _ _ hqt, ht, hc]
    · rw [ite_false_eq _ _ hqt, ite_false_eq _ _ hqt, hqEq]
  | swap a b =>
    have ha : s1 a = s2 a :=
      hAgree a (by dsimp only [gateTouches]; rw [nat_beq_self a, Bool.true_or])
    have hb : s1 b = s2 b :=
      hAgree b (by dsimp only [gateTouches]; rw [nat_beq_self b, Bool.or_true])
    dsimp only [applyGate, swapMap]
    rcases Decidable.em (q = a) with hqa | hqa
    · rw [ite_true_eq _ _ hqa, ite_true_eq _ _ hqa, hb]
    · rw [ite_false_eq _ _ hqa, ite_false_eq _ _ hqa]
      rcases Decidable.em (q = b) with hqb | hqb
      · rw [ite_true_eq _ _ hqb, ite_true_eq _ _ hqb, ha]
      · rw [ite_false_eq _ _ hqb, ite_false_eq _ _ hqb, hqEq]
  | ccx c1 c2 t =>
    have hc1 : s1 c1 = s2 c1 :=
      hAgree c1 (by dsimp only [gateTouches]; rw [nat_beq_self c1, Bool.true_or, Bool.true_or])
    have hc2 : s1 c2 = s2 c2 :=
      hAgree c2 (by dsimp only [gateTouches]; rw [nat_beq_self c2, Bool.or_true, Bool.true_or])
    have ht : s1 t = s2 t :=
      hAgree t (by dsimp only [gateTouches]; rw [nat_beq_self t, Bool.or_true])
    dsimp only [applyGate]
    rcases Decidable.em (q = t) with hqt | hqt
    · rw [ite_true_eq _ _ hqt, ite_true_eq _ _ hqt, ht, hc1, hc2]
    · rw [ite_false_eq _ _ hqt, ite_false_eq _ _ hqt, hqEq]
  | cswap c a b =>
    have hc : s1 c = s2 c :=
      hAgree c (by dsimp only [gateTouches]; rw [nat_beq_self c, Bool.true_or, Bool.true_or])
    have ha : s1 a = s2 a :=
      hAgree a (by dsimp only [gateTouches]; rw [nat_beq_self a, Bool.or_true, Bool.true_or])
    have hb : s1 b = s2 b :=
      hAgree b (by dsimp only [gateTouches]; rw [nat_beq_self b, Bool.or_true])
    dsimp only [applyGate]
    rw [← hc]
    cases s1 c with
    | false => exact hqEq
    | true =>
      dsimp only [swapMap]
      rcases Decidable.em (q = a) with hqa | hqa
      · rw [ite_true_eq _ _ hqa, ite_true_eq _ _ hqa, hb]
      · rw [ite_false_eq _ _ hqa, ite_false_eq _ _ hqa]
        rcases Decidable.em (q = b) with hqb | hqb
        · rw [ite_true_eq _ _ hqb, ite_true_eq _ _ hqb, ha]
        · rw [ite_false_eq _ _ hqb, ite_false_eq _ _ hqb, hqEq]

/-- If `disjointWires g1 g2 = true`, every wire touched by `g1` is untouched by `g2`. -/
theorem disjointWires_separates {g1 g2 : Gate} (hDisj : disjointWires g1 g2 = true)
    (w : Nat) (hw : gateTouches w g1 = true) :
    gateTouches w g2 = false := by
  cases g1 with
  | x t =>
    rw [Nat.eq_of_beq_eq_true hw]
    exact eq_false_of_not_eq_true hDisj
  | cx c t =>
    have hPair := (Bool.and_eq_true _ _).mp hDisj
    rcases (Bool.or_eq_true _ _).mp hw with hwc | hwt
    · rw [Nat.eq_of_beq_eq_true hwc]; exact eq_false_of_not_eq_true hPair.1
    · rw [Nat.eq_of_beq_eq_true hwt]; exact eq_false_of_not_eq_true hPair.2
  | swap a b =>
    have hPair := (Bool.and_eq_true _ _).mp hDisj
    rcases (Bool.or_eq_true _ _).mp hw with hwa | hwb
    · rw [Nat.eq_of_beq_eq_true hwa]; exact eq_false_of_not_eq_true hPair.1
    · rw [Nat.eq_of_beq_eq_true hwb]; exact eq_false_of_not_eq_true hPair.2
  | ccx c1 c2 t =>
    have hOuter := (Bool.and_eq_true _ _).mp hDisj
    have hInner := (Bool.and_eq_true _ _).mp hOuter.1
    rcases (Bool.or_eq_true _ _).mp hw with hw12 | hwt
    · rcases (Bool.or_eq_true _ _).mp hw12 with hw1 | hw2
      · rw [Nat.eq_of_beq_eq_true hw1]; exact eq_false_of_not_eq_true hInner.1
      · rw [Nat.eq_of_beq_eq_true hw2]; exact eq_false_of_not_eq_true hInner.2
    · rw [Nat.eq_of_beq_eq_true hwt]; exact eq_false_of_not_eq_true hOuter.2
  | cswap c a b =>
    have hOuter := (Bool.and_eq_true _ _).mp hDisj
    have hInner := (Bool.and_eq_true _ _).mp hOuter.1
    rcases (Bool.or_eq_true _ _).mp hw with hwca | hwb
    · rcases (Bool.or_eq_true _ _).mp hwca with hwc | hwa
      · rw [Nat.eq_of_beq_eq_true hwc]; exact eq_false_of_not_eq_true hInner.1
      · rw [Nat.eq_of_beq_eq_true hwa]; exact eq_false_of_not_eq_true hInner.2
    · rw [Nat.eq_of_beq_eq_true hwb]; exact eq_false_of_not_eq_true hOuter.2

/-- **Disjoint-Wire Gate Commutation Theorem**:
Any two gates acting on disjoint wire sets commute (`applyGate g1 (applyGate g2 s) = applyGate g2 (applyGate g1 s)`). -/
theorem disjointWires_commute {g1 g2 : Gate} (hDisj : disjointWires g1 g2 = true) (s : State) :
    applyGate g1 (applyGate g2 s) = applyGate g2 (applyGate g1 s) := by
  have hSep12 : ∀ w : Nat, gateTouches w g1 = true → gateTouches w g2 = false :=
    disjointWires_separates hDisj
  have hSep21 : ∀ w : Nat, gateTouches w g2 = true → gateTouches w g1 = false := by
    intro w hw2
    cases h1 : gateTouches w g1 with
    | false => rfl
    | true =>
      have hFalse := hSep12 w h1
      rw [hw2] at hFalse
      contradiction
  funext q
  cases hq1 : gateTouches q g1 with
  | true =>
    have hq2 : gateTouches q g2 = false := hSep12 q hq1
    rw [applyGate_untouched g2 (applyGate g1 s) q hq2]
    apply applyGate_congr_on_support g1 (applyGate g2 s) s _ q hq1
    intro w hw1
    exact applyGate_untouched g2 s w (hSep12 w hw1)
  | false =>
    cases hq2 : gateTouches q g2 with
    | true =>
      rw [applyGate_untouched g1 (applyGate g2 s) q hq1]
      symm
      apply applyGate_congr_on_support g2 (applyGate g1 s) s _ q hq2
      intro w hw2
      exact applyGate_untouched g1 s w (hSep21 w hw2)
    | false =>
      rw [applyGate_untouched g1 (applyGate g2 s) q hq1]
      rw [applyGate_untouched g2 s q hq2]
      rw [applyGate_untouched g2 (applyGate g1 s) q hq2]
      rw [applyGate_untouched g1 s q hq1]

/-- Adjacent gates with disjoint wire supports can be swapped inside any circuit. -/
theorem evalCircuit_commute_adjacent {g1 g2 : Gate} (rest : List Gate)
    (hDisj : disjointWires g1 g2 = true) (s : State) :
    evalCircuit (g1 :: g2 :: rest) s = evalCircuit (g2 :: g1 :: rest) s := by
  simp only [evalCircuit, disjointWires_commute hDisj s]

/-! ### Section 4: 3-Qubit Decomposition & Qiskit `init_stage` Ordering Advantage (`Qiskit/qiskit#17753`) -/

/-- Boolean identity underlying the `[cx b a, ccx c a b, cx b a]` Fredkin decomposition (wire `a`). -/
theorem fredkin_wire_a_bool (sc sa sb : Bool) :
    bne (bne sa sb) (bne sb (sc && bne sa sb)) = (if sc then sb else sa) := by
  cases sc <;> cases sa <;> cases sb <;> rfl

/-- Boolean identity underlying the `[cx b a, ccx c a b, cx b a]` Fredkin decomposition (wire `b`). -/
theorem fredkin_wire_b_bool (sc sa sb : Bool) :
    bne sb (sc && bne sa sb) = (if sc then sa else sb) := by
  cases sc <;> cases sa <;> cases sb <;> rfl

/-- Exact computational-basis equivalence decomposing 3-qubit Fredkin (`cswap c a b`) into
`[cx b a, ccx c a b, cx b a]` across pairwise-distinct wires `c, a, b`. -/
theorem cswap_decompose_ccx_sound (c a b : Nat)
    (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) (s : State) :
    evalCircuit [.cx b a, .ccx c a b, .cx b a] s = applyGate (.cswap c a b) s := by
  have hba : b ≠ a := fun h => hab h.symm
  funext i
  dsimp only [evalCircuit, applyGate]
  rcases Decidable.em (i = a) with hia | hia
  · subst hia
    rw [ite_true_eq _ _ rfl, ite_false_eq _ _ hab, ite_true_eq _ _ rfl,
      ite_true_eq _ _ rfl, ite_false_eq _ _ hba, ite_false_eq _ _ hca]
    cases s c with
    | false =>
      exact fredkin_wire_a_bool false (s i) (s b)
    | true =>
      change bne (bne (s i) (s b)) (bne (s b) (true && bne (s i) (s b))) = swapMap i b s i
      dsimp only [swapMap]
      rw [ite_true_eq _ _ rfl]
      exact fredkin_wire_a_bool true (s i) (s b)
  · rw [ite_false_eq _ _ hia]
    rcases Decidable.em (i = b) with hib | hib
    · subst hib
      rw [ite_true_eq _ _ rfl, ite_false_eq _ _ hba, ite_false_eq _ _ hca, ite_true_eq _ _ rfl]
      cases s c with
      | false =>
        exact fredkin_wire_b_bool false (s a) (s i)
      | true =>
        change bne (s i) (true && bne (s a) (s i)) = swapMap a i s i
        dsimp only [swapMap]
        rw [ite_false_eq _ _ hia, ite_true_eq _ _ rfl]
        exact fredkin_wire_b_bool true (s a) (s i)
    · rw [ite_false_eq _ _ hib, ite_false_eq _ _ hia]
      cases s c with
      | false => rfl
      | true =>
        change s i = swapMap a b s i
        dsimp only [swapMap]
        rw [ite_false_eq _ _ hia, ite_false_eq _ _ hib]

/-- Target 1- and 2-qubit Clifford+T basis operations produced by 3-qubit basis unrolling. -/
inductive BasisOp where
  | x (q : Nat)
  | h (q : Nat)
  | t (q : Nat)
  | tdg (q : Nat)
  | cx (c target : Nat)
  | swap (a b : Nat)
  deriving DecidableEq, Repr

/-- Decidable check identifying adjacent inverse pairs in the 1q/2q Clifford+T basis. -/
def isBasisInversePair : BasisOp → BasisOp → Bool
  | .x q1, .x q2 => q1 == q2
  | .h q1, .h q2 => q1 == q2
  | .t q1, .tdg q2 => q1 == q2
  | .tdg q1, .t q2 => q1 == q2
  | .cx c1 t1, .cx c2 t2 => (c1 == c2) && (t1 == t2)
  | .swap a1 b1, .swap a2 b2 => ((a1 == a2) && (b1 == b2)) || ((a1 == b2) && (b1 == a2))
  | _, _ => false

/-- Stack push step for post-unroll 1q/2q basis inverse cancellation. -/
def pushBasisCancel (op : BasisOp) : List BasisOp → List BasisOp
  | [] => [op]
  | top :: rest =>
    match isBasisInversePair op top with
    | true => rest
    | false => op :: top :: rest

/-- Single-pass stack-based inverse cancellation over unrolled 1q/2q basis circuits. -/
def cancelBasisInverses (ops : List BasisOp) : List BasisOp :=
  ops.foldr pushBasisCancel []

/-- Standard 15-gate 1q/2q Clifford+T decomposition of a 3-qubit Toffoli (`ccx c1 c2 target`). -/
def unrollCcx (c1 c2 target : Nat) : List BasisOp :=
  [ .h target
  , .cx c2 target
  , .tdg target
  , .cx c1 target
  , .t target
  , .cx c2 target
  , .tdg target
  , .cx c1 target
  , .t c2
  , .t target
  , .h target
  , .cx c1 c2
  , .t c1
  , .tdg c2
  , .cx c1 c2
  ]

/-- Unrolls any 3-qubit gate (`ccx`, `cswap`) into 1q/2q Clifford+T basis operations. -/
def unrollGate3q : Gate → List BasisOp
  | .x q => [.x q]
  | .cx c target => [.cx c target]
  | .swap a b => [.swap a b]
  | .ccx c1 c2 target => unrollCcx c1 c2 target
  | .cswap c a b => [.cx b a] ++ unrollCcx c a b ++ [.cx b a]

/-- Full `unroll_3q` pass mapping a `List Gate` into `List BasisOp`. -/
def unroll3q (circ : List Gate) : List BasisOp :=
  circ.foldr (fun g acc => unrollGate3q g ++ acc) []

/-- Concrete stage-ordering theorem for `[ccx 0 1 2, ccx 0 1 2]` (`Qiskit/qiskit#17753`):
cancelling self-inverse 3-qubit gates BEFORE `unroll3q` yields `0` basis gates, whereas unrolling
first and then running `cancelBasisInverses` leaves all `30` non-adjacent Clifford+T sub-gates. -/
theorem stage_order_ccx_pair_012 :
    (unroll3q (cancelAdjacentInverses [.ccx 0 1 2, .ccx 0 1 2])).length = 0 ∧
    (cancelBasisInverses (unroll3q [.ccx 0 1 2, .ccx 0 1 2])).length = 30 :=
  ⟨rfl, rfl⟩

/-- Concrete stage-ordering theorem for `[cswap 0 1 2, cswap 0 1 2]`:
cancelling before `unroll3q` yields `0` gates, whereas unrolling first cancels only the two inner
boundary `cx 2 1` gates and leaves `32` residual basis gates. -/
theorem stage_order_cswap_pair_012 :
    (unroll3q (cancelAdjacentInverses [.cswap 0 1 2, .cswap 0 1 2])).length = 0 ∧
    (cancelBasisInverses (unroll3q [.cswap 0 1 2, .cswap 0 1 2])).length = 32 :=
  ⟨rfl, rfl⟩

/-- Parametric stage-ordering advantage theorem for arbitrary distinct wires `c1, c2, t`:
cancelling `[ccx c1 c2 t, ccx c1 c2 t]` prior to `unroll3q` always produces `0` gates, whereas
unrolling prior to `cancelBasisInverses` always leaves `30` uncancelled basis gates. -/
theorem stage_order_ccx_general (c1 c2 t : Nat)
    (h1t : c1 ≠ t) (h2t : c2 ≠ t) (h12 : c1 ≠ c2) :
    (unroll3q (cancelAdjacentInverses [.ccx c1 c2 t, .ccx c1 c2 t])).length = 0 ∧
    (cancelBasisInverses (unroll3q [.ccx c1 c2 t, .ccx c1 c2 t])).length = 30 := by
  have hwf : WellFormedGate (.ccx c1 c2 t) := by
    dsimp only [WellFormedGate, wellFormedGate]
    rw [nat_bne_true_of_ne h1t, nat_bne_true_of_ne h2t]
    rfl
  have hc12 : (c1 == c2) = false := nat_beq_false_of_ne h12
  constructor
  · rw [cancelAdjacentInverses_pair_eq_nil (.ccx c1 c2 t) hwf]
    rfl
  · dsimp [unroll3q, unrollGate3q, unrollCcx, cancelBasisInverses,
      pushBasisCancel, isBasisInversePair]
    rw [hc12]
    dsimp
    rw [hc12]
    rfl

end CircuitVerify
