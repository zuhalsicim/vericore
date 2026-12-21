-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

/-!
# Microscopic Reversibility and Exact Discrete Conservation Laws

## Physical Meaning
Fundamental physical laws (unitary quantum evolution, Hamiltonian mechanics, CPT-symmetric
field dynamics) are microscopically bijective: distinct past states never merge into the same
future state, so phase-space volume (information) is strictly conserved. On a discrete boolean
lattice, Fredkin-Toffoli-Margolus second-order reversible cellular automata lift *any* arbitrary
spatial interaction `f : BitVec n → BitVec n` into an exact symplectic bijection
`(q_curr, q_prev) ↦ (f(q_curr) ⊕ q_prev, q_curr)`, while Toffoli-Margolus HPP 2×2 block rules
conserve exact integer particle count and discrete momentum without rounding drift.

## Why Synthetic Continuum Math Fails
Discretizing continuum ODEs/PDEs (`∂_{tt} q = F(q)` or Navier-Stokes) with standard non-symplectic
time integrators and IEEE-754 floating-point arithmetic destroys Liouville's theorem at every
tick: roundoff maps multiple microstates onto one float, leaking phase-space volume, creating
artificial numerical viscosity or secular energy drift, and violating mass/momentum conservation
at machine epsilon.

## Constructive Proof Strategy
Using `BitVec n` XOR cancellation (`a ^^^ (a ^^^ b) = b`), we prove exact two-sided invertibility
and time-reversal symmetry of second-order reversible automata for all `n : Nat` and arbitrary
transition functions `f`. For the 16-state 2×2 Margolus HPP collision-streaming operator
`hppBlock`, finite boolean case exhaustion (`cases nw <;> cases ne <;> cases sw <;> cases se <;> rfl`)
proves involutive invertibility, exact particle conservation (`popcount`), and 2D lattice momentum
conservation with zero axioms beyond Lean's constructive kernel.
-/

namespace Finitum.Conservation

/-- Bitwise XOR on finite `n`-site boolean lattices (`BitVec n`). -/
def xorVec {n : Nat} (a b : BitVec n) : BitVec n :=
  a ^^^ b

/-- Constructive XOR left-cancellation: `a ⊕ (a ⊕ b) = b`. -/
theorem xorVec_cancel_left {n : Nat} (a b : BitVec n) :
    xorVec a (xorVec a b) = b := by
  unfold xorVec
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- Constructive XOR right-cancellation: `(a ⊕ b) ⊕ b = a`. -/
theorem xorVec_cancel_right {n : Nat} (a b : BitVec n) :
    xorVec (xorVec a b) b = a := by
  unfold xorVec
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Discrete phase-space state `(q_curr, q_prev)` of a second-order lattice system. -/
abbrev PhaseState (n : Nat) := BitVec n × BitVec n

/-- Forward symplectic step `(q_curr, q_prev) ↦ (f(q_curr) ⊕ q_prev, q_curr)`. -/
def step {n : Nat} (f : BitVec n → BitVec n) (state : PhaseState n) : PhaseState n :=
  (xorVec (f state.1) state.2, state.1)

/-- Time-reversal operator swapping present and past slices `(q_curr, q_prev) ↦ (q_prev, q_curr)`. -/
def timeReverse {n : Nat} (state : PhaseState n) : PhaseState n :=
  (state.2, state.1)

/-- Explicit inverse step `(q_next, q_curr) ↦ (q_curr, f(q_curr) ⊕ q_next)`. -/
def stepInverse {n : Nat} (f : BitVec n → BitVec n) (state : PhaseState n) : PhaseState n :=
  (state.2, xorVec (f state.2) state.1)

/-- `timeReverse` is an exact involution. -/
theorem timeReverse_involutive {n : Nat} (state : PhaseState n) :
    timeReverse (timeReverse state) = state := by
  cases state
  rfl

/-- **Exact Time-Reversal Bijectivity Theorem**:
Stepping forward once, swapping present/past, stepping forward again with the *same* law `f`,
and swapping present/past recovers the exact initial microstate with zero bits lost. -/
theorem rca_time_reversal_bijective
    {n : Nat} (f : BitVec n → BitVec n) (state : PhaseState n) :
    timeReverse (step f (timeReverse (step f state))) = state := by
  rcases state with ⟨qCurr, qPrev⟩
  simp [step, timeReverse, xorVec_cancel_left]

/-- **Exact Left-Inverse Theorem**: `stepInverse f` undoes `step f` bit-for-bit. -/
theorem stepInverse_step
    {n : Nat} (f : BitVec n → BitVec n) (state : PhaseState n) :
    stepInverse f (step f state) = state := by
  rcases state with ⟨qCurr, qPrev⟩
  simp [step, stepInverse, xorVec_cancel_left]

/-- **Exact Right-Inverse Theorem**: `step f` undoes `stepInverse f` bit-for-bit. -/
theorem step_stepInverse
    {n : Nat} (f : BitVec n → BitVec n) (state : PhaseState n) :
    step f (stepInverse f state) = state := by
  rcases state with ⟨qNext, qCurr⟩
  simp [step, stepInverse, xorVec_cancel_left]

/-- **Discrete Liouville Injectivity Theorem**:
Distinct microstates never collide under `step f` (`step f s1 = step f s2 → s1 = s2`). -/
theorem step_injective
    {n : Nat} (f : BitVec n → BitVec n) {s1 s2 : PhaseState n}
    (hEq : step f s1 = step f s2) : s1 = s2 := by
  have hInv : stepInverse f (step f s1) = stepInverse f (step f s2) := congrArg (stepInverse f) hEq
  rw [stepInverse_step, stepInverse_step] at hInv
  exact hInv

/-- Discrete `t`-step evolution of a reversible phase state. -/
def iteratePhase {n : Nat} (op : PhaseState n → PhaseState n) : Nat → PhaseState n → PhaseState n
  | 0, s => s
  | t + 1, s => iteratePhase op t (op s)

/-- Lemma: inverting one step at the head of an iterated inverse trajectory cancels cleanly. -/
theorem iteratePhase_inverse_cancel
    {n : Nat} (f : BitVec n → BitVec n) (t : Nat) (state : PhaseState n) :
    iteratePhase (stepInverse f) t (iteratePhase (step f) t state) = state := by
  induction t generalizing state with
  | zero => rfl
  | succ t ih =>
    simp only [iteratePhase]
    have hInner :
        ∀ (k : Nat) (x : PhaseState n),
          stepInverse f (iteratePhase (stepInverse f) k x) =
            iteratePhase (stepInverse f) k (stepInverse f x) := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ihk =>
        intro x
        simp only [iteratePhase]
        exact ihk (stepInverse f x)
    rw [← hInner t (iteratePhase (step f) t (step f state))]
    rw [ih (step f state)]
    exact stepInverse_step f state

/-- A 2×2 Margolus lattice-gas block storing boolean particle occupancies at the four corners. -/
structure Block2x2 where
  nw : Bool
  ne : Bool
  sw : Bool
  se : Bool
  deriving DecidableEq, Repr

/-- Exact integer particle count (`0..4`) inside a 2×2 Margolus block. -/
def popcount (b : Block2x2) : Nat :=
  b.nw.toNat + b.ne.toNat + b.sw.toNat + b.se.toNat

/-- **Toffoli-Margolus HPP Reversible Collision-Streaming Rule**:
Isolated head-on diagonal pairs `(1,0,0,1)` and `(0,1,1,0)` scatter by `90°` into the
orthogonal diagonal; all other 14 configurations stream ballistically across the block center
`(nw ↔ se, ne ↔ sw)`. -/
def hppBlock (b : Block2x2) : Block2x2 :=
  match b with
  | ⟨true, false, false, true⟩ => ⟨false, true, true, false⟩
  | ⟨false, true, true, false⟩ => ⟨true, false, false, true⟩
  | ⟨nw, ne, sw, se⟩ => ⟨se, sw, ne, nw⟩

/-- **HPP Exact Involutive Invertibility**:
Applying `hppBlock` twice returns every 2×2 configuration to itself (`hppBlock ∘ hppBlock = id`). -/
theorem hppBlock_involutive (b : Block2x2) :
    hppBlock (hppBlock b) = b := by
  rcases b with ⟨nw, ne, sw, se⟩
  cases nw <;> cases ne <;> cases sw <;> cases se <;> rfl

/-- **HPP Exact Particle-Number Conservation**:
Every 2×2 collision or streaming event strictly conserves integer particle count. -/
theorem hppBlock_conserves_popcount (b : Block2x2) :
    popcount (hppBlock b) = popcount b := by
  rcases b with ⟨nw, ne, sw, se⟩
  cases nw <;> cases ne <;> cases sw <;> cases se <;> rfl

/-- Net incoming 2D integer momentum `(px, py)` of a Margolus block where corners carry
inward diagonal velocities `nw:(+1,-1)`, `ne:(-1,-1)`, `sw:(+1,+1)`, `se:(-1,+1)`. -/
def incomingMomentum (b : Block2x2) : Int × Int :=
  let nw := if b.nw then (1 : Int) else 0
  let ne := if b.ne then (1 : Int) else 0
  let sw := if b.sw then (1 : Int) else 0
  let se := if b.se then (1 : Int) else 0
  ((nw + sw) - (ne + se), (sw + se) - (nw + ne))

/-- Net outgoing 2D integer momentum `(px, py)` of a Margolus block where corners carry
outward diagonal velocities `nw:(-1,+1)`, `ne:(+1,+1)`, `sw:(-1,-1)`, `se:(+1,-1)`. -/
def outgoingMomentum (b : Block2x2) : Int × Int :=
  let nw := if b.nw then (1 : Int) else 0
  let ne := if b.ne then (1 : Int) else 0
  let sw := if b.sw then (1 : Int) else 0
  let se := if b.se then (1 : Int) else 0
  ((ne + se) - (nw + sw), (nw + ne) - (sw + se))

/-- **HPP Exact 2D Momentum Conservation**:
Outgoing vector momentum after `hppBlock` equals incoming vector momentum across all 16 states. -/
theorem hppBlock_conserves_momentum (b : Block2x2) :
    outgoingMomentum (hppBlock b) = incomingMomentum b := by
  rcases b with ⟨nw, ne, sw, se⟩
  cases nw <;> cases ne <;> cases sw <;> cases se <;> rfl

/-- Total particle count across an arbitrary finite partition of 2×2 Margolus blocks. -/
def gridPopcount : List Block2x2 → Nat
  | [] => 0
  | b :: rest => popcount b + gridPopcount rest

/-- **Global Lattice Mass Conservation**:
Mapping `hppBlock` across any finite 2D Margolus partition conserves total particle count. -/
theorem hppGrid_conserves_popcount (blocks : List Block2x2) :
    gridPopcount (blocks.map hppBlock) = gridPopcount blocks := by
  induction blocks with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.map, gridPopcount, hppBlock_conserves_popcount, ih]

/-- Exhaustive enumeration of all `2^4 = 16` microstates of `Block2x2`. -/
def allBlocks16 : List Block2x2 :=
  let bools := [false, true]
  bools.flatMap fun nw =>
    bools.flatMap fun ne =>
      bools.flatMap fun sw =>
        bools.map fun se => ⟨nw, ne, sw, se⟩

/-- Decidable check that a list has no duplicate elements. -/
def isDuplicateFree {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && isDuplicateFree xs

/-- Concrete verification witness: `hppBlock` permutes all 16 distinct 2×2 states onto 16
distinct image states while preserving total particle sum `32`. -/
theorem hpp_all16_bijection_witness :
    allBlocks16.length = 16 ∧
    isDuplicateFree (allBlocks16.map hppBlock) = true ∧
    gridPopcount (allBlocks16.map hppBlock) = 32 := by
  decide

end Finitum.Conservation
