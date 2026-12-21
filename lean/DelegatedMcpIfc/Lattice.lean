-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

/-!
# Confidentiality Lattice, Capability Algebra, and Finite Session Map

Constructive definitions and algebraic laws for:
- `Label`: 4-point confidentiality lattice (`public < internal < confidential < secret`)
- `CapSet`: unbounded bitmask capability set with decidable subset and intersection
- `SessionMap`: association list with unconditional `find_upsert` lookup equations
-/

namespace DelegatedMcpIfc

/-- Four-point confidentiality lattice ordered `public < internal < confidential < secret`. -/
inductive Label where
  | «public»
  | internal
  | confidential
  | secret
  deriving DecidableEq, Repr, Inhabited

namespace Label

/-- Numeric rank embedding into `0..3`. -/
def rank : Label → Nat
  | .«public» => 0
  | .internal => 1
  | .confidential => 2
  | .secret => 3

/-- Bottom confidentiality label (`public`). -/
def bot : Label := .«public»

/-- Top confidentiality label (`secret`). -/
def top : Label := .secret

/-- Propositional lattice ordering `a <= b`. -/
def le (a b : Label) : Prop := a.rank ≤ b.rank

/-- Strict lattice ordering `a < b`. -/
def lt (a b : Label) : Prop := a.rank < b.rank

instance : LE Label := ⟨Label.le⟩
instance : LT Label := ⟨Label.lt⟩

instance instDecidableLE (a b : Label) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.rank ≤ b.rank))

instance instDecidableLT (a b : Label) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.rank < b.rank))

/-- Executable Boolean lattice check `a <= b`. -/
def ble (a b : Label) : Bool := decide (a ≤ b)

/-- Least upper bound (join) of two confidentiality labels. -/
def join (a b : Label) : Label :=
  if a ≤ b then b else a

/-- Greatest lower bound (meet) of two confidentiality labels. -/
def meet (a b : Label) : Label :=
  if a ≤ b then a else b

theorem rank_injective {a b : Label} (h : a.rank = b.rank) : a = b := by
  cases a <;> cases b <;> simp [rank] at h <;> rfl

theorem le_refl (a : Label) : a ≤ a :=
  Nat.le_refl a.rank

theorem le_trans {a b c : Label} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c :=
  Nat.le_trans hab hbc

theorem le_antisymm {a b : Label} (hab : a ≤ b) (hba : b ≤ a) : a = b :=
  rank_injective (Nat.le_antisymm hab hba)

theorem le_total (a b : Label) : a ≤ b ∨ b ≤ a :=
  Nat.le_total a.rank b.rank

theorem ble_eq_true_iff (a b : Label) : a.ble b = true ↔ a ≤ b := by
  simp [ble]

theorem bot_le (a : Label) : Label.bot ≤ a := by
  cases a <;> decide

theorem le_top (a : Label) : a ≤ Label.top := by
  cases a <;> decide

theorem le_join_left (a b : Label) : a ≤ a.join b := by
  cases a <;> cases b <;> decide

theorem le_join_right (a b : Label) : b ≤ a.join b := by
  cases a <;> cases b <;> decide

theorem join_le {a b c : Label} (hac : a ≤ c) (hbc : b ≤ c) : a.join b ≤ c := by
  cases a <;> cases b <;> cases c <;> revert hac hbc <;> decide

theorem join_idem (a : Label) : a.join a = a := by
  cases a <;> rfl

theorem join_comm (a b : Label) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl

theorem join_assoc (a b c : Label) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem meet_le_left (a b : Label) : a.meet b ≤ a := by
  cases a <;> cases b <;> decide

theorem meet_le_right (a b : Label) : a.meet b ≤ b := by
  cases a <;> cases b <;> decide

theorem le_meet {a b c : Label} (hca : c ≤ a) (hcb : c ≤ b) : c ≤ a.meet b := by
  cases a <;> cases b <;> cases c <;> revert hca hcb <;> decide

end Label

/-- Named standard MCP capabilities mapped to bit positions. -/
inductive Cap where
  | readRepo
  | writeRepo
  | openIssue
  | createPr
  | mergePr
  | manageWorkflow
  | networkExec
  | delegateSpawn
  deriving DecidableEq, Repr, Inhabited

namespace Cap

/-- Distinct bit index of each named capability. -/
def bitIndex : Cap → Nat
  | .readRepo => 0
  | .writeRepo => 1
  | .openIssue => 2
  | .createPr => 3
  | .mergePr => 4
  | .manageWorkflow => 5
  | .networkExec => 6
  | .delegateSpawn => 7

end Cap

/-- Finite capability set represented as a natural-number bitmask. -/
structure CapSet where
  mask : Nat
  deriving DecidableEq, Repr, Inhabited

namespace CapSet

/-- Empty capability set (`mask = 0`). -/
def empty : CapSet := ⟨0⟩

/-- Singleton capability set for bit index `i`. -/
def singletonBit (i : Nat) : CapSet := ⟨1 <<< i⟩

/-- Singleton capability set for a named `Cap`. -/
def ofCap (c : Cap) : CapSet := singletonBit c.bitIndex

/-- Capability intersection (`a ∩ b`). -/
def inter (a b : CapSet) : CapSet := ⟨a.mask &&& b.mask⟩

/-- Capability union (`a ∪ b`). -/
def union (a b : CapSet) : CapSet := ⟨a.mask ||| b.mask⟩

/-- Build a capability set from a list of named capabilities. -/
def ofList (cs : List Cap) : CapSet :=
  cs.foldl (fun acc c => acc.union (ofCap c)) empty

/-- Test whether capability bit `i` is present. -/
def hasBit (a : CapSet) (i : Nat) : Bool :=
  a.mask.testBit i

/-- Propositional capability inclusion `a ⊆ b`, defined via bitmask intersection. -/
def subset (a b : CapSet) : Prop :=
  (a.mask &&& b.mask) = a.mask

instance instDecidableSubset (a b : CapSet) : Decidable (subset a b) :=
  inferInstanceAs (Decidable ((a.mask &&& b.mask) = a.mask))

/-- Executable Boolean capability inclusion check `a ⊆ b`. -/
def subsetB (a b : CapSet) : Bool :=
  decide (subset a b)

theorem subset_iff_hasBit (a b : CapSet) :
    subset a b ↔ ∀ i : Nat, a.hasBit i = true → b.hasBit i = true := by
  unfold subset hasBit
  constructor
  · intro h i ha
    have hbit : (a.mask &&& b.mask).testBit i = a.mask.testBit i := by
      rw [h]
    rw [Nat.testBit_and] at hbit
    rw [ha] at hbit
    simpa using hbit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases ha : a.mask.testBit i with
    | false => simp
    | true =>
      have hb : b.mask.testBit i = true := h i ha
      simp [hb]

theorem subset_refl (a : CapSet) : subset a a := by
  rw [subset_iff_hasBit]
  intro _ h
  exact h

theorem subset_trans {a b c : CapSet} (hab : subset a b) (hbc : subset b c) :
    subset a c := by
  rw [subset_iff_hasBit] at hab hbc ⊢
  intro i ha
  exact hbc i (hab i ha)

theorem subset_antisymm {a b : CapSet} (hab : subset a b) (hba : subset b a) :
    a = b := by
  cases a with
  | mk ma =>
    cases b with
    | mk mb =>
      unfold subset at hab hba
      simp only [] at hab hba
      congr 1
      rw [← hab, Nat.and_comm, hba]

theorem subsetB_eq_true_iff (a b : CapSet) : a.subsetB b = true ↔ subset a b := by
  simp [subsetB]

theorem inter_subset_left (a b : CapSet) : subset (a.inter b) a := by
  rw [subset_iff_hasBit]
  intro i h
  unfold inter hasBit at h
  rw [Nat.testBit_and, Bool.and_eq_true] at h
  exact h.1

theorem inter_subset_right (a b : CapSet) : subset (a.inter b) b := by
  rw [subset_iff_hasBit]
  intro i h
  unfold inter hasBit at h
  rw [Nat.testBit_and, Bool.and_eq_true] at h
  exact h.2

theorem subset_inter {a b c : CapSet} (hab : subset a b) (hac : subset a c) :
    subset a (b.inter c) := by
  rw [subset_iff_hasBit] at hab hac ⊢
  intro i ha
  unfold inter hasBit
  rw [Nat.testBit_and, Bool.and_eq_true]
  exact ⟨hab i ha, hac i ha⟩

end CapSet

/-! Deterministic association-list map indexed by `Nat` session identifiers. -/
namespace SessionMap

/-- Look up the first entry matching key `k`. -/
def find {α : Type} : List (Nat × α) → Nat → Option α
  | [], _ => none
  | (k', v') :: rest, k =>
    if decide (k = k') then some v' else find rest k

/-- Update the first entry matching `k` in place, or append `(k, v)` if absent. -/
def upsert {α : Type} : List (Nat × α) → Nat → α → List (Nat × α)
  | [], k, v => [(k, v)]
  | (k', v') :: rest, k, v =>
    if decide (k = k') then (k, v) :: rest
    else (k', v') :: upsert rest k v

theorem find_upsert {α : Type} (xs : List (Nat × α)) (k : Nat) (v : α) (q : Nat) :
    find (upsert xs k v) q = if decide (q = k) then some v else find xs q := by
  induction xs with
  | nil =>
    unfold upsert find
    rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    unfold upsert
    cases hkk : decide (k = k') with
    | true =>
      have hkeq : k = k' := of_decide_eq_true hkk
      subst hkeq
      simp only [↓reduceIte, find]
      cases hqk : decide (q = k) <;> rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, find]
      cases hqk' : decide (q = k') with
      | true =>
        have hqeq : q = k' := of_decide_eq_true hqk'
        subst hqeq
        have hqk : decide (q = k) = false :=
          decide_eq_false (fun h => by subst h; rw [decide_eq_true rfl] at hkk; cases hkk)
        rw [hqk]
        rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih

end SessionMap

end DelegatedMcpIfc
