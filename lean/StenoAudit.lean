-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

/-
  Formal State-Machine Audit of `oxidecomputer/steno`
  (SagaLog replay, unwinding monotonicity, and DAG recovery parent validation)

  Zero external dependencies, zero `sorry`, zero `Classical.choice`.
  Mirrors `oxidecomputer/steno` (`src/saga_log.rs` and `src/saga_exec.rs`)
  at commit `a05094a`.
-/

namespace StenoAudit

/-- Mirrors `SagaNodeEventKind` in `src/saga_log.rs:127-134`. -/
inductive EventKind where
  | started
  | succeeded
  | failed
  | undoStarted
  | undoFinished
  | undoFailed
  deriving DecidableEq, Repr

/-- Mirrors `#[derive(Ord)]` declaration order on `SagaNodeEventKind`. -/
def EventKind.rank : EventKind -> Nat
  | .started      => 0
  | .succeeded    => 1
  | .failed       => 2
  | .undoStarted  => 3
  | .undoFinished => 4
  | .undoFailed   => 5

/-- Mirrors `SagaNodeLoadStatus` in `src/saga_log.rs:147-162`. -/
inductive LoadStatus where
  | neverStarted
  | started
  | succeeded
  | failed
  | undoStarted
  | undoFinished
  | undoFailed
  deriving DecidableEq, Repr

/-- Mirrors `SagaNodeLoadStatus::next_status` in `src/saga_log.rs:166-198`. -/
def nextStatus : LoadStatus -> EventKind -> Option LoadStatus
  | .neverStarted, .started      => some .started
  | .started,      .succeeded    => some .succeeded
  | .started,      .failed       => some .failed
  | .succeeded,    .undoStarted  => some .undoStarted
  | .undoStarted,  .undoFinished => some .undoFinished
  | .undoStarted,  .undoFailed   => some .undoFailed
  | _,             _             => none

/-- Mirrors the `self.unwinding = true` match arm in `SagaLog::record` (`src/saga_log.rs:263-270`).
    Note that `undoFailed` is intentionally NOT listed in that arm in Rust; Theorem 5 below
    proves this omission is unreachable-safe because `undoFailed` is only reachable via `undoStarted`. -/
def setsUnwinding : LoadStatus -> Bool
  | .failed       => true
  | .undoStarted  => true
  | .undoFinished => true
  | _             => false

/-- Single-node log replay returning `(finalStatus, unwindingFlag)`. -/
def replayFrom : LoadStatus -> Bool -> List EventKind -> Option (LoadStatus × Bool)
  | s, u, [] => some (s, u)
  | s, u, e :: es =>
      match nextStatus s e with
      | none => none
      | some s' => replayFrom s' (u || setsUnwinding s') es

def replay (es : List EventKind) : Option (LoadStatus × Bool) :=
  replayFrom .neverStarted false es

/-- Mirrors `recovery_validate_parent` in `src/saga_exec.rs:2194-2262`. -/
def recoveryValidateParent (parentStatus childStatus : LoadStatus) : Bool :=
  match childStatus with
  | .started | .succeeded | .undoStarted =>
      match parentStatus with
      | .succeeded => true
      | _ => false
  | .failed =>
      match parentStatus with
      | .succeeded | .undoStarted | .undoFinished | .undoFailed => true
      | _ => false
  | .undoFinished =>
      match parentStatus with
      | .succeeded | .undoStarted | .undoFinished | .undoFailed => true
      | _ => false
  | .undoFailed =>
      match parentStatus with
      | .succeeded => true
      | _ => false
  | .neverStarted => true

/-- Insertion sort by `EventKind.rank` (models `events.sort_by_key(|f| f.event_type.kind())`). -/
def insertByRank (x : EventKind) : List EventKind -> List EventKind
  | [] => [x]
  | y :: ys =>
      if x.rank <= y.rank then x :: y :: ys
      else y :: insertByRank x ys

def sortByRank : List EventKind -> List EventKind
  | [] => []
  | x :: xs => insertByRank x (sortByRank xs)

/-- Strictly increasing by `EventKind.rank`. -/
def StrictlySortedByRank : List EventKind -> Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x.rank < y.rank ∧ StrictlySortedByRank (y :: rest)

/-- Helper: inserting a smaller element at the head of a sorted list is a no-op. -/
theorem insertByRank_head_lt {x y : EventKind} {ys : List EventKind}
    (h : x.rank < y.rank) :
    insertByRank x (y :: ys) = x :: y :: ys := by
  unfold insertByRank
  have hle : x.rank <= y.rank := Nat.le_of_lt h
  simp [hle]

/-- Any list strictly sorted by rank is fixed by `sortByRank`. -/
theorem sortByRank_of_strictlySorted :
    ∀ {xs : List EventKind}, StrictlySortedByRank xs -> sortByRank xs = xs
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: rest, ⟨hxy, htail⟩ => by
      change insertByRank x (sortByRank (y :: rest)) = x :: y :: rest
      rw [sortByRank_of_strictlySorted htail]
      exact insertByRank_head_lt hxy

/-! ### Theorem Group 1: Terminal States -/

theorem terminal_failed (e : EventKind) :
    nextStatus .failed e = none := by
  cases e <;> rfl

theorem terminal_undoFinished (e : EventKind) :
    nextStatus .undoFinished e = none := by
  cases e <;> rfl

theorem terminal_undoFailed (e : EventKind) :
    nextStatus .undoFailed e = none := by
  cases e <;> rfl

/-! ### Theorem Group 2: Exhaustive Classification & Completeness of `sort_by_key(kind)` -/

/-- The minimum rank of any event valid from a given `LoadStatus`. -/
def minValidEventRank : LoadStatus -> Nat
  | .neverStarted => 0
  | .started      => 1
  | .succeeded    => 3
  | .undoStarted  => 4
  | .failed       => 6
  | .undoFinished => 6
  | .undoFailed   => 6

/-- Every valid single transition strictly advances the minimum valid event rank. -/
theorem transition_advances_rank {s s' : LoadStatus} {e : EventKind}
    (h : nextStatus s e = some s') :
    e.rank < minValidEventRank s' := by
  cases s <;> cases e <;> simp [nextStatus] at h <;> subst h <;> decide

/-- Every event valid from `s` has rank >= `minValidEventRank s`. -/
theorem valid_event_ge_min {s s' : LoadStatus} {e : EventKind}
    (h : nextStatus s e = some s') :
    minValidEventRank s <= e.rank := by
  cases s <;> cases e <;> simp [nextStatus] at h <;> subst h <;> decide

/-- Theorem 4: Every valid single-node event trace is strictly sorted by `EventKind.rank`. -/
theorem replayFrom_strictlySorted :
    ∀ {s : LoadStatus} {u : Bool} {es : List EventKind} {res : LoadStatus × Bool},
      replayFrom s u es = some res -> StrictlySortedByRank es
  | _, _, [], _, _ => trivial
  | _, _, [_], _, _ => trivial
  | s, u, e1 :: e2 :: rest, res, h => by
      simp only [replayFrom] at h
      cases h1 : nextStatus s e1 with
      | none => simp [h1] at h
      | some s1 =>
          simp only [h1] at h
          cases h2 : nextStatus s1 e2 with
          | none => simp [h2] at h
          | some s2 =>
              simp only [h2] at h
              have hlt1 : e1.rank < minValidEventRank s1 := transition_advances_rank h1
              have hge2 : minValidEventRank s1 <= e2.rank := valid_event_ge_min h2
              have h12 : e1.rank < e2.rank := Nat.lt_of_lt_of_le hlt1 hge2
              have htail : StrictlySortedByRank (e2 :: rest) :=
                replayFrom_strictlySorted (s := s1) (u := u || setsUnwinding s1)
                  (es := e2 :: rest) (res := res) (by simp [replayFrom, h2, h])
              exact ⟨h12, htail⟩

/-- Theorem 5 (Dave Pacheco's `SagaLog::new_recover` claim):
    For any valid single-node trace `es`, sorting `es` by `EventKind.rank`
    yields the exact same trace and exact same replay result. -/
theorem sortByRank_preserves_valid_replay {es : List EventKind} {res : LoadStatus × Bool}
    (h : replay es = some res) :
    replay (sortByRank es) = some res := by
  have hsorted : StrictlySortedByRank es := replayFrom_strictlySorted h
  rw [sortByRank_of_strictlySorted hsorted]
  exact h

/-- Theorem 6: Maximum length of any valid single-node trace is 4 events
    (`started -> succeeded -> undoStarted -> undoFinished|undoFailed`). -/
theorem replay_length_le_four {es : List EventKind} {res : LoadStatus × Bool}
    (h : replay es = some res) :
    es.length <= 4 := by
  cases es with
  | nil => simp
  | cons e1 es1 =>
      simp only [replay, replayFrom] at h
      cases e1 <;> simp [nextStatus] at h
      cases es1 with
      | nil => simp
      | cons e2 es2 =>
          simp only [replayFrom] at h
          cases e2 <;> simp [nextStatus] at h
          · -- succeeded
            cases es2 with
            | nil => simp
            | cons e3 es3 =>
                simp only [replayFrom] at h
                cases e3 <;> simp [nextStatus] at h
                cases es3 with
                | nil => simp
                | cons e4 es4 =>
                    simp only [replayFrom] at h
                    cases e4 <;> simp [nextStatus] at h
                    · cases es4 with
                      | nil => simp
                      | cons e5 _ => simp [replayFrom, nextStatus] at h
                    · cases es4 with
                      | nil => simp
                      | cons e5 _ => simp [replayFrom, nextStatus] at h
          · -- failed
            cases es2 with
            | nil => simp
            | cons e3 _ => simp [replayFrom, nextStatus] at h

/-! ### Theorem Group 3: Unwinding Monotonicity & `UndoFailed` Safety -/

/-- Theorem 7: `unwinding` is strictly monotone once set to `true`. -/
theorem unwinding_monotone :
    ∀ {s : LoadStatus} {es : List EventKind} {s' : LoadStatus} {u' : Bool},
      replayFrom s true es = some (s', u') -> u' = true
  | _, [], _, _, h => by
      simp [replayFrom] at h
      exact h.2.symm.symm
  | s, e :: es, s', u', h => by
      simp only [replayFrom] at h
      cases h1 : nextStatus s e with
      | none => simp [h1] at h
      | some s1 =>
          simp only [h1, Bool.true_or] at h
          exact unwinding_monotone h

/-- Helper predicate: every reachable unwinding status forces `u = true`. -/
def unwindingInv (s : LoadStatus) (u : Bool) : Prop :=
  (s = .failed ∨ s = .undoStarted ∨ s = .undoFinished ∨ s = .undoFailed) -> u = true

theorem replayFrom_preserves_unwindingInv :
    ∀ {s : LoadStatus} {u : Bool} {es : List EventKind} {s' : LoadStatus} {u' : Bool},
      unwindingInv s u ->
      replayFrom s u es = some (s', u') ->
      unwindingInv s' u'
  | _, _, [], _, _, hinv, h => by
      simp [replayFrom] at h
      rcases h with ⟨rfl, rfl⟩
      exact hinv
  | s, u, e :: es, s', u', hinv, h => by
      simp only [replayFrom] at h
      cases h1 : nextStatus s e with
      | none => simp [h1] at h
      | some s1 =>
          simp only [h1] at h
          have hinv1 : unwindingInv s1 (u || setsUnwinding s1) := by
            intro hs1
            cases s <;> cases e <;> simp [nextStatus] at h1 <;> subst h1
            · simp at hs1
            · simp at hs1
            · simp [setsUnwinding]
            · simp [setsUnwinding]
            · simp [setsUnwinding]
            · have hu : u = true := hinv (Or.inr (Or.inl rfl))
              simp [hu]
          exact replayFrom_preserves_unwindingInv hinv1 h

/-- Theorem 8 (Auditing `src/saga_log.rs:263-270`):
    Even though `SagaLog::record` does not match `UndoFailed` in its `self.unwinding = true`
    branch, any valid log reaching `UndoFailed` is guaranteed to have `unwinding = true`
    because it must have passed through `UndoStarted`. -/
theorem undoFailed_implies_unwinding {es : List EventKind} {u : Bool}
    (h : replay es = some (.undoFailed, u)) :
    u = true := by
  have hinv0 : unwindingInv .neverStarted false := by
    intro hc
    simp at hc
  have hinv := replayFrom_preserves_unwindingInv hinv0 h
  exact hinv (Or.inr (Or.inr (Or.inr rfl)))

/-! ### Theorem Group 4: DAG Parent/Child Recovery Invariants (`src/saga_exec.rs:2194-2262`) -/

/-- Theorem 9: Whenever a child is `started`, `succeeded`, `undoStarted`, or `undoFailed`,
    parent recovery validation holds iff the parent is `succeeded`. -/
theorem recovery_active_or_stuck_child_requires_succeeded_parent (p c : LoadStatus)
    (hc : c = .started ∨ c = .succeeded ∨ c = .undoStarted ∨ c = .undoFailed) :
    recoveryValidateParent p c = true <-> p = .succeeded := by
  rcases hc with rfl | rfl | rfl | rfl <;> cases p <;> simp [recoveryValidateParent]

/-- Theorem 10: A parent in any unwinding state (`undoStarted`, `undoFinished`, `undoFailed`)
    can only validly have children in `{neverStarted, failed, undoFinished}`.
    In particular, a parent can never unwind while a child is still running, succeeded, or stuck. -/
theorem recovery_unwinding_parent_restricts_child (p c : LoadStatus)
    (hp : p = .undoStarted ∨ p = .undoFinished ∨ p = .undoFailed)
    (hval : recoveryValidateParent p c = true) :
    c = .neverStarted ∨ c = .failed ∨ c = .undoFinished := by
  rcases hp with rfl | rfl | rfl <;> cases c <;> simp [recoveryValidateParent] at hval ⊢

/-- Theorem 11: A parent that `neverStarted`, is `started`, or `failed` can ONLY have
    children that `neverStarted` (no child can ever have started before its parent succeeded). -/
theorem recovery_uncompleted_parent_implies_child_neverStarted (p c : LoadStatus)
    (hp : p = .neverStarted ∨ p = .started ∨ p = .failed)
    (hval : recoveryValidateParent p c = true) :
    c = .neverStarted := by
  rcases hp with rfl | rfl | rfl <;> cases c <;> simp [recoveryValidateParent] at hval ⊢

/-- Theorem 12: `neverStarted` child is compatible with every parent state. -/
theorem recovery_neverStarted_child_always_valid (p : LoadStatus) :
    recoveryValidateParent p .neverStarted = true := rfl

#print axioms sortByRank_preserves_valid_replay
#print axioms replay_length_le_four
#print axioms unwinding_monotone
#print axioms undoFailed_implies_unwinding
#print axioms recovery_active_or_stuck_child_requires_succeeded_parent
#print axioms recovery_unwinding_parent_restricts_child
#print axioms recovery_uncompleted_parent_implies_child_neverStarted

end StenoAudit
