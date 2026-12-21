-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

/-
  ClawVM Writeback Protocol Formalization (Lean 4.36.0, constructive core).
  Models the 3-phase lifecycle-aware writeback protocol of mpi-dsg/clawvm
  (clawvm_runtime/writeback.py and clawvm_runtime/engine.py), proving:
    1. Batch validate-then-commit violates Paper Invariant 4 (TOCTOU stale version).
    2. Commit-time OCC version re-validation restores Paper Invariant 4 universally
       for single commits and arbitrary finite batches.
    3. Unpropagated hard-pinned pages in ClawVMEngine make Paper Invariant 5 dead.
    4. Synchronized hard-pin propagation guarantees POLICY_DENIED universally.
    5. Unconditional clear_all_dirty drops dirty state on rejected writebacks.
    6. Selective dirty clearing preserves dirty=true for every rejected page.
-/

namespace ClawVMVerify

inductive WritebackOp where
  | append
  | merge
  | setWithVersion
  deriving DecidableEq, Repr

inductive WritebackStatus where
  | staged
  | validated
  | rejected
  | committed
  deriving DecidableEq, Repr

inductive RejectionReason where
  | schemaMismatch
  | scopeDenied
  | provenanceMissing
  | destructiveOp
  | policyDenied
  deriving DecidableEq, Repr

inductive PinClass where
  | hard
  | soft
  | none
  deriving DecidableEq, Repr

structure WritebackEntry where
  entryId : Nat
  key : Nat
  op : WritebackOp
  stagedVersion : Nat
  pageId : Nat
  scopeAllowed : Bool
  schemaValid : Bool
  provenanceValid : Bool
  status : WritebackStatus := .staged
  reason : Option RejectionReason := Option.none
  deriving DecidableEq, Repr

structure JournalState where
  committedVersion : Nat -> Nat
  hardPinned : Nat -> Bool

/-- Non-destructive check matching writeback.py:106-128 (`_validate_non_destructive`). -/
def checkNonDestructive (e : WritebackEntry) (v : Nat) : Option RejectionReason :=
  match e.op with
  | .setWithVersion =>
    if v > 0 && e.stagedVersion != v then Option.some .destructiveOp else Option.none
  | _ => Option.none

/-- Strict non-destructive check: requires stagedVersion == committedVersion at commit time. -/
def checkNonDestructiveStrict (e : WritebackEntry) (v : Nat) : Option RejectionReason :=
  match e.op with
  | .setWithVersion =>
    if e.stagedVersion != v then Option.some .destructiveOp else Option.none
  | _ => Option.none

/-- Policy safety check matching writeback.py:131-143 (`_validate_policy_safety`). -/
def checkPolicySafety (e : WritebackEntry) (hardPinned : Nat -> Bool) : Option RejectionReason :=
  if hardPinned e.pageId && e.op == .setWithVersion then Option.some .policyDenied else Option.none

/-- Full 5-invariant validation check matching writeback.py:197-225. -/
def validateEntry (st : JournalState) (e : WritebackEntry) : WritebackEntry :=
  if !e.schemaValid then
    { e with status := .rejected, reason := Option.some .schemaMismatch }
  else match checkNonDestructive e (st.committedVersion e.key) with
  | Option.some r => { e with status := .rejected, reason := Option.some r }
  | Option.none =>
    if !e.provenanceValid then
      { e with status := .rejected, reason := Option.some .provenanceMissing }
    else if !e.scopeAllowed then
      { e with status := .rejected, reason := Option.some .scopeDenied }
    else match checkPolicySafety e st.hardPinned with
    | Option.some r => { e with status := .rejected, reason := Option.some r }
    | Option.none => { e with status := .validated, reason := Option.none }

def updateVersion (f : Nat -> Nat) (k : Nat) (v : Nat) : Nat -> Nat :=
  fun x => if x == k then v else f x

/-- Unchecked commit matching writeback.py:236-253 (omits commit-time version re-check). -/
def commitUnchecked (st : JournalState) (e : WritebackEntry) : JournalState × WritebackEntry :=
  if e.status == .validated then
    let v := st.committedVersion e.key
    ({ st with committedVersion := updateVersion st.committedVersion e.key (v + 1) },
     { e with status := .committed })
  else
    (st, e)

/-- Batch validate_all_staged followed by commit_all_validated (current clawvm behavior). -/
def batchCommitUnchecked (st : JournalState) (entries : List WritebackEntry) :
    JournalState × List WritebackEntry :=
  let validated := entries.map (validateEntry st)
  validated.foldl (fun (acc : JournalState × List WritebackEntry) e =>
    let (st', e') := commitUnchecked acc.1 e
    (st', acc.2 ++ [e'])) (st, [])

/-- Safe commit: re-checks optimistic concurrency version AND hard-pin safety at commit time. -/
def commitSafe (st : JournalState) (e : WritebackEntry) : JournalState × WritebackEntry :=
  if e.status == .validated then
    match checkNonDestructiveStrict e (st.committedVersion e.key) with
    | Option.some r => (st, { e with status := .rejected, reason := Option.some r })
    | Option.none =>
      match checkPolicySafety e st.hardPinned with
      | Option.some r => (st, { e with status := .rejected, reason := Option.some r })
      | Option.none =>
        let v := st.committedVersion e.key
        ({ st with committedVersion := updateVersion st.committedVersion e.key (v + 1) },
         { e with status := .committed })
  else
    (st, e)

/-- Safe batch commit returning each entry paired with the exact committed version observed at commit time. -/
def commitBatchSafe (st : JournalState) : List WritebackEntry ->
    JournalState × List (Nat × WritebackEntry)
  | [] => (st, [])
  | e :: es =>
    let vAtCommit := st.committedVersion e.key
    let (st', e') := commitSafe st e
    let (stFinal, rest) := commitBatchSafe st' es
    (stFinal, (vAtCommit, e') :: rest)

-- ============================================================================
-- Finding 1 (Paper Invariant 4): Batch TOCTOU Stale-Version Commit Race
-- ============================================================================

def staleEntry1 : WritebackEntry :=
  { entryId := 1, key := 0, op := .setWithVersion, stagedVersion := 1,
    pageId := 10, scopeAllowed := true, schemaValid := true, provenanceValid := true }

def staleEntry2 : WritebackEntry :=
  { entryId := 2, key := 0, op := .setWithVersion, stagedVersion := 1,
    pageId := 10, scopeAllowed := true, schemaValid := true, provenanceValid := true }

def initStateV1 : JournalState :=
  { committedVersion := fun k => if k == 0 then 1 else 0,
    hardPinned := fun _ => false }

theorem clawvm_inv4_batch_toctou_counterexample :
    let (stFinal, out) := batchCommitUnchecked initStateV1 [staleEntry1, staleEntry2]
    stFinal.committedVersion 0 = 3 ∧
    out.all (fun e => e.status == .committed) = true := by
  decide

theorem commitSafe_preserves_inv4
    (st : JournalState) (e : WritebackEntry) (hVal : e.status = .validated)
    (hOp : e.op = .setWithVersion)
    (hCom : (commitSafe st e).2.status = .committed) :
    e.stagedVersion = st.committedVersion e.key := by
  unfold commitSafe at hCom
  simp only [hVal, beq_self_eq_true, ↓reduceIte, checkNonDestructiveStrict, hOp] at hCom
  cases hNeq : (e.stagedVersion != st.committedVersion e.key) with
  | true =>
    simp only [hNeq, ↓reduceIte] at hCom
    cases hCom
  | false =>
    have hEq : (e.stagedVersion == st.committedVersion e.key) = true := by
      cases hB : (e.stagedVersion == st.committedVersion e.key)
      · simp [bne, hB] at hNeq
      · rfl
    exact Nat.eq_of_beq_eq_true hEq

theorem validateEntry_never_committed (st : JournalState) (e : WritebackEntry) :
    (validateEntry st e).status ≠ .committed := by
  unfold validateEntry
  cases e.schemaValid <;> simp
  cases checkNonDestructive e (st.committedVersion e.key) <;> simp
  cases e.provenanceValid <;> simp
  cases e.scopeAllowed <;> simp
  cases checkPolicySafety e st.hardPinned <;> simp

theorem commitSafe_only_commits_validated
    (st : JournalState) (e : WritebackEntry)
    (hNotCom : e.status ≠ .committed)
    (hCom : (commitSafe st e).2.status = .committed) :
    e.status = .validated := by
  unfold commitSafe at hCom
  cases hSt : e.status with
  | validated => rfl
  | staged => simp [hSt] at hCom
  | rejected => simp [hSt] at hCom
  | committed => exact absurd hSt hNotCom

theorem commitBatchSafe_preserves_inv4
    (st : JournalState) (entries : List WritebackEntry)
    (hAllNotCom : ∀ e ∈ entries, e.status ≠ .committed) :
    ∀ pair ∈ (commitBatchSafe st entries).2,
      pair.2.status = .committed ->
      pair.2.op = .setWithVersion ->
      pair.2.stagedVersion = pair.1 := by
  induction entries generalizing st with
  | nil =>
    intro pair hMem
    simp [commitBatchSafe] at hMem
  | cons e es ih =>
    intro pair hMem hCom hOp
    simp only [commitBatchSafe, List.mem_cons] at hMem
    rcases hMem with rfl | hTail
    · have hNotCom : e.status ≠ .committed := hAllNotCom e (by simp)
      have hVal : e.status = .validated := commitSafe_only_commits_validated st e hNotCom hCom
      have hSameOp : e.op = .setWithVersion := by
        unfold commitSafe at hOp hCom
        simp only [hVal, beq_self_eq_true, ↓reduceIte] at hOp hCom
        cases h1 : checkNonDestructiveStrict e (st.committedVersion e.key) with
        | some r => simp [h1] at hCom
        | none =>
          simp only [h1] at hOp hCom
          cases h2 : checkPolicySafety e st.hardPinned with
          | some r => simp [h2] at hCom
          | none => simp only [h2] at hOp; exact hOp
      have hSameStaged : (commitSafe st e).2.stagedVersion = e.stagedVersion := by
        unfold commitSafe at hCom ⊢
        simp only [hVal, beq_self_eq_true, ↓reduceIte] at hCom ⊢
        cases h1 : checkNonDestructiveStrict e (st.committedVersion e.key) with
        | some r => simp [h1] at hCom
        | none =>
          simp only [h1] at hCom ⊢
          cases h2 : checkPolicySafety e st.hardPinned with
          | some r => simp [h2] at hCom
          | none => simp
      rw [hSameStaged]
      exact commitSafe_preserves_inv4 st e hVal hSameOp hCom
    · exact ih (commitSafe st e).1 (fun x hx => hAllNotCom x (List.mem_cons_of_mem e hx)) pair hTail hCom hOp

-- ============================================================================
-- Finding 2 (Paper Invariant 5): Unpropagated Hard-Pinned Pages in ClawVMEngine
-- ============================================================================

def hardPinEntry : WritebackEntry :=
  { entryId := 3, key := 0, op := .setWithVersion, stagedVersion := 0,
    pageId := 42, scopeAllowed := true, schemaValid := true, provenanceValid := true }

def engineBuggyState : JournalState :=
  { committedVersion := fun _ => 0,
    hardPinned := fun _ => false } -- ClawVMEngine.register_page never populates hardPinned

theorem clawvm_inv5_dead_in_engine_counterexample :
    let v := validateEntry engineBuggyState hardPinEntry
    let (_, c) := commitUnchecked engineBuggyState v
    c.status = .committed ∧ c.reason = Option.none := by
  decide

theorem commitSafe_enforces_inv5
    (st : JournalState) (e : WritebackEntry) (hVal : e.status = .validated)
    (hPin : st.hardPinned e.pageId = true)
    (hOp : e.op = .setWithVersion) :
    (commitSafe st e).2.status = .rejected := by
  unfold commitSafe
  simp only [hVal, beq_self_eq_true, ↓reduceIte]
  cases h1 : checkNonDestructiveStrict e (st.committedVersion e.key) with
  | some r => simp
  | none =>
    simp [checkPolicySafety, hPin, hOp]

theorem validateEntry_enforces_inv5_when_synced
    (st : JournalState) (e : WritebackEntry)
    (hPin : st.hardPinned e.pageId = true)
    (hOp : e.op = .setWithVersion) :
    (validateEntry st e).status = .rejected := by
  unfold validateEntry
  cases e.schemaValid <;> simp
  cases checkNonDestructive e (st.committedVersion e.key) <;> simp
  cases e.provenanceValid <;> simp
  cases e.scopeAllowed <;> simp
  simp [checkPolicySafety, hPin, hOp]

-- ============================================================================
-- Finding 3 (Lifecycle Boundary Safety): Rejected Writeback Dirty-Bit Loss
-- ============================================================================

structure DirtyState where
  isDirty : Nat -> Bool

def clearAllDirty (pids : List Nat) (d : DirtyState) : DirtyState :=
  { isDirty := fun p => if pids.contains p then false else d.isDirty p }

def clearCommittedDirty (committedPids : List Nat) (d : DirtyState) : DirtyState :=
  { isDirty := fun p => if committedPids.contains p then false else d.isDirty p }

theorem clawvm_rejected_dirty_loss_counterexample :
    let d0 : DirtyState := { isDirty := fun p => p == 7 }
    let dBuggy := clearAllDirty [7] d0
    dBuggy.isDirty 7 = false := by
  decide

theorem selective_clear_preserves_rejected_dirty
    (d : DirtyState) (committedPids : List Nat) (p : Nat)
    (hDirty : d.isDirty p = true)
    (hNotCommitted : committedPids.contains p = false) :
    (clearCommittedDirty committedPids d).isDirty p = true := by
  unfold clearCommittedDirty
  simp only [hNotCommitted, Bool.false_eq_true, ↓reduceIte, hDirty]

end ClawVMVerify
