-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

import DelegatedMcpIfc.Policy

/-!
# Multi-Agent MCP Delegation Monitor, Declarative Step Semantics, and Causal Observer

Defines:
- `Event` (`toolCall`, `spawnChild`, `returnChild`, `emergencyStop`), `HumanResponse`, `Verdict`
- `SessionState`, `WorldState`, executable `step` and `runTrace`
- Declarative 22-rule inductive operational judgments `StepSpec` and `RunSpec`
- Bidirectional refinement theorems (`impl_eq_spec`, `step_spec_det`, `impl_iff_spec`,
  `run_refines_step`, `run_iff_spec`)
- Black-box `MonitorEngine` interface and engine-independent `CausalState` observer with
  simulation theorems (`init_simulates_causal`, `step_preserves_causal_simulation`)
-/

namespace DelegatedMcpIfc

/-- Numeric identifier for root and delegated subagent sessions. -/
abbrev SessionId := Nat

/-- Multi-agent MCP gateway events. -/
inductive Event where
  | toolCall (sessionId : SessionId) (call : ToolCall)
  | spawnChild (parentId : SessionId) (childId : SessionId) (attenuatedCaps : CapSet)
  | returnChild (childId : SessionId)
  | emergencyStop
  deriving DecidableEq, Repr, Inhabited

/-- Human operator input supplied when a rule or tainted high-impact action requires approval. -/
inductive HumanResponse where
  | noApproval
  | approve
  | deny
  deriving DecidableEq, Repr, Inhabited

/-- Explicit machine-readable reason why an event was denied. -/
inductive DeniedReason where
  | emergencyStopped
  | unknownOrInactiveSession
  | duplicateChildSession
  | invalidReturnParent
  | unlistedServerOrResource
  | unmatchedRule
  | deniedByRule
  | missingCapability
  | latticeViolation
  | humanDenied
  deriving DecidableEq, Repr, Inhabited

/-- Monitor decision emitted for each processed event. -/
inductive Verdict where
  | allowed
  | approved
  | asked
  | denied (reason : DeniedReason)
  | halted
  deriving DecidableEq, Repr, Inhabited

namespace Verdict

/-- True if and only if a tool call or delegation transition was permitted to execute. -/
def didExecute : Verdict → Bool
  | .allowed => true
  | .approved => true
  | .asked => false
  | .denied _ => false
  | .halted => false

end Verdict

/-- Initial root session configuration. -/
structure RootConfig where
  rootId   : SessionId := 0
  label    : Label := .«public»
  outsider : Bool := false
  caps     : CapSet
  deriving DecidableEq, Repr, Inhabited

/-- Runtime taint, capability mask, parent link, and lifecycle state of one session. -/
structure SessionState where
  id       : SessionId
  parentId : Option SessionId
  label    : Label
  outsider : Bool
  caps     : CapSet
  active   : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Global multi-agent monitor state: active/closed session table plus emergency stop latch. -/
structure WorldState where
  sessions : List (SessionId × SessionState)
  stopped  : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace WorldState

/-- Construct initial monitor state containing a single active root session. -/
def init (cfg : RootConfig) : WorldState :=
  { sessions := [(cfg.rootId, {
      id := cfg.rootId
      parentId := none
      label := cfg.label
      outsider := cfg.outsider
      caps := cfg.caps
      active := true
    })]
    stopped := false }

end WorldState

/-- Apply the post-execution taint transition of a matched rule and target resource label. -/
def applyToolEffect (world : WorldState) (sid : SessionId) (sess : SessionState)
    (rule : Rule) (resLbl : Label) : WorldState :=
  let newLabel := if rule.reads then sess.label.join resLbl else sess.label
  let newOutsider := sess.outsider || rule.outsider
  { world with
    sessions := SessionMap.upsert world.sessions sid
      { sess with label := newLabel, outsider := newOutsider } }

/-- Executable monitor transition for `Event.toolCall` when `world.stopped = false`. -/
def stepToolCall (policy : Policy) (world : WorldState) (sid : SessionId)
    (call : ToolCall) (resp : HumanResponse) : Verdict × WorldState :=
  match SessionMap.find world.sessions sid with
  | none => (.denied .unknownOrInactiveSession, world)
  | some sess =>
    if !sess.active then
      (.denied .unknownOrInactiveSession, world)
    else
      match resolveResourceLabel policy call with
      | none => (.denied .unlistedServerOrResource, world)
      | some resLbl =>
        match firstMatchingRule policy.rules call with
        | none => (.denied .unmatchedRule, world)
        | some rule =>
          if decide (rule.effect = .deny) then
            (.denied .deniedByRule, world)
          else if !rule.requiredCaps.subsetB sess.caps then
            (.denied .missingCapability, world)
          else if rule.writes && !sess.label.ble resLbl then
            (.denied .latticeViolation, world)
          else
            let updated := applyToolEffect world sid sess rule resLbl
            let effectiveOutsider := sess.outsider || rule.outsider
            let needsApproval := decide (rule.effect = .ask) || (effectiveOutsider && decide (rule.impact = .high))
            if !needsApproval then
              (.allowed, updated)
            else
              match resp with
              | .approve => (.approved, updated)
              | .noApproval => (.asked, world)
              | .deny => (.denied .humanDenied, world)

/-- Executable monitor transition for `Event.spawnChild` when `world.stopped = false`. -/
def stepSpawnChild (world : WorldState) (parentId childId : SessionId)
    (attenuatedCaps : CapSet) : Verdict × WorldState :=
  match SessionMap.find world.sessions parentId with
  | none => (.denied .unknownOrInactiveSession, world)
  | some parent =>
    if !parent.active then
      (.denied .unknownOrInactiveSession, world)
    else
      match SessionMap.find world.sessions childId with
      | some _ => (.denied .duplicateChildSession, world)
      | none =>
        let child : SessionState := {
          id := childId
          parentId := some parentId
          label := parent.label
          outsider := parent.outsider
          caps := parent.caps.inter attenuatedCaps
          active := true
        }
        (.allowed, { world with sessions := SessionMap.upsert world.sessions childId child })

/-- Apply the state transition of merging a returning child session into its parent. -/
def applyReturnEffect (world : WorldState) (childId : SessionId) (child : SessionState)
    (parentId : SessionId) (parent : SessionState) : WorldState :=
  let closedChild := { child with active := false }
  let mergedParent := {
    parent with
    label := parent.label.join child.label
    outsider := parent.outsider || child.outsider
  }
  let s1 := SessionMap.upsert world.sessions childId closedChild
  let s2 := SessionMap.upsert s1 parentId mergedParent
  { world with sessions := s2 }

/-- Executable monitor transition for `Event.returnChild` when `world.stopped = false`. -/
def stepReturnChild (world : WorldState) (childId : SessionId) : Verdict × WorldState :=
  match SessionMap.find world.sessions childId with
  | none => (.denied .unknownOrInactiveSession, world)
  | some child =>
    if !child.active then
      (.denied .unknownOrInactiveSession, world)
    else
      match child.parentId with
      | none => (.denied .invalidReturnParent, world)
      | some parentId =>
        if decide (parentId = childId) then
          (.denied .invalidReturnParent, world)
        else
          match SessionMap.find world.sessions parentId with
          | none => (.denied .invalidReturnParent, world)
          | some parent =>
            if !parent.active then
              (.denied .invalidReturnParent, world)
            else
              (.allowed, applyReturnEffect world childId child parentId parent)

/-- Executable single-event transition of the verified multi-agent MCP monitor. -/
def step (policy : Policy) (world : WorldState) (ev : Event) (resp : HumanResponse) :
    Verdict × WorldState :=
  match ev with
  | .emergencyStop => (.halted, { world with stopped := true })
  | .toolCall sid call =>
    if world.stopped then (.denied .emergencyStopped, world)
    else stepToolCall policy world sid call resp
  | .spawnChild parentId childId attenuatedCaps =>
    if world.stopped then (.denied .emergencyStopped, world)
    else stepSpawnChild world parentId childId attenuatedCaps
  | .returnChild childId =>
    if world.stopped then (.denied .emergencyStopped, world)
    else stepReturnChild world childId

/-- Execute a list of `(Event, HumanResponse)` inputs sequentially from `world`. -/
def runTrace (policy : Policy) (world : WorldState) :
    List (Event × HumanResponse) → List Verdict × WorldState
  | [] => ([], world)
  | (ev, resp) :: rest =>
    let (v, world1) := step policy world ev resp
    let (vs, worldFinal) := runTrace policy world1 rest
    (v :: vs, worldFinal)

/-- Propositional predicate stating when a matched call requires explicit human approval. -/
def NeedsHumanApproval (sess : SessionState) (rule : Rule) : Prop :=
  rule.effect = .ask ∨ ((sess.outsider || rule.outsider) = true ∧ rule.impact = .high)

/-- Declarative single-step operational semantics of the multi-agent MCP monitor. -/
inductive StepSpec (policy : Policy) (world : WorldState) :
    Event → HumanResponse → Verdict → WorldState → Prop where
  | emergencyStop (resp : HumanResponse) :
      StepSpec policy world .emergencyStop resp .halted { world with stopped := true }
  | stoppedDeny (ev : Event) (resp : HumanResponse) :
      ev ≠ .emergencyStop →
      world.stopped = true →
      StepSpec policy world ev resp (.denied .emergencyStopped) world
  | toolUnknown (sid : SessionId) (call : ToolCall) (resp : HumanResponse) :
      world.stopped = false →
      SessionMap.find world.sessions sid = none →
      StepSpec policy world (.toolCall sid call) resp (.denied .unknownOrInactiveSession) world
  | toolInactive (sid : SessionId) (call : ToolCall) (resp : HumanResponse) (sess : SessionState) :
      world.stopped = false →
      SessionMap.find world.sessions sid = some sess →
      sess.active = false →
      StepSpec policy world (.toolCall sid call) resp (.denied .unknownOrInactiveSession) world
  | toolUnlisted (sid : SessionId) (call : ToolCall) (resp : HumanResponse) (sess : SessionState) :
      world.stopped = false →
      SessionMap.find world.sessions sid = some sess →
      sess.active = true →
      resolveResourceLabel policy call = none →
      StepSpec policy world (.toolCall sid call) resp (.denied .unlistedServerOrResource) world
  | toolUnmatched (sid : SessionId) (call : ToolCall) (resp : HumanResponse)
      (sess : SessionState) (resLbl : Label) :
      world.stopped = false →
      SessionMap.find world.sessions sid = some sess →
      sess.active = true →
      resolveResourceLabel policy call = some resLbl →
      firstMatchingRule policy.rules call = none →
      StepSpec policy world (.toolCall sid call) resp (.denied .unmatchedRule) world
  | toolDenyRule (sid : SessionId) (call : ToolCall) (resp : HumanResponse)
      (sess : SessionState) (resLbl : Label) (rule : Rule) :
      world.stopped = false →
      SessionMap.find world.sessions sid = some sess →
      sess.active = true →
      resolveResourceLabel policy call = some resLbl →
      firstMatchingRule policy.rules call = some rule →
      rule.effect = .deny →
      StepSpec policy world (.toolCall sid call) resp (.denied .deniedByRule) world
  | toolMissingCap (sid : SessionId) (call : ToolCall) (resp : HumanResponse)
      (sess : SessionState) (resLbl : Label) (rule : Rule) :
      world.stopped = false →
      SessionMap.find world.sessions sid = some sess →
      sess.active = true →
      resolveResourceLabel policy call = some resLbl →
      firstMatchingRule policy.rules call = some rule →
      rule.effect ≠ .deny →
      ¬ CapSet.subset rule.requiredCaps sess.caps →
      StepSpec policy world (.toolCall sid call) resp (.denied .missingCapability) world
  | toolLatticeDeny (sid : SessionId) (call : ToolCall) (resp : HumanResponse)
      (sess : SessionState) (resLbl : Label) (rule : Rule) :
      world.stopped = false →
      SessionMap.find world.sessions sid = some sess →
      sess.active = true →
      resolveResourceLabel policy call = some resLbl →
      firstMatchingRule policy.rules call = some rule →
      rule.effect ≠ .deny →
      CapSet.subset rule.requiredCaps sess.caps →
      rule.writes = true →
      ¬ (sess.label ≤ resLbl) →
      StepSpec policy world (.toolCall sid call) resp (.denied .latticeViolation) world
  | toolAllow (sid : SessionId) (call : ToolCall) (resp : HumanResponse)
      (sess : SessionState) (resLbl : Label) (rule : Rule) :
      world.stopped = false →
      SessionMap.find world.sessions sid = some sess →
      sess.active = true →
      resolveResourceLabel policy call = some resLbl →
      firstMatchingRule policy.rules call = some rule →
      rule.effect = .allow →
      CapSet.subset rule.requiredCaps sess.caps →
      (rule.writes = true → sess.label ≤ resLbl) →
      ¬ NeedsHumanApproval sess rule →
      StepSpec policy world (.toolCall sid call) resp .allowed
        (applyToolEffect world sid sess rule resLbl)
  | toolApprove (sid : SessionId) (call : ToolCall)
      (sess : SessionState) (resLbl : Label) (rule : Rule) :
      world.stopped = false →
      SessionMap.find world.sessions sid = some sess →
      sess.active = true →
      resolveResourceLabel policy call = some resLbl →
      firstMatchingRule policy.rules call = some rule →
      rule.effect ≠ .deny →
      CapSet.subset rule.requiredCaps sess.caps →
      (rule.writes = true → sess.label ≤ resLbl) →
      NeedsHumanApproval sess rule →
      StepSpec policy world (.toolCall sid call) .approve .approved
        (applyToolEffect world sid sess rule resLbl)
  | toolAsk (sid : SessionId) (call : ToolCall)
      (sess : SessionState) (resLbl : Label) (rule : Rule) :
      world.stopped = false →
      SessionMap.find world.sessions sid = some sess →
      sess.active = true →
      resolveResourceLabel policy call = some resLbl →
      firstMatchingRule policy.rules call = some rule →
      rule.effect ≠ .deny →
      CapSet.subset rule.requiredCaps sess.caps →
      (rule.writes = true → sess.label ≤ resLbl) →
      NeedsHumanApproval sess rule →
      StepSpec policy world (.toolCall sid call) .noApproval .asked world
  | toolHumanDeny (sid : SessionId) (call : ToolCall)
      (sess : SessionState) (resLbl : Label) (rule : Rule) :
      world.stopped = false →
      SessionMap.find world.sessions sid = some sess →
      sess.active = true →
      resolveResourceLabel policy call = some resLbl →
      firstMatchingRule policy.rules call = some rule →
      rule.effect ≠ .deny →
      CapSet.subset rule.requiredCaps sess.caps →
      (rule.writes = true → sess.label ≤ resLbl) →
      NeedsHumanApproval sess rule →
      StepSpec policy world (.toolCall sid call) .deny (.denied .humanDenied) world
  | spawnUnknown (parentId childId : SessionId) (reqCaps : CapSet) (resp : HumanResponse) :
      world.stopped = false →
      SessionMap.find world.sessions parentId = none →
      StepSpec policy world (.spawnChild parentId childId reqCaps) resp
        (.denied .unknownOrInactiveSession) world
  | spawnInactive (parentId childId : SessionId) (reqCaps : CapSet) (resp : HumanResponse)
      (parent : SessionState) :
      world.stopped = false →
      SessionMap.find world.sessions parentId = some parent →
      parent.active = false →
      StepSpec policy world (.spawnChild parentId childId reqCaps) resp
        (.denied .unknownOrInactiveSession) world
  | spawnDuplicate (parentId childId : SessionId) (reqCaps : CapSet) (resp : HumanResponse)
      (parent existing : SessionState) :
      world.stopped = false →
      SessionMap.find world.sessions parentId = some parent →
      parent.active = true →
      SessionMap.find world.sessions childId = some existing →
      StepSpec policy world (.spawnChild parentId childId reqCaps) resp
        (.denied .duplicateChildSession) world
  | spawnAllow (parentId childId : SessionId) (reqCaps : CapSet) (resp : HumanResponse)
      (parent : SessionState) :
      world.stopped = false →
      SessionMap.find world.sessions parentId = some parent →
      parent.active = true →
      SessionMap.find world.sessions childId = none →
      StepSpec policy world (.spawnChild parentId childId reqCaps) resp .allowed
        { world with sessions := SessionMap.upsert world.sessions childId {
            id := childId
            parentId := some parentId
            label := parent.label
            outsider := parent.outsider
            caps := parent.caps.inter reqCaps
            active := true } }
  | returnUnknown (childId : SessionId) (resp : HumanResponse) :
      world.stopped = false →
      SessionMap.find world.sessions childId = none →
      StepSpec policy world (.returnChild childId) resp (.denied .unknownOrInactiveSession) world
  | returnInactive (childId : SessionId) (resp : HumanResponse) (child : SessionState) :
      world.stopped = false →
      SessionMap.find world.sessions childId = some child →
      child.active = false →
      StepSpec policy world (.returnChild childId) resp (.denied .unknownOrInactiveSession) world
  | returnNoParent (childId : SessionId) (resp : HumanResponse) (child : SessionState) :
      world.stopped = false →
      SessionMap.find world.sessions childId = some child →
      child.active = true →
      child.parentId = none →
      StepSpec policy world (.returnChild childId) resp (.denied .invalidReturnParent) world
  | returnSelfParent (childId : SessionId) (resp : HumanResponse)
      (child : SessionState) (parentId : SessionId) :
      world.stopped = false →
      SessionMap.find world.sessions childId = some child →
      child.active = true →
      child.parentId = some parentId →
      parentId = childId →
      StepSpec policy world (.returnChild childId) resp (.denied .invalidReturnParent) world
  | returnMissingParent (childId : SessionId) (resp : HumanResponse)
      (child : SessionState) (parentId : SessionId) :
      world.stopped = false →
      SessionMap.find world.sessions childId = some child →
      child.active = true →
      child.parentId = some parentId →
      parentId ≠ childId →
      SessionMap.find world.sessions parentId = none →
      StepSpec policy world (.returnChild childId) resp (.denied .invalidReturnParent) world
  | returnInactiveParent (childId : SessionId) (resp : HumanResponse)
      (child parent : SessionState) (parentId : SessionId) :
      world.stopped = false →
      SessionMap.find world.sessions childId = some child →
      child.active = true →
      child.parentId = some parentId →
      parentId ≠ childId →
      SessionMap.find world.sessions parentId = some parent →
      parent.active = false →
      StepSpec policy world (.returnChild childId) resp (.denied .invalidReturnParent) world
  | returnAllow (childId : SessionId) (resp : HumanResponse)
      (child parent : SessionState) (parentId : SessionId) :
      world.stopped = false →
      SessionMap.find world.sessions childId = some child →
      child.active = true →
      child.parentId = some parentId →
      parentId ≠ childId →
      SessionMap.find world.sessions parentId = some parent →
      parent.active = true →
      StepSpec policy world (.returnChild childId) resp .allowed
        (applyReturnEffect world childId child parentId parent)

/-- Declarative multi-step trace execution relation built inductively from `StepSpec`. -/
inductive RunSpec (policy : Policy) :
    WorldState → List (Event × HumanResponse) → List Verdict → WorldState → Prop where
  | nil (world : WorldState) :
      RunSpec policy world [] [] world
  | cons {world world1 worldFinal : WorldState}
      {ev : Event} {resp : HumanResponse} {v : Verdict}
      {rest : List (Event × HumanResponse)} {vs : List Verdict} :
      StepSpec policy world ev resp v world1 →
      RunSpec policy world1 rest vs worldFinal →
      RunSpec policy world ((ev, resp) :: rest) (v :: vs) worldFinal

private theorem needsApproval_bool_iff (sess : SessionState) (rule : Rule) :
    (decide (rule.effect = .ask) || ((sess.outsider || rule.outsider) && decide (rule.impact = .high))) = true ↔
      NeedsHumanApproval sess rule := by
  unfold NeedsHumanApproval
  cases he : rule.effect <;> cases ho : (sess.outsider || rule.outsider) <;> cases hi : rule.impact <;>
    simp

theorem impl_eq_spec (policy : Policy) (world : WorldState) (ev : Event) (resp : HumanResponse) :
    StepSpec policy world ev resp (step policy world ev resp).1 (step policy world ev resp).2 := by
  cases ev with
  | emergencyStop =>
    exact StepSpec.emergencyStop resp
  | toolCall sid call =>
    unfold step
    cases hstop : world.stopped with
    | true =>
      exact StepSpec.stoppedDeny (.toolCall sid call) resp (by intro h; cases h) hstop
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold stepToolCall
      cases hfind : SessionMap.find world.sessions sid with
      | none =>
        exact StepSpec.toolUnknown sid call resp hstop hfind
      | some sess =>
        simp only []
        cases hact : sess.active with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          exact StepSpec.toolInactive sid call resp sess hstop hfind hact
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hres : resolveResourceLabel policy call with
          | none =>
            exact StepSpec.toolUnlisted sid call resp sess hstop hfind hact hres
          | some resLbl =>
            simp only []
            cases hrule : firstMatchingRule policy.rules call with
            | none =>
              exact StepSpec.toolUnmatched sid call resp sess resLbl hstop hfind hact hres hrule
            | some rule =>
              simp only []
              cases hdeny : decide (rule.effect = .deny) with
              | true =>
                simp only [↓reduceIte]
                have heff : rule.effect = .deny := of_decide_eq_true hdeny
                exact StepSpec.toolDenyRule sid call resp sess resLbl rule
                  hstop hfind hact hres hrule heff
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hnot_deny : rule.effect ≠ .deny := by
                  intro heq
                  rw [heq] at hdeny
                  cases hdeny
                cases hcap : rule.requiredCaps.subsetB sess.caps with
                | false =>
                  simp only [Bool.not_false, ↓reduceIte]
                  have hncap : ¬ CapSet.subset rule.requiredCaps sess.caps := by
                    intro hs
                    have ht := (CapSet.subsetB_eq_true_iff rule.requiredCaps sess.caps).mpr hs
                    rw [hcap] at ht
                    cases ht
                  exact StepSpec.toolMissingCap sid call resp sess resLbl rule
                    hstop hfind hact hres hrule hnot_deny hncap
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  have hscap : CapSet.subset rule.requiredCaps sess.caps :=
                    (CapSet.subsetB_eq_true_iff rule.requiredCaps sess.caps).mp hcap
                  cases hlat : (rule.writes && !sess.label.ble resLbl) with
                  | true =>
                    simp only [↓reduceIte]
                    rw [Bool.and_eq_true, Bool.not_eq_true'] at hlat
                    have hnle : ¬ (sess.label ≤ resLbl) := by
                      intro hle
                      have ht := (Label.ble_eq_true_iff sess.label resLbl).mpr hle
                      rw [hlat.2] at ht
                      cases ht
                    exact StepSpec.toolLatticeDeny sid call resp sess resLbl rule
                      hstop hfind hact hres hrule hnot_deny hscap hlat.1 hnle
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    have hwok : rule.writes = true → sess.label ≤ resLbl := by
                      intro hw
                      rw [hw, Bool.true_and] at hlat
                      cases hble : sess.label.ble resLbl with
                      | true => exact (Label.ble_eq_true_iff sess.label resLbl).mp hble
                      | false => rw [hble] at hlat; cases hlat
                    cases hneed : (decide (rule.effect = .ask) ||
                        ((sess.outsider || rule.outsider) && decide (rule.impact = .high))) with
                    | false =>
                      simp only [Bool.not_false, ↓reduceIte]
                      have hnneed : ¬ NeedsHumanApproval sess rule := by
                        intro hn
                        have ht := (needsApproval_bool_iff sess rule).mpr hn
                        rw [hneed] at ht
                        cases ht
                      have hall : rule.effect = .allow := by
                        cases he : rule.effect with
                        | allow => rfl
                        | ask => rw [he] at hneed; cases hneed
                        | deny => exact False.elim (hnot_deny he)
                      exact StepSpec.toolAllow sid call resp sess resLbl rule
                        hstop hfind hact hres hrule hall hscap hwok hnneed
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      have hyneed : NeedsHumanApproval sess rule :=
                        (needsApproval_bool_iff sess rule).mp hneed
                      cases resp with
                      | approve =>
                        exact StepSpec.toolApprove sid call sess resLbl rule
                          hstop hfind hact hres hrule hnot_deny hscap hwok hyneed
                      | noApproval =>
                        exact StepSpec.toolAsk sid call sess resLbl rule
                          hstop hfind hact hres hrule hnot_deny hscap hwok hyneed
                      | deny =>
                        exact StepSpec.toolHumanDeny sid call sess resLbl rule
                          hstop hfind hact hres hrule hnot_deny hscap hwok hyneed
  | spawnChild parentId childId reqCaps =>
    unfold step
    cases hstop : world.stopped with
    | true =>
      exact StepSpec.stoppedDeny (.spawnChild parentId childId reqCaps) resp
        (by intro h; cases h) hstop
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold stepSpawnChild
      cases hfp : SessionMap.find world.sessions parentId with
      | none =>
        exact StepSpec.spawnUnknown parentId childId reqCaps resp hstop hfp
      | some parent =>
        simp only []
        cases hpact : parent.active with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          exact StepSpec.spawnInactive parentId childId reqCaps resp parent hstop hfp hpact
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hfc : SessionMap.find world.sessions childId with
          | some existing =>
            exact StepSpec.spawnDuplicate parentId childId reqCaps resp parent existing
              hstop hfp hpact hfc
          | none =>
            exact StepSpec.spawnAllow parentId childId reqCaps resp parent hstop hfp hpact hfc
  | returnChild childId =>
    unfold step
    cases hstop : world.stopped with
    | true =>
      exact StepSpec.stoppedDeny (.returnChild childId) resp (by intro h; cases h) hstop
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold stepReturnChild
      cases hfc : SessionMap.find world.sessions childId with
      | none =>
        exact StepSpec.returnUnknown childId resp hstop hfc
      | some child =>
        simp only []
        cases hcact : child.active with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          exact StepSpec.returnInactive childId resp child hstop hfc hcact
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hpid : child.parentId with
          | none =>
            exact StepSpec.returnNoParent childId resp child hstop hfc hcact hpid
          | some parentId =>
            simp only []
            cases hself : decide (parentId = childId) with
            | true =>
              simp only [↓reduceIte]
              exact StepSpec.returnSelfParent childId resp child parentId
                hstop hfc hcact hpid (of_decide_eq_true hself)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hne : parentId ≠ childId := by
                intro heq
                subst heq
                rw [decide_eq_true rfl] at hself
                cases hself
              cases hfp : SessionMap.find world.sessions parentId with
              | none =>
                exact StepSpec.returnMissingParent childId resp child parentId
                  hstop hfc hcact hpid hne hfp
              | some parent =>
                simp only []
                cases hpact : parent.active with
                | false =>
                  simp only [Bool.not_false, ↓reduceIte]
                  exact StepSpec.returnInactiveParent childId resp child parent parentId
                    hstop hfc hcact hpid hne hfp hpact
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  exact StepSpec.returnAllow childId resp child parent parentId
                    hstop hfc hcact hpid hne hfp hpact

theorem step_spec_det {policy : Policy} {world world' : WorldState}
    {ev : Event} {resp : HumanResponse} {v : Verdict}
    (h : StepSpec policy world ev resp v world') :
    step policy world ev resp = (v, world') := by
  cases h with
  | emergencyStop => rfl
  | stoppedDeny ev _ hne hstop =>
    cases ev with
    | emergencyStop => exact False.elim (hne rfl)
    | toolCall _ _ => simp [step, hstop]
    | spawnChild _ _ _ => simp [step, hstop]
    | returnChild _ => simp [step, hstop]
  | toolUnknown _ _ _ hstop hfind =>
    simp [step, stepToolCall, hstop, hfind]
  | toolInactive _ _ _ _ hstop hfind hact =>
    simp [step, stepToolCall, hstop, hfind, hact]
  | toolUnlisted _ _ _ _ hstop hfind hact hres =>
    simp [step, stepToolCall, hstop, hfind, hact, hres]
  | toolUnmatched _ _ _ _ _ hstop hfind hact hres hrule =>
    simp [step, stepToolCall, hstop, hfind, hact, hres, hrule]
  | toolDenyRule _ _ _ _ _ _ hstop hfind hact hres hrule heff =>
    simp [step, stepToolCall, hstop, hfind, hact, hres, hrule, heff]
  | toolMissingCap _ _ _ sess _ rule hstop hfind hact hres hrule hnd hncap =>
    have hd : decide (rule.effect = .deny) = false := decide_eq_false hnd
    have hcb : rule.requiredCaps.subsetB sess.caps = false := by
      cases hb : rule.requiredCaps.subsetB sess.caps with
      | false => rfl
      | true =>
        exact False.elim (hncap ((CapSet.subsetB_eq_true_iff _ _).mp hb))
    simp [step, stepToolCall, hstop, hfind, hact, hres, hrule, hd, hcb]
  | toolLatticeDeny _ _ _ sess resLbl rule hstop hfind hact hres hrule hnd hcap hw hnle =>
    have hd : decide (rule.effect = .deny) = false := decide_eq_false hnd
    have hcb : rule.requiredCaps.subsetB sess.caps = true :=
      (CapSet.subsetB_eq_true_iff _ _).mpr hcap
    have hlb : sess.label.ble resLbl = false := by
      cases hb : sess.label.ble resLbl with
      | false => rfl
      | true => exact False.elim (hnle ((Label.ble_eq_true_iff _ _).mp hb))
    simp [step, stepToolCall, hstop, hfind, hact, hres, hrule, hd, hcb, hw, hlb]
  | toolAllow _ _ _ sess resLbl rule hstop hfind hact hres hrule heff hcap hwok hnneed =>
    have hcb : rule.requiredCaps.subsetB sess.caps = true :=
      (CapSet.subsetB_eq_true_iff _ _).mpr hcap
    have hlat : (rule.writes && !sess.label.ble resLbl) = false := by
      cases hw : rule.writes with
      | false => rfl
      | true =>
        have hle := hwok hw
        have hlb := (Label.ble_eq_true_iff _ _).mpr hle
        simp [hlb]
    have hnb : (decide (rule.effect = .ask) ||
        ((sess.outsider || rule.outsider) && decide (rule.impact = .high))) = false := by
      cases hb : (decide (rule.effect = .ask) ||
          ((sess.outsider || rule.outsider) && decide (rule.impact = .high))) with
      | false => rfl
      | true => exact False.elim (hnneed ((needsApproval_bool_iff sess rule).mp hb))
    unfold step
    rw [hstop]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold stepToolCall
    rw [hfind]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hres, hrule]
    have hd : decide (rule.effect = .deny) = false := by rw [heff]; rfl
    rw [hd, hcb, hlat]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hnb]
    rfl
  | toolApprove _ _ sess resLbl rule hstop hfind hact hres hrule hnd hcap hwok hyneed =>
    have hd : decide (rule.effect = .deny) = false := decide_eq_false hnd
    have hcb : rule.requiredCaps.subsetB sess.caps = true :=
      (CapSet.subsetB_eq_true_iff _ _).mpr hcap
    have hlat : (rule.writes && !sess.label.ble resLbl) = false := by
      cases hw : rule.writes with
      | false => rfl
      | true =>
        have hlb := (Label.ble_eq_true_iff _ _).mpr (hwok hw)
        simp [hlb]
    have hnb : (decide (rule.effect = .ask) ||
        ((sess.outsider || rule.outsider) && decide (rule.impact = .high))) = true :=
      (needsApproval_bool_iff sess rule).mpr hyneed
    unfold step
    rw [hstop]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold stepToolCall
    rw [hfind]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hres, hrule]
    rw [hd, hcb, hlat]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hnb]
    rfl
  | toolAsk _ _ sess resLbl rule hstop hfind hact hres hrule hnd hcap hwok hyneed =>
    have hd : decide (rule.effect = .deny) = false := decide_eq_false hnd
    have hcb : rule.requiredCaps.subsetB sess.caps = true :=
      (CapSet.subsetB_eq_true_iff _ _).mpr hcap
    have hlat : (rule.writes && !sess.label.ble resLbl) = false := by
      cases hw : rule.writes with
      | false => rfl
      | true =>
        have hlb := (Label.ble_eq_true_iff _ _).mpr (hwok hw)
        simp [hlb]
    have hnb : (decide (rule.effect = .ask) ||
        ((sess.outsider || rule.outsider) && decide (rule.impact = .high))) = true :=
      (needsApproval_bool_iff sess rule).mpr hyneed
    unfold step
    rw [hstop]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold stepToolCall
    rw [hfind]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hres, hrule]
    rw [hd, hcb, hlat]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hnb]
    rfl
  | toolHumanDeny _ _ sess resLbl rule hstop hfind hact hres hrule hnd hcap hwok hyneed =>
    have hd : decide (rule.effect = .deny) = false := decide_eq_false hnd
    have hcb : rule.requiredCaps.subsetB sess.caps = true :=
      (CapSet.subsetB_eq_true_iff _ _).mpr hcap
    have hlat : (rule.writes && !sess.label.ble resLbl) = false := by
      cases hw : rule.writes with
      | false => rfl
      | true =>
        have hlb := (Label.ble_eq_true_iff _ _).mpr (hwok hw)
        simp [hlb]
    have hnb : (decide (rule.effect = .ask) ||
        ((sess.outsider || rule.outsider) && decide (rule.impact = .high))) = true :=
      (needsApproval_bool_iff sess rule).mpr hyneed
    unfold step
    rw [hstop]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold stepToolCall
    rw [hfind]
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hres, hrule]
    rw [hd, hcb, hlat]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hnb]
    rfl
  | spawnUnknown _ _ _ _ hstop hfp =>
    simp [step, stepSpawnChild, hstop, hfp]
  | spawnInactive _ _ _ _ _ hstop hfp hpact =>
    simp [step, stepSpawnChild, hstop, hfp, hpact]
  | spawnDuplicate _ _ _ _ _ _ hstop hfp hpact hfc =>
    simp [step, stepSpawnChild, hstop, hfp, hpact, hfc]
  | spawnAllow _ _ _ _ _ hstop hfp hpact hfc =>
    simp [step, stepSpawnChild, hstop, hfp, hpact, hfc]
  | returnUnknown _ _ hstop hfc =>
    simp [step, stepReturnChild, hstop, hfc]
  | returnInactive _ _ _ hstop hfc hcact =>
    simp [step, stepReturnChild, hstop, hfc, hcact]
  | returnNoParent _ _ _ hstop hfc hcact hpid =>
    simp [step, stepReturnChild, hstop, hfc, hcact, hpid]
  | returnSelfParent childId _ _ parentId hstop hfc hcact hpid hself =>
    have hs : decide (parentId = childId) = true := decide_eq_true hself
    unfold step
    rw [hstop]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold stepReturnChild
    rw [hfc]
    simp only [hcact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpid, hs]
  | returnMissingParent childId _ _ parentId hstop hfc hcact hpid hne hfp =>
    have hb : decide (parentId = childId) = false := decide_eq_false hne
    unfold step
    rw [hstop]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold stepReturnChild
    rw [hfc]
    simp only [hcact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpid, hb, hfp]
  | returnInactiveParent childId _ _ _ parentId hstop hfc hcact hpid hne hfp hpact =>
    have hb : decide (parentId = childId) = false := decide_eq_false hne
    unfold step
    rw [hstop]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold stepReturnChild
    rw [hfc]
    simp only [hcact, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hpid, hb, hfp, hpact]
  | returnAllow childId _ _ _ parentId hstop hfc hcact hpid hne hfp hpact =>
    have hb : decide (parentId = childId) = false := decide_eq_false hne
    unfold step
    rw [hstop]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold stepReturnChild
    rw [hfc]
    simp only [hcact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpid, hb, hfp, hpact]

theorem impl_iff_spec (policy : Policy) (world world' : WorldState)
    (ev : Event) (resp : HumanResponse) (v : Verdict) :
    StepSpec policy world ev resp v world' ↔ step policy world ev resp = (v, world') := by
  constructor
  · exact step_spec_det
  · intro h
    have hs := impl_eq_spec policy world ev resp
    rw [h] at hs
    exact hs

theorem run_refines_step (policy : Policy) :
    ∀ (world : WorldState) (inputs : List (Event × HumanResponse)),
      RunSpec policy world inputs (runTrace policy world inputs).1 (runTrace policy world inputs).2
  | world, [] => RunSpec.nil world
  | world, (ev, resp) :: rest => by
    unfold runTrace
    have hstep := impl_eq_spec policy world ev resp
    have hrest := run_refines_step policy (step policy world ev resp).2 rest
    exact RunSpec.cons hstep hrest

theorem run_iff_spec (policy : Policy) (world world' : WorldState)
    (inputs : List (Event × HumanResponse)) (verdicts : List Verdict) :
    RunSpec policy world inputs verdicts world' ↔ runTrace policy world inputs = (verdicts, world') := by
  constructor
  · intro h
    induction h with
    | nil _ => rfl
    | cons hstep _ ih =>
      simp [runTrace, step_spec_det hstep, ih]
  · intro h
    have hr := run_refines_step policy world inputs
    rw [h] at hr
    exact hr

theorem runTrace_length (policy : Policy) :
    ∀ (world : WorldState) (inputs : List (Event × HumanResponse)),
      (runTrace policy world inputs).1.length = inputs.length
  | _, [] => rfl
  | world, (ev, resp) :: rest => by
    unfold runTrace
    simp [runTrace_length policy (step policy world ev resp).2 rest]

/-- Abstract black-box monitor interface parameterized over arbitrary internal state. -/
structure MonitorEngine where
  State : Type
  initState : RootConfig → State
  step : Policy → State → Event → HumanResponse → Verdict × State

/-- Run an arbitrary `MonitorEngine` over a trace, returning emitted verdicts. -/
def MonitorEngine.runVerdicts (E : MonitorEngine) (policy : Policy) :
    E.State → List (Event × HumanResponse) → List Verdict
  | _, [] => []
  | st, (ev, resp) :: rest =>
    let (v, st1) := E.step policy st ev resp
    v :: E.runVerdicts policy st1 rest

/-- The verified reference monitor packaged as a `MonitorEngine`. -/
def verifiedEngine : MonitorEngine where
  State := WorldState
  initState := WorldState.init
  step := step

/-- Engine-independent ground-truth causal node for one session in the delegation tree. -/
structure CausalNode where
  parentId : Option SessionId
  label    : Label
  outsider : Bool
  caps     : CapSet
  deriving DecidableEq, Repr, Inhabited

/-- Project a runtime `SessionState` onto its causal security attributes (ignoring `active`). -/
def SessionState.toCausalNode (s : SessionState) : CausalNode :=
  { parentId := s.parentId
    label := s.label
    outsider := s.outsider
    caps := s.caps }

/-- External ground-truth causal history observer computed purely from policy and executed events. -/
structure CausalState where
  nodes : List (SessionId × CausalNode)
  deriving DecidableEq, Repr, Inhabited

namespace CausalState

/-- Initial causal observer state for `RootConfig`. -/
def init (cfg : RootConfig) : CausalState :=
  { nodes := [(cfg.rootId, {
      parentId := none
      label := cfg.label
      outsider := cfg.outsider
      caps := cfg.caps })] }

/-- Update ground-truth causal history after observing `(ev, v)`. Unexecuted events do not mutate causal history. -/
def observe (policy : Policy) (c : CausalState) (ev : Event) (v : Verdict) : CausalState :=
  if !v.didExecute then
    c
  else
    match ev with
    | .emergencyStop => c
    | .toolCall sid call =>
      match SessionMap.find c.nodes sid,
            resolveResourceLabel policy call,
            firstMatchingRule policy.rules call with
      | some node, some resLbl, some rule =>
        let updated : CausalNode := {
          node with
          label := if rule.reads then node.label.join resLbl else node.label
          outsider := node.outsider || rule.outsider
        }
        { nodes := SessionMap.upsert c.nodes sid updated }
      | _, _, _ => c
    | .spawnChild parentId childId reqCaps =>
      match SessionMap.find c.nodes parentId, SessionMap.find c.nodes childId with
      | some pnode, none =>
        let childNode : CausalNode := {
          parentId := some parentId
          label := pnode.label
          outsider := pnode.outsider
          caps := pnode.caps.inter reqCaps
        }
        { nodes := SessionMap.upsert c.nodes childId childNode }
      | _, _ => c
    | .returnChild childId =>
      match SessionMap.find c.nodes childId with
      | none => c
      | some cnode =>
        match cnode.parentId with
        | none => c
        | some parentId =>
          if decide (parentId = childId) then c
          else
            match SessionMap.find c.nodes parentId with
            | none => c
            | some pnode =>
              let merged : CausalNode := {
                pnode with
                label := pnode.label.join cnode.label
                outsider := pnode.outsider || cnode.outsider
              }
              { nodes := SessionMap.upsert c.nodes parentId merged }

end CausalState

/-- Simulation relation equating `WorldState` session projections with external `CausalState`. -/
def SimulatesCausal (world : WorldState) (causal : CausalState) : Prop :=
  ∀ sid : SessionId,
    (SessionMap.find world.sessions sid).map SessionState.toCausalNode =
      SessionMap.find causal.nodes sid

theorem init_simulates_causal (cfg : RootConfig) :
    SimulatesCausal (WorldState.init cfg) (CausalState.init cfg) := by
  intro sid
  unfold WorldState.init CausalState.init SessionMap.find
  cases h : decide (sid = cfg.rootId) <;> rfl

theorem step_preserves_causal_simulation (policy : Policy) (world : WorldState)
    (causal : CausalState) (ev : Event) (resp : HumanResponse)
    (hsim : SimulatesCausal world causal) :
    SimulatesCausal (step policy world ev resp).2
      (CausalState.observe policy causal ev (step policy world ev resp).1) := by
  have hspec := impl_eq_spec policy world ev resp
  generalize hpair : step policy world ev resp = pair at hspec
  rcases pair with ⟨v, world'⟩
  simp only [] at hspec ⊢
  cases hspec with
  | emergencyStop =>
    intro sid
    simpa [CausalState.observe, Verdict.didExecute] using hsim sid
  | stoppedDeny =>
    intro sid
    simpa [CausalState.observe, Verdict.didExecute] using hsim sid
  | toolUnknown =>
    intro sid
    simpa [CausalState.observe, Verdict.didExecute] using hsim sid
  | toolInactive =>
    intro sid
    simpa [CausalState.observe, Verdict.didExecute] using hsim sid
  | toolUnlisted =>
    intro sid
    simpa [CausalState.observe, Verdict.didExecute] using hsim sid
  | toolUnmatched =>
    intro sid
    simpa [CausalState.observe, Verdict.didExecute] using hsim sid
  | toolDenyRule =>
    intro sid
    simpa [CausalState.observe, Verdict.didExecute] using hsim sid
  | toolMissingCap =>
    intro sid
    simpa [CausalState.observe, Verdict.didExecute] using hsim sid
  | toolLatticeDeny =>
    intro sid
    simpa [CausalState.observe, Verdict.didExecute] using hsim sid
  | toolAsk =>
    intro sid
    simpa [CausalState.observe, Verdict.didExecute] using hsim sid
  | toolHumanDeny =>
    intro sid
    simpa [CausalState.observe, Verdict.didExecute] using hsim sid
  | toolAllow sid call _ sess resLbl rule _ hfind _ hres hrule _ _ _ _ =>
    intro q
    have hcfind : SessionMap.find causal.nodes sid = some sess.toCausalNode := by
      have hs := hsim sid
      rw [hfind] at hs
      exact hs.symm
    unfold CausalState.observe applyToolEffect
    simp only [Verdict.didExecute, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hcfind, hres, hrule, SessionMap.find_upsert]
    cases hq : decide (q = sid) with
    | true => rfl
    | false => exact hsim q
  | toolApprove sid call sess resLbl rule _ hfind _ hres hrule _ _ _ _ =>
    intro q
    have hcfind : SessionMap.find causal.nodes sid = some sess.toCausalNode := by
      have hs := hsim sid
      rw [hfind] at hs
      exact hs.symm
    unfold CausalState.observe applyToolEffect
    simp only [Verdict.didExecute, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hcfind, hres, hrule, SessionMap.find_upsert]
    cases hq : decide (q = sid) with
    | true => rfl
    | false => exact hsim q
  | spawnUnknown =>
    intro sid
    simpa [CausalState.observe, Verdict.didExecute] using hsim sid
  | spawnInactive =>
    intro sid
    simpa [CausalState.observe, Verdict.didExecute] using hsim sid
  | spawnDuplicate =>
    intro sid
    simpa [CausalState.observe, Verdict.didExecute] using hsim sid
    | spawnAllow parentId childId reqCaps _ parent _ hfp _ hfc =>
    intro q
    have hcp : SessionMap.find causal.nodes parentId = some parent.toCausalNode := by
      have hs := hsim parentId
      rw [hfp] at hs
      exact hs.symm
    have hcc : SessionMap.find causal.nodes childId = none := by
      have hs := hsim childId
      rw [hfc] at hs
      exact hs.symm
    unfold CausalState.observe
    simp only [Verdict.didExecute, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hcp, hcc, SessionMap.find_upsert]
    cases hq : decide (q = childId) with
    | true => rfl
    | false => exact hsim q
  | returnUnknown =>
    intro sid
    simpa [CausalState.observe, Verdict.didExecute] using hsim sid
  | returnInactive =>
    intro sid
    simpa [CausalState.observe, Verdict.didExecute] using hsim sid
  | returnNoParent =>
    intro sid
    simpa [CausalState.observe, Verdict.didExecute] using hsim sid
  | returnSelfParent =>
    intro sid
    simpa [CausalState.observe, Verdict.didExecute] using hsim sid
  | returnMissingParent =>
    intro sid
    simpa [CausalState.observe, Verdict.didExecute] using hsim sid
  | returnInactiveParent =>
    intro sid
    simpa [CausalState.observe, Verdict.didExecute] using hsim sid
  | returnAllow childId _ child parent parentId _ hfc _ hpid hne hfp _ =>
    intro q
    have hcc : SessionMap.find causal.nodes childId = some child.toCausalNode := by
      have hs := hsim childId
      rw [hfc] at hs
      exact hs.symm
    have hcp : SessionMap.find causal.nodes parentId = some parent.toCausalNode := by
      have hs := hsim parentId
      rw [hfp] at hs
      exact hs.symm
    have hcpid : child.toCausalNode.parentId = some parentId := hpid
    have hb : decide (parentId = childId) = false := decide_eq_false hne
    unfold CausalState.observe applyReturnEffect
    simp only [Verdict.didExecute, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hcc, hcpid, hb, hcp, SessionMap.find_upsert]
    cases hqp : decide (q = parentId) with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hqc : decide (q = childId) with
      | true =>
        simp only [Option.map]
        have hqeq : q = childId := of_decide_eq_true hqc
        subst hqeq
        rw [hcc]
        rfl
      | false =>
        exact hsim q

theorem causal_label_monotone_on_toolCall (policy : Policy) (c : CausalState)
    (sid : SessionId) (call : ToolCall) (v : Verdict) (node : CausalNode)
    (hfind : SessionMap.find c.nodes sid = some node) :
    ∃ node' : CausalNode,
      SessionMap.find (CausalState.observe policy c (.toolCall sid call) v).nodes sid = some node' ∧
      node.label ≤ node'.label := by
  unfold CausalState.observe
  cases hv : v.didExecute with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    exact ⟨node, hfind, Label.le_refl node.label⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfind]
    cases hres : resolveResourceLabel policy call with
    | none => exact ⟨node, hfind, Label.le_refl node.label⟩
    | some resLbl =>
      cases hrule : firstMatchingRule policy.rules call with
      | none => exact ⟨node, hfind, Label.le_refl node.label⟩
      | some rule =>
        have hself : decide (sid = sid) = true := decide_eq_true rfl
        rw [SessionMap.find_upsert, hself]
        refine ⟨_, rfl, ?_⟩
        cases hr : rule.reads with
        | false => exact Label.le_refl node.label
        | true => exact Label.le_join_left node.label resLbl

theorem returned_child_inactive (policy : Policy) (world : WorldState)
    (childId : SessionId) (resp : HumanResponse)
    (hv : (step policy world (.returnChild childId) resp).1.didExecute = true) :
    ∃ closed : SessionState,
      SessionMap.find (step policy world (.returnChild childId) resp).2.sessions childId =
        some closed ∧
      closed.active = false := by
  have hspec := impl_eq_spec policy world (.returnChild childId) resp
  generalize hpair : step policy world (.returnChild childId) resp = pair at hspec hv
  rcases pair with ⟨v, world'⟩
  simp only [] at hspec hv ⊢
  cases hspec with
  | stoppedDeny => cases hv
  | returnUnknown => cases hv
  | returnInactive => cases hv
  | returnNoParent => cases hv
  | returnSelfParent => cases hv
  | returnMissingParent => cases hv
  | returnInactiveParent => cases hv
  | returnAllow _ _ child _ parentId _ _ _ _ hne _ _ =>
    have hcp : decide (childId = parentId) = false :=
      decide_eq_false (fun h => hne h.symm)
    have hself : decide (childId = childId) = true := decide_eq_true rfl
    refine ⟨{ child with active := false }, ?_, rfl⟩
    unfold applyReturnEffect
    rw [SessionMap.find_upsert, hcp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [SessionMap.find_upsert, hself]
    rfl

end DelegatedMcpIfc
