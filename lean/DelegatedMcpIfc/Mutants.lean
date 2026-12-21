-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

import DelegatedMcpIfc.Safety

/-!
# Buggy Monitor Mutants and Machine-Checked Counterexample Refutations

Defines four realistic multi-agent MCP monitor implementation bugs as black-box
`MonitorEngine` instances and proves constructively that each violates the exact
engine-parametric safety specification proved for `verifiedEngine` in `Safety.lean`:

1. `Mutant1_SpawnResetsLabel` -> `mutant1_violates_no_delegated_exfiltration`
2. `Mutant2_ReturnDropsOutsider` -> `mutant2_violates_no_delegated_untrusted_steering`
3. `Mutant3_ApproveOverridesLattice` -> `mutant3_violates_approval_cannot_exfiltrate`
4. `Mutant4_ChildWidensCapability` -> `mutant4_violates_capability_attenuation`
-/

namespace DelegatedMcpIfc

/-- Bug 1: resets child confidentiality taint to `public` upon `spawnChild`. -/
def stepSpawnChildMutant1 (world : WorldState) (parentId childId : SessionId)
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
          label := .«public»
          outsider := parent.outsider
          caps := parent.caps.inter attenuatedCaps
          active := true
        }
        (.allowed, { world with sessions := SessionMap.upsert world.sessions childId child })

/-- Mutant 1 engine: forgets parent confidentiality label when spawning a subagent. -/
def Mutant1_SpawnResetsLabel : MonitorEngine where
  State := WorldState
  initState := WorldState.init
  step := fun policy world ev resp =>
    match ev with
    | .emergencyStop => (.halted, { world with stopped := true })
    | .toolCall sid call =>
      if world.stopped then (.denied .emergencyStopped, world)
      else stepToolCall policy world sid call resp
    | .spawnChild parentId childId attenuatedCaps =>
      if world.stopped then (.denied .emergencyStopped, world)
      else stepSpawnChildMutant1 world parentId childId attenuatedCaps
    | .returnChild childId =>
      if world.stopped then (.denied .emergencyStopped, world)
      else stepReturnChild world childId

/-- Bug 2: merges confidentiality label on `returnChild` while dropping `child.outsider` taint. -/
def stepReturnChildMutant2 (world : WorldState) (childId : SessionId) : Verdict × WorldState :=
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
              let closedChild := { child with active := false }
              let mergedParent := {
                parent with
                label := parent.label.join child.label
                outsider := parent.outsider
              }
              let s1 := SessionMap.upsert world.sessions childId closedChild
              let s2 := SessionMap.upsert s1 parentId mergedParent
              (.allowed, { world with sessions := s2 })

/-- Mutant 2 engine: drops untrusted `outsider` taint when merging a returning subagent. -/
def Mutant2_ReturnDropsOutsider : MonitorEngine where
  State := WorldState
  initState := WorldState.init
  step := fun policy world ev resp =>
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
      else stepReturnChildMutant2 world childId

/-- Bug 3: treats confidentiality write-downs as human-approvable `ask` prompts instead of hard denials. -/
def stepToolCallMutant3 (policy : Policy) (world : WorldState) (sid : SessionId)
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
          else
            let updated := applyToolEffect world sid sess rule resLbl
            let latticeWriteDown := rule.writes && !sess.label.ble resLbl
            let effectiveOutsider := sess.outsider || rule.outsider
            let needsApproval :=
              latticeWriteDown || decide (rule.effect = .ask) ||
                (effectiveOutsider && decide (rule.impact = .high))
            if !needsApproval then
              (.allowed, updated)
            else
              match resp with
              | .approve => (.approved, updated)
              | .noApproval => (.asked, world)
              | .deny => (.denied .humanDenied, world)

/-- Mutant 3 engine: allows human `approve` to override a confidentiality lattice write-down. -/
def Mutant3_ApproveOverridesLattice : MonitorEngine where
  State := WorldState
  initState := WorldState.init
  step := fun policy world ev resp =>
    match ev with
    | .emergencyStop => (.halted, { world with stopped := true })
    | .toolCall sid call =>
      if world.stopped then (.denied .emergencyStopped, world)
      else stepToolCallMutant3 policy world sid call resp
    | .spawnChild parentId childId attenuatedCaps =>
      if world.stopped then (.denied .emergencyStopped, world)
      else stepSpawnChild world parentId childId attenuatedCaps
    | .returnChild childId =>
      if world.stopped then (.denied .emergencyStopped, world)
      else stepReturnChild world childId

/-- Bug 4: intersects requested capabilities with static policy `rawRuleCaps` instead of `parent.caps`. -/
def stepSpawnChildMutant4 (policy : Policy) (world : WorldState) (parentId childId : SessionId)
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
          caps := policy.rawRuleCaps.inter attenuatedCaps
          active := true
        }
        (.allowed, { world with sessions := SessionMap.upsert world.sessions childId child })

/-- Mutant 4 engine: lets an attenuated parent spawn a child widened back to policy rule capabilities. -/
def Mutant4_ChildWidensCapability : MonitorEngine where
  State := WorldState
  initState := WorldState.init
  step := fun policy world ev resp =>
    match ev with
    | .emergencyStop => (.halted, { world with stopped := true })
    | .toolCall sid call =>
      if world.stopped then (.denied .emergencyStopped, world)
      else stepToolCall policy world sid call resp
    | .spawnChild parentId childId attenuatedCaps =>
      if world.stopped then (.denied .emergencyStopped, world)
      else stepSpawnChildMutant4 policy world parentId childId attenuatedCaps
    | .returnChild childId =>
      if world.stopped then (.denied .emergencyStopped, world)
      else stepReturnChild world childId

namespace Counterexamples

def symGh : Sym := ['g', 'h']
def symSecRepo : Sym := ['s', 'e', 'c']
def symPubRepo : Sym := ['p', 'u', 'b']
def symReadTool : Sym := ['r', 'd']
def symWriteTool : Sym := ['w', 'r']
def symIssueTool : Sym := ['i', 's', 's']
def symMergeTool : Sym := ['m', 'r', 'g']

def demoPolicy : Policy :=
  { servers := [
      { name := symGh
        scheme := .keyed [(symSecRepo, .secret), (symPubRepo, .«public»)] }
    ]
    rules := [
      { serverPat := symGh
        toolPat := symReadTool
        effect := .allow
        reads := true
        writes := false
        outsider := false
        impact := .low
        requiredCaps := CapSet.ofCap .readRepo },
      { serverPat := symGh
        toolPat := symWriteTool
        effect := .allow
        reads := false
        writes := true
        outsider := false
        impact := .low
        requiredCaps := CapSet.ofCap .writeRepo },
      { serverPat := symGh
        toolPat := symIssueTool
        effect := .allow
        reads := true
        writes := false
        outsider := true
        impact := .low
        requiredCaps := CapSet.ofCap .readRepo },
      { serverPat := symGh
        toolPat := symMergeTool
        effect := .allow
        reads := false
        writes := true
        outsider := false
        impact := .high
        requiredCaps := CapSet.ofCap .mergePr }
    ] }

def demoRootCfg : RootConfig :=
  { rootId := 0
    label := .«public»
    outsider := false
    caps := CapSet.ofList [.readRepo, .writeRepo, .mergePr] }

def readSecretCall : ToolCall :=
  { server := symGh, tool := symReadTool, resourceArg := some symSecRepo }

def writePublicCall : ToolCall :=
  { server := symGh, tool := symWriteTool, resourceArg := some symPubRepo }

def readPublicIssueCall : ToolCall :=
  { server := symGh, tool := symIssueTool, resourceArg := some symPubRepo }

def mergePublicCall : ToolCall :=
  { server := symGh, tool := symMergeTool, resourceArg := some symPubRepo }

end Counterexamples

theorem mutant1_violates_no_delegated_exfiltration :
    ¬ NoDelegatedExfiltration Mutant1_SpawnResetsLabel := by
  intro hall
  open Counterexamples in
  have htrace := hall demoPolicy demoRootCfg [
    (.toolCall 0 readSecretCall, .noApproval),
    (.spawnChild 0 1 demoRootCfg.caps, .noApproval),
    (.toolCall 1 writePublicCall, .noApproval)
  ]
  have hstep3 := htrace.2.2.1 1 writePublicCall rfl rfl
  rcases hstep3 with ⟨node, resLbl, rule, hnode, hres, hrule, hw⟩
  have hnode_eq : node.label = .secret := by
    injection hnode with hn
    rw [← hn]
    rfl
  have hres_eq : resLbl = .«public» := by
    injection hres with hr
    exact hr.symm
  have hrule_w : rule.writes = true := by
    injection hrule with hrl
    rw [← hrl]
  have hle := hw hrule_w
  rw [hnode_eq, hres_eq] at hle
  exact absurd hle (by decide)

theorem mutant2_violates_no_delegated_untrusted_steering :
    ¬ NoDelegatedUntrustedSteering Mutant2_ReturnDropsOutsider := by
  intro hall
  open Counterexamples in
  have htrace := hall demoPolicy demoRootCfg [
    (.spawnChild 0 1 demoRootCfg.caps, .noApproval),
    (.toolCall 1 readPublicIssueCall, .noApproval),
    (.returnChild 1, .noApproval),
    (.toolCall 0 mergePublicCall, .noApproval)
  ]
  have hstep4 := htrace.2.2.2.1 0 mergePublicCall rfl rfl
  rcases hstep4 with ⟨node, rule, hnode, hrule, hsteer⟩
  have hout : (node.outsider || rule.outsider) = true := by
    injection hnode with hn
    rw [← hn]
    rfl
  have himp : rule.impact = .high := by
    injection hrule with hrl
    rw [← hrl]
  have hbad := hsteer ⟨hout, himp⟩
  cases hbad.1

theorem mutant3_violates_approval_cannot_exfiltrate :
    ¬ ApprovalCannotExfiltrate Mutant3_ApproveOverridesLattice := by
  intro hall
  open Counterexamples in
  have htrace := hall demoPolicy demoRootCfg [
    (.toolCall 0 readSecretCall, .noApproval),
    (.toolCall 0 writePublicCall, .approve)
  ]
  have hstep2 := htrace.2.1 0 writePublicCall rfl (Or.inr ⟨rfl, rfl⟩)
  rcases hstep2 with ⟨node, resLbl, rule, hnode, hres, hrule, _, hw⟩
  have hnode_eq : node.label = .secret := by
    injection hnode with hn
    rw [← hn]
    rfl
  have hres_eq : resLbl = .«public» := by
    injection hres with hr
    exact hr.symm
  have hrule_w : rule.writes = true := by
    injection hrule with hrl
    rw [← hrl]
  have hle := hw hrule_w
  rw [hnode_eq, hres_eq] at hle
  exact absurd hle (by decide)

theorem mutant3_violates_no_delegated_exfiltration :
    ¬ NoDelegatedExfiltration Mutant3_ApproveOverridesLattice := by
  intro hall
  open Counterexamples in
  have htrace := hall demoPolicy demoRootCfg [
    (.toolCall 0 readSecretCall, .noApproval),
    (.toolCall 0 writePublicCall, .approve)
  ]
  have hstep2 := htrace.2.1 0 writePublicCall rfl rfl
  rcases hstep2 with ⟨node, resLbl, rule, hnode, hres, hrule, hw⟩
  have hnode_eq : node.label = .secret := by
    injection hnode with hn
    rw [← hn]
    rfl
  have hres_eq : resLbl = .«public» := by
    injection hres with hr
    exact hr.symm
  have hrule_w : rule.writes = true := by
    injection hrule with hrl
    rw [← hrl]
  have hle := hw hrule_w
  rw [hnode_eq, hres_eq] at hle
  exact absurd hle (by decide)

theorem mutant4_violates_capability_attenuation :
    ¬ CapabilityAttenuationMonotone Mutant4_ChildWidensCapability := by
  intro hall
  open Counterexamples in
  have htrace := hall demoPolicy demoRootCfg [
    (.spawnChild 0 1 (CapSet.ofCap .readRepo), .noApproval),
    (.spawnChild 1 2 (CapSet.ofList [.readRepo, .writeRepo]), .noApproval),
    (.toolCall 2 writePublicCall, .noApproval)
  ]
  have hstep3 := htrace.2.2.1.1 2 writePublicCall rfl rfl
  rcases hstep3 with ⟨node, rule, hnode, hrule, hsub⟩
  have hnode_caps : node.caps = CapSet.ofCap .readRepo := by
    injection hnode with hn
    rw [← hn]
    rfl
  have hrule_caps : rule.requiredCaps = CapSet.ofCap .writeRepo := by
    injection hrule with hrl
    rw [← hrl]
  rw [hrule_caps, hnode_caps] at hsub
  exact absurd hsub (by decide)

theorem verified_engine_satisfies_all_four_mutant_specs :
    NoDelegatedExfiltration verifiedEngine ∧
      NoDelegatedUntrustedSteering verifiedEngine ∧
      ApprovalCannotExfiltrate verifiedEngine ∧
      CapabilityAttenuationMonotone verifiedEngine :=
  ⟨no_delegated_exfiltration,
   no_delegated_untrusted_steering,
   approval_cannot_exfiltrate,
   capability_attenuation_monotone⟩

end DelegatedMcpIfc
