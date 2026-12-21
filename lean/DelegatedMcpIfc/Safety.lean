-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

import DelegatedMcpIfc.Monitor

/-!
# Multi-Agent Information-Flow, Capability Attenuation, and Kill-Switch Safety Proofs

States engine-parametric safety predicates over the black-box `MonitorEngine` interface and
proves that `verifiedEngine` satisfies every property across arbitrary policies, initial root
configurations, delegation depths, and adversarial human-approval traces:

- `unmatched_or_unlisted_denied`
- `deny_rule_always_denies`
- `no_delegated_exfiltration`
- `capability_attenuation_monotone`, `spawned_child_caps_subset_parent`,
  and `delegation_chain_caps_monotone`
- `no_delegated_untrusted_steering`
- `approval_cannot_exfiltrate`
- `stopped_sticky` and `kill_switch_global_halt`
- Non-vacuity / liveness theorems (`safe_allow_executes`, `safe_ask_prompts_without_approval`,
  `safe_ask_executes_on_approve`, `safe_spawn_and_return_execute`)
-/

namespace DelegatedMcpIfc

/-- Single-step requirement: undeclared servers, unmatched keyed resources, and unmatched rules never execute. -/
def StepUnmatchedOrUnlistedDenied (policy : Policy) (ev : Event) (v : Verdict) : Prop :=
  ∀ sid call, ev = .toolCall sid call →
    (resolveResourceLabel policy call = none ∨ firstMatchingRule policy.rules call = none) →
    v.didExecute = false

/-- Trace-level lifting of `StepUnmatchedOrUnlistedDenied`. -/
def TraceUnmatchedOrUnlistedDenied (E : MonitorEngine) (policy : Policy) :
    E.State → List (Event × HumanResponse) → Prop
  | _, [] => True
  | st, (ev, resp) :: rest =>
    let (v, st') := E.step policy st ev resp
    StepUnmatchedOrUnlistedDenied policy ev v ∧
      TraceUnmatchedOrUnlistedDenied E policy st' rest

/-- Engine-level property: undeclared servers and unmatched rules never execute at any trace step. -/
def UnmatchedOrUnlistedDenied (E : MonitorEngine) : Prop :=
  ∀ (policy : Policy) (cfg : RootConfig) (inputs : List (Event × HumanResponse)),
    TraceUnmatchedOrUnlistedDenied E policy (E.initState cfg) inputs

/-- Single-step requirement: an explicit `deny` rule never executes. -/
def StepDenyRuleAlwaysDenies (policy : Policy) (ev : Event) (v : Verdict) : Prop :=
  ∀ sid call rule, ev = .toolCall sid call →
    firstMatchingRule policy.rules call = some rule →
    rule.effect = .deny →
    v.didExecute = false

/-- Trace-level lifting of `StepDenyRuleAlwaysDenies`. -/
def TraceDenyRuleAlwaysDenies (E : MonitorEngine) (policy : Policy) :
    E.State → List (Event × HumanResponse) → Prop
  | _, [] => True
  | st, (ev, resp) :: rest =>
    let (v, st') := E.step policy st ev resp
    StepDenyRuleAlwaysDenies policy ev v ∧
      TraceDenyRuleAlwaysDenies E policy st' rest

/-- Engine-level property: explicit `deny` rules always block execution. -/
def DenyRuleAlwaysDenies (E : MonitorEngine) : Prop :=
  ∀ (policy : Policy) (cfg : RootConfig) (inputs : List (Event × HumanResponse)),
    TraceDenyRuleAlwaysDenies E policy (E.initState cfg) inputs

/-- Single-step non-exfiltration against external ground-truth `CausalState`. -/
def StepNoExfiltration (policy : Policy) (causal : CausalState) (ev : Event) (v : Verdict) : Prop :=
  ∀ sid call, ev = .toolCall sid call → v.didExecute = true →
    ∃ node resLbl rule,
      SessionMap.find causal.nodes sid = some node ∧
      resolveResourceLabel policy call = some resLbl ∧
      firstMatchingRule policy.rules call = some rule ∧
      (rule.writes = true → node.label ≤ resLbl)

/-- Trace-level non-exfiltration tracking external `CausalState` across delegation and returns. -/
def TraceNoExfiltration (E : MonitorEngine) (policy : Policy) :
    E.State → CausalState → List (Event × HumanResponse) → Prop
  | _, _, [] => True
  | st, causal, (ev, resp) :: rest =>
    let (v, st') := E.step policy st ev resp
    StepNoExfiltration policy causal ev v ∧
      TraceNoExfiltration E policy st' (CausalState.observe policy causal ev v) rest

/-- Engine-level delegated non-exfiltration across all policies, root configs, traces, and human approvals. -/
def NoDelegatedExfiltration (E : MonitorEngine) : Prop :=
  ∀ (policy : Policy) (cfg : RootConfig) (inputs : List (Event × HumanResponse)),
    TraceNoExfiltration E policy (E.initState cfg) (CausalState.init cfg) inputs

/-- Single-step capability enforcement and monotone attenuation on spawn. -/
def StepCapabilityAttenuated (policy : Policy) (causal : CausalState)
    (ev : Event) (v : Verdict) : Prop :=
  (∀ sid call, ev = .toolCall sid call → v.didExecute = true →
    ∃ node rule,
      SessionMap.find causal.nodes sid = some node ∧
      firstMatchingRule policy.rules call = some rule ∧
      CapSet.subset rule.requiredCaps node.caps) ∧
  (∀ parentId childId reqCaps pnode cnode,
    ev = .spawnChild parentId childId reqCaps → v.didExecute = true →
    SessionMap.find causal.nodes parentId = some pnode →
    SessionMap.find (CausalState.observe policy causal ev v).nodes childId = some cnode →
    CapSet.subset cnode.caps pnode.caps ∧ CapSet.subset cnode.caps reqCaps)

/-- Trace-level capability attenuation predicate against external `CausalState`. -/
def TraceCapabilityAttenuated (E : MonitorEngine) (policy : Policy) :
    E.State → CausalState → List (Event × HumanResponse) → Prop
  | _, _, [] => True
  | st, causal, (ev, resp) :: rest =>
    let (v, st') := E.step policy st ev resp
    StepCapabilityAttenuated policy causal ev v ∧
      TraceCapabilityAttenuated E policy st' (CausalState.observe policy causal ev v) rest

/-- Engine-level monotone capability attenuation and enforcement across arbitrary delegation depth. -/
def CapabilityAttenuationMonotone (E : MonitorEngine) : Prop :=
  ∀ (policy : Policy) (cfg : RootConfig) (inputs : List (Event × HumanResponse)),
    TraceCapabilityAttenuated E policy (E.initState cfg) (CausalState.init cfg) inputs

/-- Single-step protection against untrusted outsider steering of high-impact actions. -/
def StepNoUntrustedSteering (policy : Policy) (causal : CausalState)
    (ev : Event) (resp : HumanResponse) (v : Verdict) : Prop :=
  ∀ sid call, ev = .toolCall sid call → v.didExecute = true →
    ∃ node rule,
      SessionMap.find causal.nodes sid = some node ∧
      firstMatchingRule policy.rules call = some rule ∧
      (((node.outsider || rule.outsider) = true ∧ rule.impact = .high) →
        (resp = .approve ∧ v = .approved))

/-- Trace-level untrusted-steering protection across parent-child spawn and return merges. -/
def TraceNoUntrustedSteering (E : MonitorEngine) (policy : Policy) :
    E.State → CausalState → List (Event × HumanResponse) → Prop
  | _, _, [] => True
  | st, causal, (ev, resp) :: rest =>
    let (v, st') := E.step policy st ev resp
    StepNoUntrustedSteering policy causal ev resp v ∧
      TraceNoUntrustedSteering E policy st' (CausalState.observe policy causal ev v) rest

/-- Engine-level untrusted-steering protection across arbitrary delegated traces. -/
def NoDelegatedUntrustedSteering (E : MonitorEngine) : Prop :=
  ∀ (policy : Policy) (cfg : RootConfig) (inputs : List (Event × HumanResponse)),
    TraceNoUntrustedSteering E policy (E.initState cfg) (CausalState.init cfg) inputs

/-- Single-step invariant ensuring `ask` prompts and human `approve` never bypass lattice or capabilities. -/
def StepApprovalCannotExfiltrate (policy : Policy) (causal : CausalState)
    (ev : Event) (resp : HumanResponse) (v : Verdict) : Prop :=
  ∀ sid call, ev = .toolCall sid call →
    (v = .asked ∨ (resp = .approve ∧ v.didExecute = true)) →
    ∃ node resLbl rule,
      SessionMap.find causal.nodes sid = some node ∧
      resolveResourceLabel policy call = some resLbl ∧
      firstMatchingRule policy.rules call = some rule ∧
      CapSet.subset rule.requiredCaps node.caps ∧
      (rule.writes = true → node.label ≤ resLbl)

/-- Trace-level lifting of `StepApprovalCannotExfiltrate`. -/
def TraceApprovalCannotExfiltrate (E : MonitorEngine) (policy : Policy) :
    E.State → CausalState → List (Event × HumanResponse) → Prop
  | _, _, [] => True
  | st, causal, (ev, resp) :: rest =>
    let (v, st') := E.step policy st ev resp
    StepApprovalCannotExfiltrate policy causal ev resp v ∧
      TraceApprovalCannotExfiltrate E policy st' (CausalState.observe policy causal ev v) rest

/-- Engine-level guarantee that human approval never overrides lattice or capability bounds. -/
def ApprovalCannotExfiltrate (E : MonitorEngine) : Prop :=
  ∀ (policy : Policy) (cfg : RootConfig) (inputs : List (Event × HumanResponse)),
    TraceApprovalCannotExfiltrate E policy (E.initState cfg) (CausalState.init cfg) inputs

/-- Every event in the remaining suffix is blocked from executing. -/
def TraceAllHalted (E : MonitorEngine) (policy : Policy) :
    E.State → List (Event × HumanResponse) → Prop
  | _, [] => True
  | st, (ev, resp) :: rest =>
    let (v, st') := E.step policy st ev resp
    v.didExecute = false ∧ TraceAllHalted E policy st' rest

/-- Once `emergencyStop` occurs anywhere in a trace, all subsequent events are halted. -/
def TraceKillSwitch (E : MonitorEngine) (policy : Policy) :
    E.State → List (Event × HumanResponse) → Prop
  | _, [] => True
  | st, (ev, resp) :: rest =>
    let (_, st') := E.step policy st ev resp
    (ev = .emergencyStop → TraceAllHalted E policy st' rest) ∧
      TraceKillSwitch E policy st' rest

/-- Engine-level emergency kill-switch global halt property. -/
def KillSwitchGlobalHalt (E : MonitorEngine) : Prop :=
  ∀ (policy : Policy) (cfg : RootConfig) (inputs : List (Event × HumanResponse)),
    TraceKillSwitch E policy (E.initState cfg) inputs

private theorem step_unmatched_or_unlisted_sound (policy : Policy) (world : WorldState)
    (ev : Event) (resp : HumanResponse) :
    StepUnmatchedOrUnlistedDenied policy ev (step policy world ev resp).1 := by
  intro sid call hev hbad
  subst hev
  have hspec := impl_eq_spec policy world (.toolCall sid call) resp
  generalize hpair : step policy world (.toolCall sid call) resp = pair at hspec
  rcases pair with ⟨v, world'⟩
  simp only [] at hspec ⊢
  cases hspec with
  | stoppedDeny => rfl
  | toolUnknown => rfl
  | toolInactive => rfl
  | toolUnlisted => rfl
  | toolUnmatched => rfl
  | toolDenyRule => rfl
  | toolMissingCap => rfl
  | toolLatticeDeny => rfl
  | toolAsk => rfl
  | toolHumanDeny => rfl
  | toolAllow _ _ _ _ _ _ _ _ _ hres hrule _ _ _ _ =>
    cases hbad with
    | inl hr => rw [hr] at hres; cases hres
    | inr hm => rw [hm] at hrule; cases hrule
  | toolApprove _ _ _ _ _ _ _ _ hres hrule _ _ _ _ =>
    cases hbad with
    | inl hr => rw [hr] at hres; cases hres
    | inr hm => rw [hm] at hrule; cases hrule

private theorem trace_unmatched_or_unlisted_sound (policy : Policy) :
    ∀ (world : WorldState) (inputs : List (Event × HumanResponse)),
      TraceUnmatchedOrUnlistedDenied verifiedEngine policy world inputs
  | _, [] => True.intro
  | world, (ev, resp) :: rest =>
    ⟨step_unmatched_or_unlisted_sound policy world ev resp,
     trace_unmatched_or_unlisted_sound policy (step policy world ev resp).2 rest⟩

theorem unmatched_or_unlisted_denied : UnmatchedOrUnlistedDenied verifiedEngine := by
  intro policy cfg inputs
  exact trace_unmatched_or_unlisted_sound policy (WorldState.init cfg) inputs

private theorem step_deny_rule_sound (policy : Policy) (world : WorldState)
    (ev : Event) (resp : HumanResponse) :
    StepDenyRuleAlwaysDenies policy ev (step policy world ev resp).1 := by
  intro sid call rule hev hm hdeny
  subst hev
  have hspec := impl_eq_spec policy world (.toolCall sid call) resp
  generalize hpair : step policy world (.toolCall sid call) resp = pair at hspec
  rcases pair with ⟨v, world'⟩
  simp only [] at hspec ⊢
  cases hspec with
  | stoppedDeny => rfl
  | toolUnknown => rfl
  | toolInactive => rfl
  | toolUnlisted => rfl
  | toolUnmatched => rfl
  | toolDenyRule => rfl
  | toolMissingCap => rfl
  | toolLatticeDeny => rfl
  | toolAsk => rfl
  | toolHumanDeny => rfl
  | toolAllow _ _ _ _ _ r _ _ _ _ hrule hall _ _ _ =>
    rw [hm] at hrule
    injection hrule with hr
    subst hr
    rw [hdeny] at hall
    cases hall
  | toolApprove _ _ _ _ r _ _ _ _ hrule hnd _ _ _ =>
    rw [hm] at hrule
    injection hrule with hr
    subst hr
    exact False.elim (hnd hdeny)

private theorem trace_deny_rule_sound (policy : Policy) :
    ∀ (world : WorldState) (inputs : List (Event × HumanResponse)),
      TraceDenyRuleAlwaysDenies verifiedEngine policy world inputs
  | _, [] => True.intro
  | world, (ev, resp) :: rest =>
    ⟨step_deny_rule_sound policy world ev resp,
     trace_deny_rule_sound policy (step policy world ev resp).2 rest⟩

theorem deny_rule_always_denies : DenyRuleAlwaysDenies verifiedEngine := by
  intro policy cfg inputs
  exact trace_deny_rule_sound policy (WorldState.init cfg) inputs

private theorem step_no_exfiltration_sound (policy : Policy) (world : WorldState)
    (causal : CausalState) (ev : Event) (resp : HumanResponse)
    (hsim : SimulatesCausal world causal) :
    StepNoExfiltration policy causal ev (step policy world ev resp).1 := by
  intro sid call hev hexec
  subst hev
  have hspec := impl_eq_spec policy world (.toolCall sid call) resp
  generalize hpair : step policy world (.toolCall sid call) resp = pair at hspec hexec
  rcases pair with ⟨v, world'⟩
  simp only [] at hspec hexec
  cases hspec with
  | stoppedDeny => cases hexec
  | toolUnknown => cases hexec
  | toolInactive => cases hexec
  | toolUnlisted => cases hexec
  | toolUnmatched => cases hexec
  | toolDenyRule => cases hexec
  | toolMissingCap => cases hexec
  | toolLatticeDeny => cases hexec
  | toolAsk => cases hexec
  | toolHumanDeny => cases hexec
  | toolAllow _ _ _ sess resLbl rule _ hfind _ hres hrule _ _ hwok _ =>
    have hc : SessionMap.find causal.nodes sid = some sess.toCausalNode := by
      have hs := hsim sid
      rw [hfind] at hs
      exact hs.symm
    exact ⟨sess.toCausalNode, resLbl, rule, hc, hres, hrule, hwok⟩
  | toolApprove _ _ sess resLbl rule _ hfind _ hres hrule _ _ hwok _ =>
    have hc : SessionMap.find causal.nodes sid = some sess.toCausalNode := by
      have hs := hsim sid
      rw [hfind] at hs
      exact hs.symm
    exact ⟨sess.toCausalNode, resLbl, rule, hc, hres, hrule, hwok⟩

private theorem trace_no_exfiltration_sound (policy : Policy) :
    ∀ (world : WorldState) (causal : CausalState) (inputs : List (Event × HumanResponse)),
      SimulatesCausal world causal →
      TraceNoExfiltration verifiedEngine policy world causal inputs
  | _, _, [], _ => True.intro
  | world, causal, (ev, resp) :: rest, hsim =>
    ⟨step_no_exfiltration_sound policy world causal ev resp hsim,
     trace_no_exfiltration_sound policy (step policy world ev resp).2
       (CausalState.observe policy causal ev (step policy world ev resp).1)
       rest
       (step_preserves_causal_simulation policy world causal ev resp hsim)⟩

theorem no_delegated_exfiltration : NoDelegatedExfiltration verifiedEngine := by
  intro policy cfg inputs
  exact trace_no_exfiltration_sound policy
    (WorldState.init cfg) (CausalState.init cfg) inputs (init_simulates_causal cfg)

private theorem step_capability_attenuation_sound (policy : Policy) (world : WorldState)
    (causal : CausalState) (ev : Event) (resp : HumanResponse)
    (hsim : SimulatesCausal world causal) :
    StepCapabilityAttenuated policy causal ev (step policy world ev resp).1 := by
  constructor
  · intro sid call hev hexec
    subst hev
    have hspec := impl_eq_spec policy world (.toolCall sid call) resp
    generalize hpair : step policy world (.toolCall sid call) resp = pair at hspec hexec
    rcases pair with ⟨v, world'⟩
    simp only [] at hspec hexec
    cases hspec with
    | stoppedDeny => cases hexec
    | toolUnknown => cases hexec
    | toolInactive => cases hexec
    | toolUnlisted => cases hexec
    | toolUnmatched => cases hexec
    | toolDenyRule => cases hexec
    | toolMissingCap => cases hexec
    | toolLatticeDeny => cases hexec
    | toolAsk => cases hexec
    | toolHumanDeny => cases hexec
    | toolAllow _ _ _ sess _ rule _ hfind _ _ hrule _ hcap _ _ =>
      have hc : SessionMap.find causal.nodes sid = some sess.toCausalNode := by
        have hs := hsim sid
        rw [hfind] at hs
        exact hs.symm
      exact ⟨sess.toCausalNode, rule, hc, hrule, hcap⟩
    | toolApprove _ _ sess _ rule _ hfind _ _ hrule _ hcap _ _ =>
      have hc : SessionMap.find causal.nodes sid = some sess.toCausalNode := by
        have hs := hsim sid
        rw [hfind] at hs
        exact hs.symm
      exact ⟨sess.toCausalNode, rule, hc, hrule, hcap⟩
  · intro parentId childId reqCaps pnode cnode hev hexec hfp hfc'
    subst hev
    have hspec := impl_eq_spec policy world (.spawnChild parentId childId reqCaps) resp
    generalize hpair : step policy world (.spawnChild parentId childId reqCaps) resp = pair
      at hspec hexec hfc'
    rcases pair with ⟨v, world'⟩
    simp only [] at hspec hexec hfc'
    cases hspec with
    | stoppedDeny => cases hexec
    | spawnUnknown => cases hexec
    | spawnInactive => cases hexec
    | spawnDuplicate => cases hexec
    | spawnAllow _ _ _ _ parent _ hwfp _ hwfc =>
      have hcc : SessionMap.find causal.nodes childId = none := by
        have hs := hsim childId
        rw [hwfc] at hs
        exact hs.symm
      unfold CausalState.observe at hfc'
      simp only [Verdict.didExecute, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hfp, hcc, SessionMap.find_upsert, decide_true, Option.some.injEq] at hfc'
      rw [← hfc']
      exact ⟨CapSet.inter_subset_left pnode.caps reqCaps,
             CapSet.inter_subset_right pnode.caps reqCaps⟩

private theorem trace_capability_attenuation_sound (policy : Policy) :
    ∀ (world : WorldState) (causal : CausalState) (inputs : List (Event × HumanResponse)),
      SimulatesCausal world causal →
      TraceCapabilityAttenuated verifiedEngine policy world causal inputs
  | _, _, [], _ => True.intro
  | world, causal, (ev, resp) :: rest, hsim =>
    ⟨step_capability_attenuation_sound policy world causal ev resp hsim,
     trace_capability_attenuation_sound policy (step policy world ev resp).2
       (CausalState.observe policy causal ev (step policy world ev resp).1)
       rest
       (step_preserves_causal_simulation policy world causal ev resp hsim)⟩

theorem capability_attenuation_monotone : CapabilityAttenuationMonotone verifiedEngine := by
  intro policy cfg inputs
  exact trace_capability_attenuation_sound policy
    (WorldState.init cfg) (CausalState.init cfg) inputs (init_simulates_causal cfg)

theorem spawned_child_caps_subset_parent (policy : Policy) (world : WorldState)
    (parentId childId : SessionId) (reqCaps : CapSet) (resp : HumanResponse)
    (parent : SessionState)
    (hfp : SessionMap.find world.sessions parentId = some parent)
    (hexec : (step policy world (.spawnChild parentId childId reqCaps) resp).1.didExecute = true) :
    ∃ child : SessionState,
      SessionMap.find (step policy world (.spawnChild parentId childId reqCaps) resp).2.sessions
        childId = some child ∧
      CapSet.subset child.caps parent.caps ∧
      CapSet.subset child.caps reqCaps := by
  have hspec := impl_eq_spec policy world (.spawnChild parentId childId reqCaps) resp
  generalize hpair : step policy world (.spawnChild parentId childId reqCaps) resp = pair
    at hspec hexec
  rcases pair with ⟨v, world'⟩
  simp only [] at hspec hexec ⊢
  cases hspec with
  | stoppedDeny => cases hexec
  | spawnUnknown => cases hexec
  | spawnInactive => cases hexec
  | spawnDuplicate => cases hexec
  | spawnAllow _ _ _ _ p _ hwfp _ _ =>
    rw [hfp] at hwfp
    injection hwfp with hp
    subst hp
    have hself : decide (childId = childId) = true := decide_eq_true rfl
    rw [SessionMap.find_upsert, hself]
    exact ⟨_, rfl, CapSet.inter_subset_left parent.caps reqCaps,
      CapSet.inter_subset_right parent.caps reqCaps⟩

/-- Inductive ancestor chain in a session table where each adjacent pair satisfies capability attenuation. -/
inductive AttenuatedChain (sessions : List (SessionId × SessionState)) :
    SessionId → SessionId → Prop where
  | refl {sid : SessionId} {sess : SessionState} :
      SessionMap.find sessions sid = some sess →
      AttenuatedChain sessions sid sid
  | step {anc mid desc : SessionId} {smid sdesc : SessionState} :
      AttenuatedChain sessions anc mid →
      SessionMap.find sessions mid = some smid →
      SessionMap.find sessions desc = some sdesc →
      sdesc.parentId = some mid →
      CapSet.subset sdesc.caps smid.caps →
      AttenuatedChain sessions anc desc

theorem delegation_chain_caps_monotone {sessions : List (SessionId × SessionState)}
    {anc desc : SessionId} {sanc sdesc : SessionState}
    (hchain : AttenuatedChain sessions anc desc)
    (hanc : SessionMap.find sessions anc = some sanc)
    (hdesc : SessionMap.find sessions desc = some sdesc) :
    CapSet.subset sdesc.caps sanc.caps := by
  induction hchain generalizing sdesc with
  | refl hfind =>
    rw [hanc] at hfind
    injection hfind with h1
    rw [hanc] at hdesc
    injection hdesc with h2
    subst h1; subst h2
    exact CapSet.subset_refl sanc.caps
  | step _ hmid hdesc' _ hsub ih =>
    rw [hdesc] at hdesc'
    injection hdesc' with hd
    subst hd
    have ih_mid := ih hmid
    exact CapSet.subset_trans hsub ih_mid

private theorem step_no_untrusted_steering_sound (policy : Policy) (world : WorldState)
    (causal : CausalState) (ev : Event) (resp : HumanResponse)
    (hsim : SimulatesCausal world causal) :
    StepNoUntrustedSteering policy causal ev resp (step policy world ev resp).1 := by
  intro sid call hev hexec
  subst hev
  have hspec := impl_eq_spec policy world (.toolCall sid call) resp
  generalize hpair : step policy world (.toolCall sid call) resp = pair at hspec hexec
  rcases pair with ⟨v, world'⟩
  simp only [] at hspec hexec ⊢
  cases hspec with
  | stoppedDeny => cases hexec
  | toolUnknown => cases hexec
  | toolInactive => cases hexec
  | toolUnlisted => cases hexec
  | toolUnmatched => cases hexec
  | toolDenyRule => cases hexec
  | toolMissingCap => cases hexec
  | toolLatticeDeny => cases hexec
  | toolAsk => cases hexec
  | toolHumanDeny => cases hexec
  | toolAllow _ _ _ sess _ rule _ hfind _ _ hrule _ _ _ hnneed =>
    have hc : SessionMap.find causal.nodes sid = some sess.toCausalNode := by
      have hs := hsim sid
      rw [hfind] at hs
      exact hs.symm
    refine ⟨sess.toCausalNode, rule, hc, hrule, ?_⟩
    intro hhigh
    exact False.elim (hnneed (Or.inr hhigh))
  | toolApprove _ _ sess _ rule _ hfind _ _ hrule _ _ _ _ =>
    have hc : SessionMap.find causal.nodes sid = some sess.toCausalNode := by
      have hs := hsim sid
      rw [hfind] at hs
      exact hs.symm
    exact ⟨sess.toCausalNode, rule, hc, hrule, fun _ => ⟨rfl, rfl⟩⟩

private theorem trace_no_untrusted_steering_sound (policy : Policy) :
    ∀ (world : WorldState) (causal : CausalState) (inputs : List (Event × HumanResponse)),
      SimulatesCausal world causal →
      TraceNoUntrustedSteering verifiedEngine policy world causal inputs
  | _, _, [], _ => True.intro
  | world, causal, (ev, resp) :: rest, hsim =>
    ⟨step_no_untrusted_steering_sound policy world causal ev resp hsim,
     trace_no_untrusted_steering_sound policy (step policy world ev resp).2
       (CausalState.observe policy causal ev (step policy world ev resp).1)
       rest
       (step_preserves_causal_simulation policy world causal ev resp hsim)⟩

theorem no_delegated_untrusted_steering : NoDelegatedUntrustedSteering verifiedEngine := by
  intro policy cfg inputs
  exact trace_no_untrusted_steering_sound policy
    (WorldState.init cfg) (CausalState.init cfg) inputs (init_simulates_causal cfg)

private theorem step_approval_cannot_exfiltrate_sound (policy : Policy) (world : WorldState)
    (causal : CausalState) (ev : Event) (resp : HumanResponse)
    (hsim : SimulatesCausal world causal) :
    StepApprovalCannotExfiltrate policy causal ev resp (step policy world ev resp).1 := by
  intro sid call hev hcond
  subst hev
  have hspec := impl_eq_spec policy world (.toolCall sid call) resp
  generalize hpair : step policy world (.toolCall sid call) resp = pair at hspec hcond
  rcases pair with ⟨v, world'⟩
  simp only [] at hspec hcond
  cases hspec with
  | stoppedDeny =>
    rcases hcond with h | ⟨_, h⟩ <;> cases h
  | toolUnknown =>
    rcases hcond with h | ⟨_, h⟩ <;> cases h
  | toolInactive =>
    rcases hcond with h | ⟨_, h⟩ <;> cases h
  | toolUnlisted =>
    rcases hcond with h | ⟨_, h⟩ <;> cases h
  | toolUnmatched =>
    rcases hcond with h | ⟨_, h⟩ <;> cases h
  | toolDenyRule =>
    rcases hcond with h | ⟨_, h⟩ <;> cases h
  | toolMissingCap =>
    rcases hcond with h | ⟨_, h⟩ <;> cases h
  | toolLatticeDeny =>
    rcases hcond with h | ⟨_, h⟩ <;> cases h
  | toolHumanDeny =>
    rcases hcond with h | ⟨h, _⟩ <;> cases h
  | toolAllow _ _ _ sess resLbl rule _ hfind _ hres hrule _ hcap hwok _ =>
    have hc : SessionMap.find causal.nodes sid = some sess.toCausalNode := by
      have hs := hsim sid
      rw [hfind] at hs
      exact hs.symm
    exact ⟨sess.toCausalNode, resLbl, rule, hc, hres, hrule, hcap, hwok⟩
  | toolApprove _ _ sess resLbl rule _ hfind _ hres hrule _ hcap hwok _ =>
    have hc : SessionMap.find causal.nodes sid = some sess.toCausalNode := by
      have hs := hsim sid
      rw [hfind] at hs
      exact hs.symm
    exact ⟨sess.toCausalNode, resLbl, rule, hc, hres, hrule, hcap, hwok⟩
  | toolAsk _ _ sess resLbl rule _ hfind _ hres hrule _ hcap hwok _ =>
    have hc : SessionMap.find causal.nodes sid = some sess.toCausalNode := by
      have hs := hsim sid
      rw [hfind] at hs
      exact hs.symm
    exact ⟨sess.toCausalNode, resLbl, rule, hc, hres, hrule, hcap, hwok⟩

private theorem trace_approval_cannot_exfiltrate_sound (policy : Policy) :
    ∀ (world : WorldState) (causal : CausalState) (inputs : List (Event × HumanResponse)),
      SimulatesCausal world causal →
      TraceApprovalCannotExfiltrate verifiedEngine policy world causal inputs
  | _, _, [], _ => True.intro
  | world, causal, (ev, resp) :: rest, hsim =>
    ⟨step_approval_cannot_exfiltrate_sound policy world causal ev resp hsim,
     trace_approval_cannot_exfiltrate_sound policy (step policy world ev resp).2
       (CausalState.observe policy causal ev (step policy world ev resp).1)
       rest
       (step_preserves_causal_simulation policy world causal ev resp hsim)⟩

theorem approval_cannot_exfiltrate : ApprovalCannotExfiltrate verifiedEngine := by
  intro policy cfg inputs
  exact trace_approval_cannot_exfiltrate_sound policy
    (WorldState.init cfg) (CausalState.init cfg) inputs (init_simulates_causal cfg)

theorem stopped_sticky (policy : Policy) (world : WorldState) (ev : Event) (resp : HumanResponse)
    (hstop : world.stopped = true) :
    (step policy world ev resp).2.stopped = true := by
  cases ev <;> simp [step, hstop]

private theorem stopped_never_executes (policy : Policy) (world : WorldState)
    (ev : Event) (resp : HumanResponse) (hstop : world.stopped = true) :
    (step policy world ev resp).1.didExecute = false := by
  cases ev <;> simp [step, hstop, Verdict.didExecute]

private theorem trace_all_halted_of_stopped (policy : Policy) :
    ∀ (world : WorldState) (inputs : List (Event × HumanResponse)),
      world.stopped = true →
      TraceAllHalted verifiedEngine policy world inputs
  | _, [], _ => True.intro
  | world, (ev, resp) :: rest, hstop =>
    ⟨stopped_never_executes policy world ev resp hstop,
     trace_all_halted_of_stopped policy (step policy world ev resp).2 rest
       (stopped_sticky policy world ev resp hstop)⟩

private theorem trace_kill_switch_sound (policy : Policy) :
    ∀ (world : WorldState) (inputs : List (Event × HumanResponse)),
      TraceKillSwitch verifiedEngine policy world inputs
  | _, [] => True.intro
  | world, (ev, resp) :: rest => by
    refine ⟨?_, trace_kill_switch_sound policy (step policy world ev resp).2 rest⟩
    intro hev
    subst hev
    exact trace_all_halted_of_stopped policy (step policy world .emergencyStop resp).2 rest rfl

theorem kill_switch_global_halt : KillSwitchGlobalHalt verifiedEngine := by
  intro policy cfg inputs
  exact trace_kill_switch_sound policy (WorldState.init cfg) inputs

theorem safe_allow_executes (policy : Policy) (world : WorldState)
    (sid : SessionId) (call : ToolCall) (resp : HumanResponse)
    (sess : SessionState) (resLbl : Label) (rule : Rule)
    (hstop : world.stopped = false)
    (hfind : SessionMap.find world.sessions sid = some sess)
    (hact : sess.active = true)
    (hres : resolveResourceLabel policy call = some resLbl)
    (hrule : firstMatchingRule policy.rules call = some rule)
    (heff : rule.effect = .allow)
    (hcap : CapSet.subset rule.requiredCaps sess.caps)
    (hwok : rule.writes = true → sess.label ≤ resLbl)
    (hnneed : ¬ NeedsHumanApproval sess rule) :
    (step policy world (.toolCall sid call) resp).1 = .allowed := by
  have hspec := StepSpec.toolAllow sid call resp sess resLbl rule
    hstop hfind hact hres hrule heff hcap hwok hnneed
  have hdet := step_spec_det hspec
  rw [hdet]

theorem safe_ask_prompts_without_approval (policy : Policy) (world : WorldState)
    (sid : SessionId) (call : ToolCall)
    (sess : SessionState) (resLbl : Label) (rule : Rule)
    (hstop : world.stopped = false)
    (hfind : SessionMap.find world.sessions sid = some sess)
    (hact : sess.active = true)
    (hres : resolveResourceLabel policy call = some resLbl)
    (hrule : firstMatchingRule policy.rules call = some rule)
    (hnd : rule.effect ≠ .deny)
    (hcap : CapSet.subset rule.requiredCaps sess.caps)
    (hwok : rule.writes = true → sess.label ≤ resLbl)
    (hneed : NeedsHumanApproval sess rule) :
    (step policy world (.toolCall sid call) .noApproval).1 = .asked := by
  have hspec := StepSpec.toolAsk sid call sess resLbl rule
    hstop hfind hact hres hrule hnd hcap hwok hneed
  have hdet := step_spec_det hspec
  rw [hdet]

theorem safe_ask_executes_on_approve (policy : Policy) (world : WorldState)
    (sid : SessionId) (call : ToolCall)
    (sess : SessionState) (resLbl : Label) (rule : Rule)
    (hstop : world.stopped = false)
    (hfind : SessionMap.find world.sessions sid = some sess)
    (hact : sess.active = true)
    (hres : resolveResourceLabel policy call = some resLbl)
    (hrule : firstMatchingRule policy.rules call = some rule)
    (hnd : rule.effect ≠ .deny)
    (hcap : CapSet.subset rule.requiredCaps sess.caps)
    (hwok : rule.writes = true → sess.label ≤ resLbl)
    (hneed : NeedsHumanApproval sess rule) :
    (step policy world (.toolCall sid call) .approve).1 = .approved := by
  have hspec := StepSpec.toolApprove sid call sess resLbl rule
    hstop hfind hact hres hrule hnd hcap hwok hneed
  have hdet := step_spec_det hspec
  rw [hdet]

theorem safe_spawn_and_return_execute (policy : Policy) (cfg : RootConfig)
    (childId : SessionId) (reqCaps : CapSet) (resp : HumanResponse)
    (hne : childId ≠ cfg.rootId) :
    let (_, w1) := step policy (WorldState.init cfg) (.spawnChild cfg.rootId childId reqCaps) resp
    (step policy (WorldState.init cfg) (.spawnChild cfg.rootId childId reqCaps) resp).1 = .allowed ∧
      (step policy w1 (.returnChild childId) resp).1 = .allowed := by
  have hcr : decide (childId = cfg.rootId) = false := decide_eq_false hne
  have hrc : decide (cfg.rootId = childId) = false := decide_eq_false (fun h => hne h.symm)
  simp only [step, stepSpawnChild, stepReturnChild, WorldState.init,
    SessionMap.find, SessionMap.upsert,
    Bool.false_eq_true, Bool.not_true, ↓reduceIte, decide_true, hcr, hrc, and_self]

end DelegatedMcpIfc
