-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

import DelegatedMcpIfc.Lattice

/-!
# MCP Policy, Glob Specification, and Resource Label Resolution

Defines:
- `Sym`: Unicode character-list symbols (`List Char`) for constructive, choice-free kernel reduction
- `GlobSpec` vs `globMatch`: declarative inductive glob semantics and structural executable matcher,
  with machine-checked soundness and completeness (`globMatch_iff_spec`)
- `ServerLabelScheme`, `ServerSpec`, `Rule`, `Policy`, `ToolCall`
- `resolveResourceLabel` (undeclared servers and unmatched keyed resources fail closed to `none`)
- `firstMatchingRule` and `Policy.rawRuleCaps`
-/

namespace DelegatedMcpIfc

/-- Constructive symbol representation as a list of Unicode characters. -/
abbrev Sym := List Char

/-- Declarative inductive specification of glob pattern matching (`*` and `?`). -/
inductive GlobSpec : Sym → Sym → Prop where
  | nil : GlobSpec [] []
  | starSkip {ps cs : Sym} :
      GlobSpec ps cs → GlobSpec ('*' :: ps) cs
  | starStep {ps : Sym} {c : Char} {cs : Sym} :
      GlobSpec ('*' :: ps) cs → GlobSpec ('*' :: ps) (c :: cs)
  | qmark {ps : Sym} {c : Char} {cs : Sym} :
      GlobSpec ps cs → GlobSpec ('?' :: ps) (c :: cs)
  | lit {p : Char} {ps : Sym} {c : Char} {cs : Sym} :
      p = c → p ≠ '*' → p ≠ '?' → GlobSpec ps cs → GlobSpec (p :: ps) (c :: cs)

/-- Structural helper evaluating `*` followed by a continuation matcher over the input suffix. -/
def globMatchStar (globRest : Sym → Bool) : Sym → Bool
  | [] => globRest []
  | c :: cs => globRest (c :: cs) || globMatchStar globRest cs

/-- Executable structural glob matcher over `Sym` (`*` matches 0+ chars, `?` matches 1 char). -/
def globMatch : Sym → Sym → Bool
  | [], [] => true
  | [], _ :: _ => false
  | p :: ps, cs =>
    if decide (p = '*') then
      globMatchStar (globMatch ps) cs
    else if decide (p = '?') then
      match cs with
      | [] => false
      | _ :: rest => globMatch ps rest
    else
      match cs with
      | [] => false
      | c :: rest => decide (p = c) && globMatch ps rest

private theorem globMatchStar_sound (ps : Sym)
    (ih : ∀ cs : Sym, globMatch ps cs = true → GlobSpec ps cs) :
    ∀ cs : Sym, globMatchStar (globMatch ps) cs = true → GlobSpec ('*' :: ps) cs
  | [], h => GlobSpec.starSkip (ih [] h)
  | c :: cs, h => by
    unfold globMatchStar at h
    rw [Bool.or_eq_true] at h
    cases h with
    | inl hnow => exact GlobSpec.starSkip (ih (c :: cs) hnow)
    | inr hstep => exact GlobSpec.starStep (globMatchStar_sound ps ih cs hstep)

theorem globMatch_sound : ∀ (ps cs : Sym), globMatch ps cs = true → GlobSpec ps cs
  | [], [], _ => GlobSpec.nil
  | [], _ :: _, h => by cases h
  | p :: ps, cs, h => by
    unfold globMatch at h
    cases hstar : decide (p = '*') with
    | true =>
      rw [hstar] at h
      simp only [↓reduceIte] at h
      have hp : p = '*' := of_decide_eq_true hstar
      subst hp
      exact globMatchStar_sound ps (globMatch_sound ps) cs h
    | false =>
      rw [hstar] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hp_not_star : p ≠ '*' := by
        intro heq
        subst heq
        cases hstar
      cases hq : decide (p = '?') with
      | true =>
        rw [hq] at h
        simp only [↓reduceIte] at h
        have hp : p = '?' := of_decide_eq_true hq
        subst hp
        cases cs with
        | nil => cases h
        | cons c rest =>
          exact GlobSpec.qmark (globMatch_sound ps rest h)
      | false =>
        rw [hq] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hp_not_q : p ≠ '?' := by
          intro heq
          subst heq
          cases hq
        cases cs with
        | nil => cases h
        | cons c rest =>
          rw [Bool.and_eq_true] at h
          have hpc : p = c := of_decide_eq_true h.1
          exact GlobSpec.lit hpc hp_not_star hp_not_q (globMatch_sound ps rest h.2)

theorem globMatch_complete {ps cs : Sym} (h : GlobSpec ps cs) : globMatch ps cs = true := by
  induction h with
  | nil => rfl
  | @starSkip ps cs _ ih =>
    unfold globMatch
    have hs : decide ('*' = '*') = true := rfl
    rw [hs]
    simp only [↓reduceIte]
    cases cs with
    | nil => exact ih
    | cons c rest =>
      unfold globMatchStar
      rw [ih]
      rfl
  | @starStep ps c cs _ ih =>
    unfold globMatch at ih ⊢
    have hs : decide ('*' = '*') = true := rfl
    rw [hs] at ih ⊢
    simp only [↓reduceIte] at ih ⊢
    unfold globMatchStar
    rw [ih, Bool.or_true]
  | @qmark ps c cs _ ih =>
    unfold globMatch
    have hs : decide ('?' = '*') = false := rfl
    have hq : decide ('?' = '?') = true := rfl
    rw [hs, hq]
    exact ih
  | @lit p ps c cs hpc hns hnq _ ih =>
    unfold globMatch
    have hs : decide (p = '*') = false := decide_eq_false hns
    have hq : decide (p = '?') = false := decide_eq_false hnq
    rw [hs, hq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    subst hpc
    have hpp : decide (p = p) = true := decide_eq_true rfl
    rw [hpp, ih]
    rfl

theorem globMatch_iff_spec (ps cs : Sym) : globMatch ps cs = true ↔ GlobSpec ps cs :=
  ⟨globMatch_sound ps cs, globMatch_complete⟩

/-- Action impact classification: `high` actions require human approval once tainted by `outsider`. -/
inductive Impact where
  | low
  | high
  deriving DecidableEq, Repr, Inhabited

/-- Declarative policy verdict effect for matching rules. -/
inductive RuleEffect where
  | allow
  | ask
  | deny
  deriving DecidableEq, Repr, Inhabited

/-- Server resource confidentiality classification scheme (`flat` or argument-`keyed`). -/
inductive ServerLabelScheme where
  | flat (label : Label)
  | keyed (entries : List (Sym × Label))
  deriving DecidableEq, Repr, Inhabited

/-- Declared MCP server connection entry. -/
structure ServerSpec where
  name   : Sym
  scheme : ServerLabelScheme
  deriving DecidableEq, Repr, Inhabited

/-- Single MCP tool call routed through the gateway. -/
structure ToolCall where
  server      : Sym
  tool        : Sym
  resourceArg : Option Sym := none
  deriving DecidableEq, Repr, Inhabited

/-- Ordered first-match-wins MCP policy rule. -/
structure Rule where
  serverPat    : Sym
  toolPat      : Sym
  effect       : RuleEffect
  reads        : Bool := false
  writes       : Bool := false
  outsider     : Bool := false
  impact       : Impact := .low
  requiredCaps : CapSet := CapSet.empty
  deriving DecidableEq, Repr, Inhabited

/-- Complete gateway policy of declared MCP servers and ordered rules. -/
structure Policy where
  servers : List ServerSpec
  rules   : List Rule
  deriving DecidableEq, Repr, Inhabited

/-- Find the first declared server matching `name`. -/
def findServer : List ServerSpec → Sym → Option ServerSpec
  | [], _ => none
  | s :: rest, name =>
    if decide (s.name = name) then some s else findServer rest name

/-- Resolve the first matching pattern entry in a keyed resource table. -/
def resolveKeyedLabel : List (Sym × Label) → Sym → Option Label
  | [], _ => none
  | (pat, lbl) :: rest, arg =>
    if globMatch pat arg then some lbl else resolveKeyedLabel rest arg

/-- Resolve target resource confidentiality label; undeclared servers and unmatched resources fail closed (`none`). -/
def resolveResourceLabel (policy : Policy) (call : ToolCall) : Option Label :=
  match findServer policy.servers call.server with
  | none => none
  | some srv =>
    match srv.scheme with
    | .flat lbl => some lbl
    | .keyed entries =>
      match call.resourceArg with
      | none => none
      | some arg => resolveKeyedLabel entries arg

/-- Check whether `rule` matches `call` on both server pattern and tool pattern. -/
def ruleMatches (rule : Rule) (call : ToolCall) : Bool :=
  globMatch rule.serverPat call.server && globMatch rule.toolPat call.tool

/-- Return the first matching rule in `rules`, or `none` if unmatched. -/
def firstMatchingRule : List Rule → ToolCall → Option Rule
  | [], _ => none
  | r :: rest, call =>
    if ruleMatches r call then some r else firstMatchingRule rest call

/-- Union of all capabilities referenced across `rules` (used to contrast static policy caps vs dynamic parent attenuation). -/
def unionRuleCaps : List Rule → CapSet
  | [] => CapSet.empty
  | r :: rest => r.requiredCaps.union (unionRuleCaps rest)

/-- Static union of all rule capabilities declared in `policy`. -/
def Policy.rawRuleCaps (policy : Policy) : CapSet :=
  unionRuleCaps policy.rules

theorem unlisted_server_resolves_none (policy : Policy) (call : ToolCall)
    (h : findServer policy.servers call.server = none) :
    resolveResourceLabel policy call = none := by
  unfold resolveResourceLabel
  rw [h]

theorem flat_server_resolves_label (policy : Policy) (call : ToolCall) (srv : ServerSpec) (lbl : Label)
    (hsrv : findServer policy.servers call.server = some srv)
    (hscheme : srv.scheme = .flat lbl) :
    resolveResourceLabel policy call = some lbl := by
  simp [resolveResourceLabel, hsrv, hscheme]

theorem keyed_missing_arg_resolves_none (policy : Policy) (call : ToolCall)
    (srv : ServerSpec) (entries : List (Sym × Label))
    (hsrv : findServer policy.servers call.server = some srv)
    (hscheme : srv.scheme = .keyed entries)
    (harg : call.resourceArg = none) :
    resolveResourceLabel policy call = none := by
  simp [resolveResourceLabel, hsrv, hscheme, harg]

theorem firstMatchingRule_mem : ∀ (rules : List Rule) (call : ToolCall) (r : Rule),
    firstMatchingRule rules call = some r → r ∈ rules ∧ ruleMatches r call = true
  | [], _, _, h => by cases h
  | hd :: tl, call, r, h => by
    unfold firstMatchingRule at h
    cases hm : ruleMatches hd call with
    | true =>
      rw [hm] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨List.Mem.head tl, hm⟩
    | false =>
      rw [hm] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have ⟨hmem, hmatch⟩ := firstMatchingRule_mem tl call r h
      exact ⟨List.Mem.tail hd hmem, hmatch⟩

theorem rule_caps_subset_rawRuleCaps : ∀ (rules : List Rule) (r : Rule),
    r ∈ rules → CapSet.subset r.requiredCaps (unionRuleCaps rules)
  | [], _, h => by cases h
  | hd :: tl, r, h => by
    unfold unionRuleCaps
    cases h with
    | head =>
      rw [CapSet.subset_iff_hasBit]
      intro i hi
      unfold CapSet.union CapSet.hasBit
      rw [Nat.testBit_or, Bool.or_eq_true]
      exact Or.inl hi
    | tail _ hmem =>
      have ih := rule_caps_subset_rawRuleCaps tl r hmem
      rw [CapSet.subset_iff_hasBit] at ih ⊢
      intro i hi
      unfold CapSet.union CapSet.hasBit
      rw [Nat.testBit_or, Bool.or_eq_true]
      exact Or.inr (ih i hi)

end DelegatedMcpIfc
