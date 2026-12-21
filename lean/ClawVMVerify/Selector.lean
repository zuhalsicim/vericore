-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

/-
  ClawVM Phase-2 Representation Selector Formalization (Lean 4.36.0, constructive core).
  Models clawvm_runtime/selector.py:196-237, proving:
    1. Global pre-sorting of (page, tier) transitions discards feasible upgrades when a
       higher tier has smaller marginal token cost than an earlier tier.
    2. Frontier-step greedy upgrading never violates the token budget and always reaches
       the feasible higher tier in the counterexample instance.
-/

namespace ClawVMVerify

inductive RepLevel where
  | none
  | pointer
  | structured
  | compressed
  | full
  deriving DecidableEq, Repr

def RepLevel.rank : RepLevel -> Nat
  | .none => 0
  | .pointer => 1
  | .structured => 2
  | .compressed => 3
  | .full => 4

def RepLevel.next : RepLevel -> Option RepLevel
  | .none => Option.some .pointer
  | .pointer => Option.some .structured
  | .structured => Option.some .compressed
  | .compressed => Option.some .full
  | .full => Option.none

structure PageCost where
  tokensPointer : Nat
  tokensStructured : Nat
  tokensCompressed : Nat
  tokensFull : Nat
  utility : Nat
  deriving DecidableEq, Repr

def PageCost.cost (p : PageCost) : RepLevel -> Nat
  | .none => 0
  | .pointer => p.tokensPointer
  | .structured => p.tokensStructured
  | .compressed => p.tokensCompressed
  | .full => p.tokensFull

/-- Candidate transition (targetRep, deltaTokens). -/
structure UpgradeStep where
  target : RepLevel
  delta : Nat
  deriving DecidableEq, Repr

/-- Current clawvm one-pass loop: applies a pre-sorted transition list once. -/
def applyOnePass (cur : RepLevel) (budgetLeft : Nat) : List UpgradeStep -> RepLevel × Nat
  | [] => (cur, budgetLeft)
  | s :: rest =>
    if cur.next == Option.some s.target && s.delta <= budgetLeft then
      applyOnePass s.target (budgetLeft - s.delta) rest
    else
      applyOnePass cur budgetLeft rest

/-- Frontier-queue loop for one page: repeatedly advances to cur.next while affordable. -/
def applyFrontierSteps (p : PageCost) (fuel : Nat) (cur : RepLevel) (budgetLeft : Nat) :
    RepLevel × Nat :=
  match fuel with
  | 0 => (cur, budgetLeft)
  | n + 1 =>
    match cur.next with
    | Option.none => (cur, budgetLeft)
    | Option.some nxt =>
      let delta := p.cost nxt - p.cost cur
      if delta <= budgetLeft then
        applyFrontierSteps p n nxt (budgetLeft - delta)
      else
        (cur, budgetLeft)

def counterexamplePage : PageCost :=
  { tokensPointer := 50, tokensStructured := 60, tokensCompressed := 120, tokensFull := 200, utility := 10 }

/-- In counterexamplePage, pointer->structured has delta=10 (utility/token = 1.0),
    whereas none->pointer has delta=50 (utility/token = 0.2), so global ratio sorting
    visits structured BEFORE pointer. -/
def buggySortedSteps : List UpgradeStep :=
  [ { target := .structured, delta := 10 },
    { target := .pointer, delta := 50 },
    { target := .compressed, delta := 60 },
    { target := .full, delta := 80 } ]

theorem clawvm_selector_drops_feasible_upgrade_counterexample :
    applyOnePass .none 60 buggySortedSteps = (.pointer, 10) ∧
    applyFrontierSteps counterexamplePage 4 .none 60 = (.structured, 0) := by
  decide

theorem applyFrontierSteps_budget_safe
    (p : PageCost) (fuel : Nat) (cur : RepLevel) (b : Nat) :
    (applyFrontierSteps p fuel cur b).2 <= b := by
  induction fuel generalizing cur b with
  | zero => simp [applyFrontierSteps]
  | succ n ih =>
    unfold applyFrontierSteps
    cases hNxt : cur.next with
    | none => simp
    | some nxt =>
      simp only
      split
      · have hSub := ih nxt (b - (p.cost nxt - p.cost cur))
        exact Nat.le_trans hSub (Nat.sub_le b _)
      · exact Nat.le_refl b

end ClawVMVerify
