-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

/-
  SqlRewriteGuard.lean
  Machine-checked constructive proofs in Lean 4 (zero sorry, zero Classical.choice) for:
  1. Unsoundness of rewriting `x NOT IN (SELECT y FROM t)` to `NOT EXISTS (SELECT 1 FROM t WHERE y = x)`
     under SQL's Kleene 3-valued logic when `t.y` is nullable.
  2. Constructive soundness of the same rewrite when schema enforcement guarantees `NOT NULL`.
  3. Non-interference of PostgreSQL-style Row-Level Security (RLS) conjunction under arbitrary
     LLM-generated query predicates, contrasted with disjunction injection.
  4. Full constructive Kleene three-valued algebra (`not3`, `and3`, `or3`, De Morgan, involution,
     commutativity, associativity, idempotence, distributivity, `WHERE` filter homomorphism/failure),
     NULL-safe `IS DISTINCT FROM`, `COALESCE` algebraic laws, and `SUM` NULL-filtering invariance.
-/

namespace SqlRewriteGuard

/-- SQL Kleene three-valued logic. -/
inductive Val3 where
  | vTrue
  | vFalse
  | vNull
  deriving DecidableEq, Repr

/-- SQL `WHERE` clause filter semantics: only `TRUE` passes; `FALSE` and `UNKNOWN (NULL)` drop the row. -/
def wherePasses : Val3 → Bool
  | Val3.vTrue  => true
  | Val3.vFalse => false
  | Val3.vNull  => false

/-- Constructive integer equality test via `Int.decEq` (zero `Classical.choice`). -/
def intEq (x y : Int) : Bool :=
  match Int.decEq x y with
  | isTrue _  => true
  | isFalse _ => false

theorem intEq_true_of_eq {x y : Int} (h : x = y) : intEq x y = true := by
  unfold intEq
  cases Int.decEq x y with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

theorem intEq_false_of_ne {x y : Int} (h : x ≠ y) : intEq x y = false := by
  unfold intEq
  cases Int.decEq x y with
  | isTrue heq => exact absurd heq h
  | isFalse _ => rfl

/-- SQL `=` under NULL propagation. -/
def sqlEq (a b : Option Int) : Val3 :=
  match a, b with
  | some x, some y => if intEq x y then Val3.vTrue else Val3.vFalse
  | _, _           => Val3.vNull

/-- SQL `<>` under NULL propagation. -/
def sqlNeq (a b : Option Int) : Val3 :=
  match a, b with
  | some x, some y => if !(intEq x y) then Val3.vTrue else Val3.vFalse
  | _, _           => Val3.vNull

/-- Kleene three-valued `NOT`. -/
def not3 : Val3 → Val3
  | Val3.vTrue  => Val3.vFalse
  | Val3.vFalse => Val3.vTrue
  | Val3.vNull  => Val3.vNull

/-- Kleene three-valued `AND`. -/
def and3 : Val3 → Val3 → Val3
  | Val3.vFalse, _          => Val3.vFalse
  | _, Val3.vFalse          => Val3.vFalse
  | Val3.vTrue, Val3.vTrue  => Val3.vTrue
  | _, _                    => Val3.vNull

/-- Kleene three-valued `OR`. -/
def or3 : Val3 → Val3 → Val3
  | Val3.vTrue, _           => Val3.vTrue
  | _, Val3.vTrue           => Val3.vTrue
  | Val3.vFalse, Val3.vFalse => Val3.vFalse
  | _, _                    => Val3.vNull

/-- SQL `IS DISTINCT FROM`: NULL-safe inequality returning only `vTrue` or `vFalse`. -/
def sqlIsDistinctFrom (a b : Option Int) : Val3 :=
  match a, b with
  | none, none     => Val3.vFalse
  | some _, none   => Val3.vTrue
  | none, some _   => Val3.vTrue
  | some x, some y => if !(intEq x y) then Val3.vTrue else Val3.vFalse

/-- Binary SQL `COALESCE(a, b)`: returns the first non-null argument. -/
def sqlCoalesce {α : Type} (a b : Option α) : Option α :=
  match a with
  | some v => some v
  | none   => b

/-- SQL `SUM` aggregate over nullable integers (`none` when empty or all-`NULL`). -/
def sqlSum : List (Option Int) → Option Int
  | [] => none
  | none :: xs => sqlSum xs
  | some v :: xs =>
    match sqlSum xs with
    | none => some v
    | some acc => some (v + acc)

/--
  SQL semantics of `x NOT IN (SELECT y FROM t)`:
  Equivalent to the Kleene conjunction `AND_{y in t} (x <> y)`.
  Returns `vTrue` on an empty table, `vFalse` if any `y` equals `x`,
  and `vNull` if no `y` equals `x` but at least one `y` (or `x`) is `NULL`.
-/
def sqlNotIn (x : Option Int) : List (Option Int) → Val3
  | []      => Val3.vTrue
  | y :: ys => and3 (sqlNeq x y) (sqlNotIn x ys)

/--
  SQL semantics of `NOT EXISTS (SELECT 1 FROM t WHERE y = x)`:
  A row `y` matches the inner `WHERE` iff `wherePasses (sqlEq y x) = true`.
  `NOT EXISTS` returns `true` iff no row in `t` matches.
-/
def sqlNotExists (x : Option Int) : List (Option Int) → Bool
  | []      => true
  | y :: ys => !(wherePasses (sqlEq y x)) && sqlNotExists x ys

/-- Schema-level `NOT NULL` column invariant. -/
def AllNotNull : List (Option Int) → Prop
  | []      => True
  | y :: ys => y.isSome = true ∧ AllNotNull ys

/--
  Theorem 1 (Counterexample):
  Rewriting `WHERE x NOT IN (SELECT y FROM t)` to `WHERE NOT EXISTS (SELECT 1 FROM t WHERE y = x)`
  is UNSOUND in general when `t.y` can contain NULL.
  With `x = 1` and `t = [2, NULL]`, `NOT IN` drops the row while `NOT EXISTS` keeps it.
-/
theorem not_in_rewrite_unsound :
    ∃ (x : Int) (t : List (Option Int)),
      wherePasses (sqlNotIn (some x) t) ≠ sqlNotExists (some x) t := by
  refine ⟨1, [some 2, none], ?_⟩
  decide

/-- Helper: `wherePasses (and3 a b) = (wherePasses a && wherePasses b)`. -/
theorem wherePasses_and3 (a b : Val3) :
    wherePasses (and3 a b) = (wherePasses a && wherePasses b) := by
  cases a <;> cases b <;> rfl

/-- Helper: For two non-null integers, `wherePasses (sqlNeq (some x) (some y)) = !(wherePasses (sqlEq (some y) (some x)))`. -/
theorem neq_iff_not_eq_some (x y : Int) :
    wherePasses (sqlNeq (some x) (some y)) = !(wherePasses (sqlEq (some y) (some x))) := by
  dsimp only [sqlNeq, sqlEq]
  cases Int.decEq x y with
  | isFalse hne =>
    have hxy : intEq x y = false := intEq_false_of_ne hne
    have hyx : intEq y x = false := intEq_false_of_ne (fun h => hne h.symm)
    rw [hxy, hyx]
    rfl
  | isTrue heq =>
    subst heq
    rw [intEq_true_of_eq rfl]
    rfl

/--
  Theorem 2 (Schema-Gated Soundness for Integer Equality):
  If the table column satisfies `NOT NULL` (`AllNotNull t`), then for every non-null integer `x`
  under `sqlEq` integer equality, `WHERE x NOT IN (SELECT y FROM t)` and
  `WHERE NOT EXISTS (SELECT 1 FROM t WHERE y = x)` are provably equivalent.
-/
theorem not_in_rewrite_sound_when_not_null (x : Int) (t : List (Option Int)) (hnn : AllNotNull t) :
    wherePasses (sqlNotIn (some x) t) = sqlNotExists (some x) t := by
  induction t with
  | nil =>
    rfl
  | cons y ys ih =>
    cases y with
    | none =>
      simp [AllNotNull] at hnn
    | some v =>
      rcases hnn with ⟨_, hys⟩
      simp only [sqlNotIn, sqlNotExists, wherePasses_and3]
      rw [neq_iff_not_eq_some x v, ih hys]

/-- Minimal row model for PostgreSQL Row-Level Security (RLS) isolation proofs. -/
structure Row where
  rowId    : Nat
  tenantId : Nat
  payload  : Int
  deriving DecidableEq, Repr

/-- Database-enforced RLS predicate: row must belong to the active session tenant. -/
def rlsCheck (sessionTenant : Nat) (r : Row) : Bool :=
  r.tenantId == sessionTenant

/--
  Theorem 3 (RLS Conjunction Non-Interference):
  When the database enforces `rlsCheck sessionTenant r && queryPred r`,
  NO arbitrary user/LLM query predicate `queryPred` can ever return a row
  from another tenant.
-/
theorem rls_tenant_isolation_sound
    (sessionTenant : Nat) (queryPred : Row → Bool) (rows : List Row) :
    ∀ r ∈ rows.filter (fun row => rlsCheck sessionTenant row && queryPred row),
      r.tenantId = sessionTenant := by
  intro r hr
  have hmem := List.mem_filter.mp hr
  have hpred : (rlsCheck sessionTenant r && queryPred r) = true := hmem.2
  have hrls : rlsCheck sessionTenant r = true := (Bool.and_eq_true _ _ |>.mp hpred).1
  unfold rlsCheck at hrls
  exact Nat.eq_of_beq_eq_true hrls

/--
  Theorem 4 (Why ORM/Prompt String Concatenation Breaks Isolation):
  If an untrusted predicate is combined via disjunction (`|| true`, e.g., `OR 1=1`),
  there exists a database state with a cross-tenant leak.
-/
theorem or_injection_breaks_naive_where :
    ∃ (sessionTenant : Nat) (rows : List Row) (r : Row),
      r ∈ rows.filter (fun row => rlsCheck sessionTenant row || true) ∧
      r.tenantId ≠ sessionTenant := by
  refine ⟨1, [⟨101, 2, 42⟩], ⟨101, 2, 42⟩, ?_, ?_⟩
  · decide
  · decide

/-! ### Constructive Kleene 3-Valued SQL Algebra & NULL-Safe Operators -/

/-- Kleene double negation is involutive across `TRUE`, `FALSE`, and `UNKNOWN`. -/
theorem not3_involutive (a : Val3) :
    not3 (not3 a) = a := by
  cases a <;> rfl

/-- Kleene De Morgan law for `NOT (a AND b) = (NOT a) OR (NOT b)`. -/
theorem de_morgan_and3 (a b : Val3) :
    not3 (and3 a b) = or3 (not3 a) (not3 b) := by
  cases a <;> cases b <;> rfl

/-- Kleene De Morgan law for `NOT (a OR b) = (NOT a) AND (NOT b)`. -/
theorem de_morgan_or3 (a b : Val3) :
    not3 (or3 a b) = and3 (not3 a) (not3 b) := by
  cases a <;> cases b <;> rfl

/-- Commutativity of Kleene `AND`. -/
theorem and3_comm (a b : Val3) :
    and3 a b = and3 b a := by
  cases a <;> cases b <;> rfl

/-- Commutativity of Kleene `OR`. -/
theorem or3_comm (a b : Val3) :
    or3 a b = or3 b a := by
  cases a <;> cases b <;> rfl

/-- Associativity of Kleene `AND`. -/
theorem and3_assoc (a b c : Val3) :
    and3 (and3 a b) c = and3 a (and3 b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Associativity of Kleene `OR`. -/
theorem or3_assoc (a b c : Val3) :
    or3 (or3 a b) c = or3 a (or3 b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Idempotence of Kleene `AND`. -/
theorem and3_idem (a : Val3) :
    and3 a a = a := by
  cases a <;> rfl

/-- Idempotence of Kleene `OR`. -/
theorem or3_idem (a : Val3) :
    or3 a a = a := by
  cases a <;> rfl

/-- Distributivity of Kleene `AND` over `OR`. -/
theorem and3_or3_distrib_left (a b c : Val3) :
    and3 a (or3 b c) = or3 (and3 a b) (and3 a c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Distributivity of Kleene `OR` over `AND`. -/
theorem or3_and3_distrib_left (a b c : Val3) :
    or3 a (and3 b c) = and3 (or3 a b) (or3 a c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- `WHERE` filter commutes with Kleene `OR`: `WHERE (a OR b)` passes iff `WHERE a` or `WHERE b` passes. -/
theorem wherePasses_or3 (a b : Val3) :
    wherePasses (or3 a b) = (wherePasses a || wherePasses b) := by
  cases a <;> cases b <;> rfl

/-- `WHERE` filter does NOT commute with Kleene `NOT`: on `vNull`, both `p` and `NOT p` drop the row. -/
theorem wherePasses_not3_unsound :
    ∃ a : Val3, wherePasses (not3 a) ≠ !(wherePasses a) :=
  ⟨Val3.vNull, by decide⟩

/-- `IS DISTINCT FROM` is strictly two-valued (never evaluates to `vNull`). -/
theorem isDistinctFrom_null_safe (a b : Option Int) :
    sqlIsDistinctFrom a b ≠ Val3.vNull := by
  cases a with
  | none =>
    cases b <;> intro h <;> cases h
  | some x =>
    cases b with
    | none => intro h; cases h
    | some y =>
      dsimp only [sqlIsDistinctFrom]
      cases intEq x y <;> intro h <;> cases h

/-- `IS DISTINCT FROM` is irreflexive even on `NULL` (`NULL IS DISTINCT FROM NULL` is `FALSE`). -/
theorem isDistinctFrom_refl_false (a : Option Int) :
    sqlIsDistinctFrom a a = Val3.vFalse := by
  cases a with
  | none => rfl
  | some x =>
    dsimp only [sqlIsDistinctFrom]
    rw [intEq_true_of_eq rfl]
    rfl

/-- Symmetry of `IS DISTINCT FROM`. -/
theorem isDistinctFrom_symm (a b : Option Int) :
    sqlIsDistinctFrom a b = sqlIsDistinctFrom b a := by
  cases a with
  | none =>
    cases b <;> rfl
  | some x =>
    cases b with
    | none => rfl
    | some y =>
      dsimp only [sqlIsDistinctFrom]
      cases Int.decEq x y with
      | isFalse hne =>
        rw [intEq_false_of_ne hne, intEq_false_of_ne (fun h => hne h.symm)]
      | isTrue heq =>
        subst heq; rfl

/-- `COALESCE(some v, b)` short-circuits to `some v`. -/
theorem coalesce_some_left {α : Type} (v : α) (b : Option α) :
    sqlCoalesce (some v) b = some v :=
  rfl

/-- `COALESCE(NULL, b)` falls back to `b`. -/
theorem coalesce_none_left {α : Type} (b : Option α) :
    sqlCoalesce none b = b :=
  rfl

/-- Associativity of binary `COALESCE`. -/
theorem coalesce_assoc {α : Type} (a b c : Option α) :
    sqlCoalesce (sqlCoalesce a b) c = sqlCoalesce a (sqlCoalesce b c) := by
  cases a <;> rfl

/-- Filtering `NULL` rows prior to `SUM` preserves exact SQL `SUM` semantics (including `NULL` on all-`NULL`). -/
theorem sum_filter_null_invariant (xs : List (Option Int)) :
    sqlSum (xs.filter Option.isSome) = sqlSum xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases x with
    | none =>
      simpa [List.filter, Option.isSome, sqlSum] using ih
    | some v =>
      simp [List.filter, Option.isSome, sqlSum, ih]

end SqlRewriteGuard
