-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

import CompositionalGridSynth.Canonical

/-!
# Search-Pruning Soundness and Completeness Theorems

Proves that:
1. Over-approximating reachability filters (`shapeCompatible`, `paletteBound`)
   are sound pruning predicates with zero false prunes (`shapeCompatible_prune_sound`,
   `paletteBound_prune_sound`),
2. Observational-equivalence deduplication over demonstration inputs preserves
   demonstration consistency and minimum-MDL completions (`obsEquiv_satisfies_iff`,
   `obsEquiv_prune_complete`),
3. Algebraic normal-form pruning is globally complete (`pruned_search_complete`):
   for every unpruned program `p` satisfying all demonstration pairs in `demos`,
   `canonicalize p` has `cost (canonicalize p) <= cost p`, satisfies all
   demonstrations in `demos`, and produces the exact same output on every unseen
   test grid `g_test` (`eval (canonicalize p) g_test = eval p g_test`).
-/

namespace CompositionalGridSynth

/-- A program `p` satisfies a finite list of demonstration `(input, output)` pairs. -/
def SatisfiesDemos (p : Prog) (demos : List (Grid × Grid)) : Prop :=
  ∀ pair ∈ demos, eval p pair.1 = pair.2

/-- Two prefix programs are observationally equivalent on all demonstration inputs. -/
def ObsEquivOn (demos : List (Grid × Grid)) (p1 p2 : Prog) : Prop :=
  ∀ pair ∈ demos, eval p1 pair.1 = eval p2 pair.1

theorem obsEquivOn_refl (demos : List (Grid × Grid)) (p : Prog) :
    ObsEquivOn demos p p :=
  fun _ _ => rfl

theorem obsEquivOn_symm {demos : List (Grid × Grid)} {p1 p2 : Prog}
    (h : ObsEquivOn demos p1 p2) :
    ObsEquivOn demos p2 p1 :=
  fun pair hmem => (h pair hmem).symm

theorem obsEquivOn_trans {demos : List (Grid × Grid)} {p1 p2 p3 : Prog}
    (h12 : ObsEquivOn demos p1 p2) (h23 : ObsEquivOn demos p2 p3) :
    ObsEquivOn demos p1 p3 :=
  fun pair hmem => Eq.trans (h12 pair hmem) (h23 pair hmem)

/-- Observational equivalence on demonstration inputs is a right congruence under `Prog.seq`. -/
theorem obsEquivOn_seq_congr {demos : List (Grid × Grid)} {p1 p2 : Prog}
    (heq : ObsEquivOn demos p1 p2) (suffix : Prog) :
    ObsEquivOn demos (.seq p1 suffix) (.seq p2 suffix) := by
  intro pair hmem
  simp only [eval]
  rw [heq pair hmem]

/-- Any completion of an observationally equivalent prefix satisfies the exact same demos. -/
theorem obsEquiv_satisfies_iff {demos : List (Grid × Grid)} {p1 p2 : Prog}
    (heq : ObsEquivOn demos p1 p2) (suffix : Prog) :
    SatisfiesDemos (.seq p1 suffix) demos ↔ SatisfiesDemos (.seq p2 suffix) demos := by
  constructor
  · intro hsat pair hmem
    have hcong := obsEquivOn_seq_congr heq suffix pair hmem
    rw [← hcong]
    exact hsat pair hmem
  · intro hsat pair hmem
    have hcong := obsEquivOn_seq_congr heq suffix pair hmem
    rw [hcong]
    exact hsat pair hmem

/--
Observational-equivalence pruning completeness: retaining a lower-or-equal MDL
representative `pRep` in place of `pDup` never loses a demonstration-consistent
completion and never increases canonical MDL cost.
-/
theorem obsEquiv_prune_complete {demos : List (Grid × Grid)} {pRep pDup : Prog}
    (heq : ObsEquivOn demos pRep pDup)
    (hcost : cost pRep ≤ cost pDup)
    (suffix : Prog)
    (hsat : SatisfiesDemos (.seq pDup suffix) demos) :
    SatisfiesDemos (canonicalize (.seq pRep suffix)) demos ∧
      cost (canonicalize (.seq pRep suffix)) ≤ cost (.seq pDup suffix) := by
  have hrep_sat : SatisfiesDemos (.seq pRep suffix) demos :=
    (obsEquiv_satisfies_iff heq suffix).mpr hsat
  constructor
  · intro pair hmem
    rw [canonicalize_sound]
    exact hrep_sat pair hmem
  · have hcan := canonicalize_cost_le (.seq pRep suffix)
    have hseq : cost (.seq pRep suffix) ≤ cost (.seq pDup suffix) := by
      simp only [cost]
      omega
    exact Nat.le_trans hcan hseq

/--
Shape-invariant pruning soundness (`0` false prunes): if any demonstration pair
violates `shapeCompatible`, no program in `Prog` can satisfy `demos`.
-/
theorem shapeCompatible_prune_sound {demos : List (Grid × Grid)} {pair : Grid × Grid}
    (hmem : pair ∈ demos)
    (hbad : shapeCompatible pair.1 pair.2 = false) :
    ∀ p : Prog, ¬ SatisfiesDemos p demos := by
  intro p hsat
  have heval : eval p pair.1 = pair.2 := hsat pair hmem
  have hgood : shapeCompatible pair.1 (eval p pair.1) = true := shapeCompatible_eval p pair.1
  rw [heval, hbad] at hgood
  contradiction

/--
Palette-invariant pruning soundness (`0` false prunes): if any demonstration pair
violates `paletteBound`, no program in `Prog` can satisfy `demos`.
-/
theorem paletteBound_prune_sound {demos : List (Grid × Grid)} {pair : Grid × Grid}
    (hmem : pair ∈ demos)
    (hbad : paletteBound pair.1 pair.2 = false) :
    ∀ p : Prog, ¬ SatisfiesDemos p demos := by
  intro p hsat
  have heval : eval p pair.1 = pair.2 := hsat pair hmem
  have hgood : paletteBound pair.1 (eval p pair.1) = true := paletteBound_eval p pair.1
  rw [heval, hbad] at hgood
  contradiction

/-- Prefix reachability pruning soundness: if intermediate state `eval prefix pair.1`
violates `shapeCompatible` or `paletteBound` with target `pair.2`, no suffix completion exists. -/
theorem prefix_invariant_prune_sound {demos : List (Grid × Grid)} {pair : Grid × Grid}
    (pPrefix : Prog)
    (hmem : pair ∈ demos)
    (hbad : shapeCompatible (eval pPrefix pair.1) pair.2 = false ∨
            paletteBound (eval pPrefix pair.1) pair.2 = false) :
    ∀ suffix : Prog, ¬ SatisfiesDemos (.seq pPrefix suffix) demos := by
  intro suffix hsat
  have heval : eval suffix (eval pPrefix pair.1) = pair.2 := hsat pair hmem
  rcases hbad with hshape | hpal
  · have hgood := shapeCompatible_eval suffix (eval pPrefix pair.1)
    rw [heval, hshape] at hgood
    contradiction
  · have hgood := paletteBound_eval suffix (eval pPrefix pair.1)
    rw [heval, hpal] at hgood
    contradiction

/--
Search-Pruning Completeness Theorem (`pruned_search_complete`):
If any program `p` in the unpruned DSL satisfies all demonstration pairs in `demos`,
then its canonical normal form `canonicalize p`:
1. is already in normal form (`canonicalize (canonicalize p) = canonicalize p`),
2. has description-length `cost (canonicalize p) <= cost p`,
3. satisfies all demonstration pairs in `demos`, and
4. produces the exact same output on every unseen test grid `g_test`.
-/
theorem pruned_search_complete
    (demos : List (Grid × Grid)) (p : Prog)
    (hsat : SatisfiesDemos p demos) :
    cost (canonicalize p) ≤ cost p ∧
      SatisfiesDemos (canonicalize p) demos ∧
      ∀ g_test : Grid, eval (canonicalize p) g_test = eval p g_test := by
  refine ⟨canonicalize_cost_le p, ?_, fun g_test => canonicalize_sound p g_test⟩
  intro pair hmem
  rw [canonicalize_sound p pair.1]
  exact hsat pair hmem

/-- Corollary: `canonicalize p` is a canonical fixed-point witness of minimum-or-equal MDL. -/
theorem pruned_search_complete_fixed_point
    (demos : List (Grid × Grid)) (p : Prog)
    (hsat : SatisfiesDemos p demos) :
    ∃ p_canon : Prog,
      canonicalize p_canon = p_canon ∧
      cost p_canon ≤ cost p ∧
      SatisfiesDemos p_canon demos ∧
      ∀ g_test : Grid, eval p_canon g_test = eval p g_test :=
  ⟨canonicalize p,
   canonicalize_idempotent p,
   (pruned_search_complete demos p hsat).1,
   (pruned_search_complete demos p hsat).2.1,
   (pruned_search_complete demos p hsat).2.2⟩

end CompositionalGridSynth
