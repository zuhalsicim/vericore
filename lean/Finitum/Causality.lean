-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

/-!
# Finite Causal Light-Cones on Discrete Spacetime Lattices

## Physical Meaning
In a physical universe built from local interactions on a discrete lattice with spatial pitch
`Δx` and tick duration `Δt`, updating a site `x` inspects only its finite neighborhood
`[x - 1, x + 1]`. Consequently, information cannot propagate faster than the lattice speed of
light `c = Δx / Δt = 1` cell per tick: the state at `(x, t)` is completely determined by the
initial slice `[x - t, x + t]` at `t = 0`.

## Why Synthetic Continuum Math Fails
Parabolic partial differential equations such as Fourier's continuum heat equation
`∂_t u = α ∂_{xx} u` possess a strictly positive Gaussian Green's function
`G(x, t) = (4παt)^(-1/2) exp(-x^2 / (4αt)) > 0` for every `x ∈ ℝ` and every `t > 0`.
Taken literally, continuum parabolic math asserts infinite signal propagation speed: striking a
match on Mars instantaneously perturbs temperature at Alpha Centauri. Relativistic causality is
recovered automatically once continuum limits are replaced by radius-bounded finitary updates.

## Constructive Proof Strategy
We prove `finite_causal_light_cone` constructively by structural induction on `t : Nat`,
generalizing the spatial observation site `x : Int`. Each inductive step expands the spatial
interval `[y - t, y + t]` across `|y - x| ≤ 1` into `[x - (t + 1), x + (t + 1)]` via decidable
Presburger arithmetic (`omega`), using zero `Classical.choice`. We then instantiate the general
theorem on Wolfram's chaotic Rule 30 cellular automaton and prove both the upper speed bound
`c ≤ 1` and exact bijective left-toggle sensitivity (`rule30_sharp_light_cone_edge`), establishing
that causal influence propagates along `x = x₀ + t` at exact speed `c = 1` on every background.
-/

namespace Finitum.Causality

/-- Constructive `if`-branch reduction when `c` holds (`Decidable.rec`, zero axioms). -/
theorem ite_true_eq {α : Sort u} {c : Prop} [inst : Decidable c] (a b : α) (h : c) :
    (if c then a else b) = a :=
  match inst with
  | isTrue _ => rfl
  | isFalse hn => absurd h hn

/-- Constructive `if`-branch reduction when `¬ c` holds (`Decidable.rec`, zero axioms). -/
theorem ite_false_eq {α : Sort u} {c : Prop} [inst : Decidable c] (a b : α) (hn : ¬ c) :
    (if c then a else b) = b :=
  match inst with
  | isTrue h => absurd h hn
  | isFalse _ => rfl

/-- Integer magnitude `|z|` defined constructively without continuum real coercions. -/
def absInt (z : Int) : Int :=
  if z < 0 then -z else z

/-- Constructive characterization of bounded integer magnitude `|z| ≤ b`. -/
theorem absInt_le_iff (z b : Int) : absInt z ≤ b ↔ -b ≤ z ∧ z ≤ b := by
  unfold absInt
  cases Decidable.em (z < 0) with
  | inl h =>
    rw [ite_true_eq _ _ h]
    exact ⟨fun h1 => ⟨by omega, by omega⟩, fun h1 => by omega⟩
  | inr h =>
    rw [ite_false_eq _ _ h]
    exact ⟨fun h1 => ⟨by omega, h1⟩, fun h1 => h1.2⟩

/-- Constructive characterization of strict integer separation `b < |z|`. -/
theorem lt_absInt_iff (b z : Int) : b < absInt z ↔ z < -b ∨ b < z := by
  unfold absInt
  cases Decidable.em (z < 0) with
  | inl h =>
    rw [ite_true_eq _ _ h]
    exact ⟨fun h1 => Or.inl (by omega), fun h1 => by rcases h1 with hL | hR <;> omega⟩
  | inr h =>
    rw [ite_false_eq _ _ h]
    exact ⟨fun h1 => Or.inr h1, fun h1 => by rcases h1 with hL | hR <;> omega⟩

/-- Exact `t`-step discrete time evolution under an autonomous transition operator `step`. -/
def iterate {α : Type u} (step : α → α) : Nat → α → α
  | 0, s => s
  | t + 1, s => step (iterate step t s)

/-- Equivalence of outer-step and inner-step time iteration (`step ∘ step^t = step^t ∘ step`). -/
theorem iterate_succ_right {α : Type u} (step : α → α) (t : Nat) (s : α) :
    iterate step (t + 1) s = iterate step t (step s) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    simp only [iterate]
    exact congrArg step (ih s)

/-- A 1D lattice update operator is radius-1 local if site `x` at the next tick depends
exclusively on sites `y` within unit lattice distance `|y - x| ≤ 1`. -/
def IsRadiusOneLocal {α : Type u} (step : (Int → α) → (Int → α)) : Prop :=
  ∀ (s1 s2 : Int → α) (x : Int),
    (∀ y : Int, absInt (y - x) ≤ 1 → s1 y = s2 y) → step s1 x = step s2 x

/-- **Finite Causal Light-Cone Theorem** (interval form):
For any radius-1 local update operator `step`, if two initial configurations `s1` and `s2`
agree on the finite spatial slice `[x - t, x + t]`, then their evolved states at `(x, t)`
are identical. -/
theorem finite_causal_light_cone
    {α : Type u} (step : (Int → α) → (Int → α)) (hLocal : IsRadiusOneLocal step)
    (t : Nat) (s1 s2 : Int → α) (x : Int)
    (hAgree : ∀ y : Int, x - (t : Int) ≤ y ∧ y ≤ x + (t : Int) → s1 y = s2 y) :
    iterate step t s1 x = iterate step t s2 x := by
  induction t generalizing x with
  | zero =>
    apply hAgree x
    exact ⟨by omega, by omega⟩
  | succ t ih =>
    simp only [iterate]
    apply hLocal
    intro y hy
    have hyBounds : -1 ≤ y - x ∧ y - x ≤ 1 := (absInt_le_iff (y - x) 1).mp hy
    rcases hyBounds with ⟨hyL, hyR⟩
    apply ih y
    intro z hz
    rcases hz with ⟨hzL, hzR⟩
    apply hAgree z
    exact ⟨by omega, by omega⟩

/-- **Finite Causal Light-Cone Theorem** (metric ball form):
Agreement on `|y - x| ≤ t` guarantees exact agreement at `(x, t)`. -/
theorem finite_causal_light_cone_abs
    {α : Type u} (step : (Int → α) → (Int → α)) (hLocal : IsRadiusOneLocal step)
    (t : Nat) (s1 s2 : Int → α) (x : Int)
    (hAgree : ∀ y : Int, absInt (y - x) ≤ (t : Int) → s1 y = s2 y) :
    iterate step t s1 x = iterate step t s2 x := by
  apply finite_causal_light_cone step hLocal t s1 s2 x
  intro y hy
  rcases hy with ⟨hyL, hyR⟩
  apply hAgree y
  rw [absInt_le_iff]
  exact ⟨by omega, by omega⟩

/-- Pointwise perturbation of a 1D lattice state at a single site `p`. -/
def perturbSite {α : Type u} (s : Int → α) (p : Int) (val : α) : Int → α :=
  fun y => if y = p then val else s y

/-- **No-Superluminal-Signaling Corollary**:
Any arbitrary modification at site `p` strictly outside the backward causal cone `|p - x| > t`
leaves the observable state at `(x, t)` completely unchanged. -/
theorem outside_light_cone_invariant
    {α : Type u} (step : (Int → α) → (Int → α)) (hLocal : IsRadiusOneLocal step)
    (t : Nat) (s : Int → α) (x p : Int) (val : α)
    (hOutside : (t : Int) < absInt (p - x)) :
    iterate step t (perturbSite s p val) x = iterate step t s x := by
  apply finite_causal_light_cone step hLocal t (perturbSite s p val) s x
  intro y hy
  rcases hy with ⟨hyL, hyR⟩
  have hSep : p - x < -(t : Int) ∨ (t : Int) < p - x := (lt_absInt_iff (t : Int) (p - x)).mp hOutside
  unfold perturbSite
  cases Decidable.em (y = p) with
  | inl hEq => exact False.elim (by rcases hSep with hL | hR <;> omega)
  | inr hNe => exact ite_false_eq _ _ hNe

/-- Wolfram's elementary cellular automaton Rule 30 local boolean transition
`l ⊕ (c ∨ r)` (binary rule code `00011110₂ = 30`). -/
def rule30Cell (l c r : Bool) : Bool :=
  bne l (c || r)

/-- **Rule 30 Left-Toggle Bijectivity**:
Flipping the left input bit `!l` unconditionally flips `rule30Cell` regardless of `c` and `r`.
This algebraic linearity in the left input drives deterministic chaotic sensitivity along the
rightward light-cone boundary `x = x₀ + t`. -/
theorem rule30_left_toggle (l c r : Bool) :
    rule30Cell (!l) c r = !rule30Cell l c r := by
  cases l <;> cases c <;> cases r <;> rfl

/-- Global synchronous 1D lattice update operator for Wolfram Rule 30. -/
def rule30Step (s : Int → Bool) (x : Int) : Bool :=
  rule30Cell (s (x - 1)) (s x) (s (x + 1))

/-- `rule30Step` satisfies strict radius-1 locality on `Int → Bool`. -/
theorem rule30Step_isRadiusOneLocal : IsRadiusOneLocal rule30Step := by
  intro s1 s2 x hAgree
  unfold rule30Step
  have hL : s1 (x - 1) = s2 (x - 1) := by
    apply hAgree (x - 1)
    rw [absInt_le_iff]
    exact ⟨by omega, by omega⟩
  have hC : s1 x = s2 x := by
    apply hAgree x
    rw [absInt_le_iff]
    exact ⟨by omega, by omega⟩
  have hR : s1 (x + 1) = s2 (x + 1) := by
    apply hAgree (x + 1)
    rw [absInt_le_iff]
    exact ⟨by omega, by omega⟩
  rw [hL, hC, hR]

/-- Single-bit flip perturbation at origin `x0` on a boolean lattice. -/
def toggleBitAt (s : Int → Bool) (x0 : Int) : Int → Bool :=
  fun y => if y = x0 then !s y else s y

/-- Right of the light-cone front (`y > x0 + t`), flipping bit `x0` at `t = 0` has zero effect. -/
theorem rule30_quiet_ahead_of_front
    (s : Int → Bool) (x0 : Int) (t : Nat) (y : Int) (hAhead : x0 + (t : Int) < y) :
    iterate rule30Step t (toggleBitAt s x0) y = iterate rule30Step t s y := by
  apply finite_causal_light_cone rule30Step rule30Step_isRadiusOneLocal t (toggleBitAt s x0) s y
  intro z hz
  rcases hz with ⟨hzL, hzR⟩
  unfold toggleBitAt
  cases Decidable.em (z = x0) with
  | inl hEq => omega
  | inr hNe => exact ite_false_eq _ _ hNe

/-- **Exact Unit-Speed Light-Cone Front Theorem (`c = 1`)**:
For *every* background configuration `s : Int → Bool`, flipping site `x0` at `t = 0`
inverts site `x0 + t` at tick `t`. Combined with `rule30_quiet_ahead_of_front`, the causal
signal velocity of Rule 30 is bounded above AND below by exact lattice speed `c = 1`. -/
theorem rule30_sharp_light_cone_edge
    (s : Int → Bool) (x0 : Int) (t : Nat) :
    iterate rule30Step t (toggleBitAt s x0) (x0 + (t : Int)) =
      !(iterate rule30Step t s (x0 + (t : Int))) := by
  induction t with
  | zero =>
    unfold iterate toggleBitAt
    have hZero : x0 + ((0 : Nat) : Int) = x0 := by omega
    rw [hZero, ite_true_eq _ _ rfl]
  | succ t ih =>
    simp only [iterate, rule30Step]
    have hLeft : x0 + ((t + 1 : Nat) : Int) - 1 = x0 + (t : Int) := by omega
    have hCenter : x0 + (t : Int) < x0 + ((t + 1 : Nat) : Int) := by omega
    have hRight : x0 + (t : Int) < x0 + ((t + 1 : Nat) : Int) + 1 := by omega
    rw [hLeft, ih]
    rw [rule30_quiet_ahead_of_front s x0 t (x0 + ((t + 1 : Nat) : Int)) hCenter]
    rw [rule30_quiet_ahead_of_front s x0 t (x0 + ((t + 1 : Nat) : Int) + 1) hRight]
    exact rule30_left_toggle _ _ _

end Finitum.Causality
