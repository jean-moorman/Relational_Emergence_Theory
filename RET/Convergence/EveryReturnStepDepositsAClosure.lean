/-
Copyright (c) 2026 RET program. GPL-3.0.

# EveryReturnStepDepositsAClosure — at every stage a letter crosses across and a non-letter crosses into
  the outside by the return leg; an orbit is a non-closure exactly when it reaches the outside, which is
  the generation's boundary; a coherent return step is exactly one that deposits a closure, and it can
  deposit two; and at the finished star a closure's out-end and the composing of boundary closures are
  what the outside gives

## §1 — the crossing at a stage

At a stage with letters `act`, a point's crossing (`crossAt`) is across, `σ x`, when it is a letter, and
into the outside by the return leg when it is not. It crosses into the outside exactly when it is not a
letter (`crossAt_out_iff`), and every crossing into the outside is the return leg's
(`crossing_out_is_the_return_leg`).

## §2 — non-closure and closure

An orbit **reaches the outside** when some point on it crosses into the outside (`ReachesOutside`); a
**closure** is an orbit that does not (`Closure`). Reaching the outside is the generation's boundary
(`boundary_iff_reaches_outside`).

## §3 — a return step deposits a closure

A return step at `a` **deposits a closure** when one of the two orbits it leaves through `a` or `σ a` is a
closure (`DepositsClosure`). The coherent return step's condition is exactly that
(`back_condition_iff_deposits`), so a coherent generation is built by forward steps and return steps that
deposit a closure (`Coherent.back_of_deposits`). A return step can deposit two at once: on two points
whose turn and crossing back are both the exchange, the one orbit reaching the outside is split into two
closures (`a_return_step_can_deposit_two`).

## §4 — at the finished star

With the letters the points the crossing back moves, a point lies on a boundary closure exactly when its
orbit reaches the outside (`onBoundary_iff_reaches_outside`); a closure's out-end is within exactly when
it is a closure (`cellOf_out_end`); and two points are composed exactly when they share an orbit or their
orbits cross into the outside at one point (`composed_iff_joined_through_the_outside`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.CoherentGenerationKeepsOneReturnLegPerVertex
import RET.Convergence.TheMeshHasOneOutside
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.EveryReturnStepDepositsAClosure

open Equiv Equiv.Perm
open RET.Philosophy.PriorityFromInitiality (Sink terminalMap)
open RET.Convergence.TheExchangesThatConnectMustReturn (Conn)
open RET.Convergence.TheStarsExchangesArrangeItsEdgeCycles (withPair)
open RET.Convergence.TheGeneratedStarReturnsAsTheArrow (turnPairs Generated)
open RET.Convergence.CoherentGenerationKeepsOneReturnLegPerVertex (Coherent Boundary)
open RET.Convergence.AVertexsBoundaryClosuresAreItsOneReturnLeg (OnBoundary cellOf Composed composed_iff)

variable {X : Type} [Fintype X] [DecidableEq X]

/-! ## §1 — the crossing at a stage -/

/-- A point's **crossing** at a stage: across for a letter, into the outside by the return leg for a
non-letter. -/
def crossAt (σ : Perm X) (act : X → Bool) (x : X) : X ⊕ Sink.{0} :=
  if act x then .inl (σ x) else .inr (terminalMap X x)

/-- **F — a point crosses into the outside exactly when it is not a letter.** -/
theorem crossAt_out_iff (σ : Perm X) (act : X → Bool) (x : X) :
    (∃ o, crossAt σ act x = .inr o) ↔ act x = false := by
  unfold crossAt
  cases h : act x
  · exact ⟨fun _ => rfl, fun _ => ⟨_, rfl⟩⟩
  · simp

/-- **F — every crossing into the outside is the return leg's.** -/
theorem crossing_out_is_the_return_leg (σ : Perm X) (act : X → Bool) (x : X) (o : Sink.{0})
    (h : crossAt σ act x = .inr o) : o = terminalMap X x := by
  unfold crossAt at h
  split_ifs at h
  · exact Subsingleton.elim _ _

/-! ## §2 — non-closure and closure -/

/-- An orbit **reaches the outside**: some point on it crosses into the outside. -/
def ReachesOutside (σ P : Perm X) (act : X → Bool) (x : X) : Prop :=
  ∃ y, SameCycle P x y ∧ ∃ o, crossAt σ act y = .inr o

/-- A **closure**: an orbit that does not reach the outside. -/
def Closure (σ P : Perm X) (act : X → Bool) (x : X) : Prop := ¬ ReachesOutside σ P act x

/-- **F — REACHING THE OUTSIDE IS THE GENERATION'S BOUNDARY.** -/
theorem boundary_iff_reaches_outside (σ P : Perm X) (act : X → Bool) (x : X) :
    Boundary P act x ↔ ReachesOutside σ P act x := by
  unfold Boundary ReachesOutside
  exact exists_congr fun y => and_congr_right' (crossAt_out_iff σ act y).symm

/-! ## §3 — a return step deposits a closure -/

/-- A return step at `a` **deposits a closure**: one of the two orbits it leaves, through `a` or through
`σ a`, is a closure. -/
def DepositsClosure (σ P : Perm X) (act : X → Bool) (a : X) : Prop :=
  Closure σ (P * swap a (σ a)) (withPair act a (σ a)) a ∨
    Closure σ (P * swap a (σ a)) (withPair act a (σ a)) (σ a)

/-- **F — THE COHERENT RETURN STEP'S CONDITION IS THAT IT DEPOSITS A CLOSURE.** -/
theorem back_condition_iff_deposits (σ P : Perm X) (act : X → Bool) (a : X) :
    (¬ Boundary (P * swap a (σ a)) (withPair act a (σ a)) a ∨
      ¬ Boundary (P * swap a (σ a)) (withPair act a (σ a)) (σ a)) ↔
    DepositsClosure σ P act a := by
  unfold DepositsClosure Closure
  rw [boundary_iff_reaches_outside σ, boundary_iff_reaches_outside σ]

/-- **F — a coherent generation is built by forward steps and return steps that deposit a closure.** -/
theorem Coherent.back_of_deposits {ρ σ P : Perm X} {act : X → Bool} {L : List (X × X)} {a : X}
    (hc : Coherent ρ σ P act L) (ha : act a = false) (hs : SameCycle P a (σ a))
    (hd : DepositsClosure σ P act a) :
    Coherent ρ σ (P * swap a (σ a)) (withPair act a (σ a)) ((a, σ a) :: L) :=
  Coherent.back hc ha hs ((back_condition_iff_deposits σ P act a).mpr hd)

/-- **F — and every coherent return step deposits a closure.** -/
theorem deposits_of_back_condition {σ P : Perm X} {act : X → Bool} {a : X}
    (h : ¬ Boundary (P * swap a (σ a)) (withPair act a (σ a)) a ∨
      ¬ Boundary (P * swap a (σ a)) (withPair act a (σ a)) (σ a)) :
    DepositsClosure σ P act a :=
  (back_condition_iff_deposits σ P act a).mp h

/-- The exchange of two points. -/
def ex₂ : Perm (Fin 2) := swap 0 1

/-- **F — A RETURN STEP CAN DEPOSIT TWO CLOSURES.** With the turn and the crossing back both the exchange
of two points, the one orbit reaches the outside before the step, the step is a coherent return step, and
both orbits it leaves are closures. -/
theorem a_return_step_can_deposit_two :
    ReachesOutside ex₂ ex₂ (fun _ => false) 0 ∧
    Coherent ex₂ ex₂ (ex₂ * swap 0 (ex₂ 0)) (withPair (fun _ => false) 0 (ex₂ 0)) [(0, ex₂ 0)] ∧
    Closure ex₂ (ex₂ * swap 0 (ex₂ 0)) (withPair (fun _ => false) 0 (ex₂ 0)) 0 ∧
    Closure ex₂ (ex₂ * swap 0 (ex₂ 0)) (withPair (fun _ => false) 0 (ex₂ 0)) (ex₂ 0) := by
  have hall : ∀ y : Fin 2, withPair (fun _ => false) 0 (ex₂ 0) y = true := by decide
  have hcl : ∀ x, Closure ex₂ (ex₂ * swap 0 (ex₂ 0)) (withPair (fun _ => false) 0 (ex₂ 0)) x := by
    rintro x ⟨y, -, h⟩
    rw [crossAt_out_iff, hall y] at h
    exact Bool.noConfusion h
  refine ⟨⟨0, SameCycle.refl _ _, (crossAt_out_iff _ _ _).mpr rfl⟩, ?_, hcl _, hcl _⟩
  refine Coherent.back Coherent.start rfl ⟨1, by decide⟩ (Or.inl ?_)
  rw [boundary_iff_reaches_outside ex₂]
  exact hcl 0

/-! ## §4 — at the finished star -/

variable (ρ σ : Perm X)

/-- The letters of the finished star: the points the crossing back moves. -/
def finalAct (x : X) : Bool := decide (σ x ≠ x)

/-- **F — at the finished star a point crosses into the outside exactly when the crossing back fixes
it.** -/
theorem out_iff_fixed (y : X) : (∃ o, crossAt σ (finalAct σ) y = .inr o) ↔ σ y = y := by
  rw [crossAt_out_iff]
  unfold finalAct
  simp

/-- **F — A POINT LIES ON A BOUNDARY CLOSURE EXACTLY WHEN ITS ORBIT REACHES THE OUTSIDE.** -/
theorem onBoundary_iff_reaches_outside (x : X) :
    OnBoundary ρ σ x ↔ ReachesOutside σ (ρ * σ) (finalAct σ) x := by
  unfold OnBoundary ReachesOutside
  exact exists_congr fun y => and_congr_right' (out_iff_fixed σ y).symm

/-- **F — A CLOSURE'S OUT-END IS WITHIN EXACTLY WHEN IT DOES NOT REACH THE OUTSIDE**, and its in-end is
within. -/
theorem cellOf_out_end (x : X) :
    (cellOf ρ σ x).1 = true ∧ ((cellOf ρ σ x).2 = true ↔ Closure σ (ρ * σ) (finalAct σ) x) := by
  unfold cellOf Closure
  rw [← onBoundary_iff_reaches_outside]
  simp

/-- **F — a boundary closure crosses into the outside by the return leg.** -/
theorem boundary_closure_steps_out_by_the_return_leg (x : X) (h : OnBoundary ρ σ x) :
    ∃ y, SameCycle (ρ * σ) x y ∧ crossAt σ (finalAct σ) y = .inr (terminalMap X y) := by
  obtain ⟨y, hy, o, ho⟩ := (onBoundary_iff_reaches_outside ρ σ x).mp h
  exact ⟨y, hy, by rw [ho, crossing_out_is_the_return_leg σ _ y o ho]⟩

/-- Two points are **joined through the outside**: their orbits cross into the outside at one point. -/
def JoinedThroughTheOutside (σ P : Perm X) (act : X → Bool) (x y : X) : Prop :=
  ∃ x' y' o, SameCycle P x x' ∧ SameCycle P y y' ∧ crossAt σ act x' = .inr o ∧ crossAt σ act y' = .inr o

/-- **F — two orbits reaching the outside are joined through it.** -/
theorem joined_iff_both_reach (σ P : Perm X) (act : X → Bool) (x y : X) :
    JoinedThroughTheOutside σ P act x y ↔ ReachesOutside σ P act x ∧ ReachesOutside σ P act y := by
  constructor
  · rintro ⟨x', y', o, hx, hy, hxo, hyo⟩
    exact ⟨⟨x', hx, o, hxo⟩, ⟨y', hy, o, hyo⟩⟩
  · rintro ⟨⟨x', hx, o, hxo⟩, ⟨y', hy, o', hyo⟩⟩
    refine ⟨x', y', o, hx, hy, hxo, ?_⟩
    rw [hyo, Subsingleton.elim o' o]

/-- **F — TWO POINTS ARE COMPOSED EXACTLY WHEN THEY SHARE AN ORBIT OR ARE JOINED THROUGH THE OUTSIDE.** -/
theorem composed_iff_joined_through_the_outside (x y : X) :
    Composed ρ σ x y ↔
      SameCycle (ρ * σ) x y ∨ JoinedThroughTheOutside σ (ρ * σ) (finalAct σ) x y := by
  rw [composed_iff, joined_iff_both_reach, onBoundary_iff_reaches_outside,
    onBoundary_iff_reaches_outside]

/-! ## §5 — capstone -/

/-- **F (capstone) — every return step deposits a closure.**

(i) At every stage a point crosses into the outside exactly when it is not a letter, by the return leg.
(ii) Reaching the outside is the generation's boundary.
(iii) The coherent return step's condition is that it deposits a closure, and a return step can deposit
two.
(iv) At the finished star a point is on a boundary closure exactly when its orbit reaches the outside, a
closure's out-end is within exactly when it is a closure, and composing is sharing an orbit or being
joined through the outside. -/
theorem every_return_step_deposits_a_closure :
    (∀ (σ : Perm X) (act : X → Bool) (x : X), (∃ o, crossAt σ act x = .inr o) ↔ act x = false) ∧
    (∀ (σ P : Perm X) (act : X → Bool) (x : X), Boundary P act x ↔ ReachesOutside σ P act x) ∧
    (∀ (σ P : Perm X) (act : X → Bool) (a : X),
      (¬ Boundary (P * swap a (σ a)) (withPair act a (σ a)) a ∨
        ¬ Boundary (P * swap a (σ a)) (withPair act a (σ a)) (σ a)) ↔ DepositsClosure σ P act a) ∧
    (Closure ex₂ (ex₂ * swap 0 (ex₂ 0)) (withPair (fun _ => false) 0 (ex₂ 0)) 0 ∧
      Closure ex₂ (ex₂ * swap 0 (ex₂ 0)) (withPair (fun _ => false) 0 (ex₂ 0)) (ex₂ 0)) ∧
    (∀ (ρ σ : Perm X) (x : X), OnBoundary ρ σ x ↔ ReachesOutside σ (ρ * σ) (finalAct σ) x) ∧
    (∀ (ρ σ : Perm X) (x : X), (cellOf ρ σ x).1 = true ∧
      ((cellOf ρ σ x).2 = true ↔ Closure σ (ρ * σ) (finalAct σ) x)) ∧
    (∀ (ρ σ : Perm X) (x y : X), Composed ρ σ x y ↔
      SameCycle (ρ * σ) x y ∨ JoinedThroughTheOutside σ (ρ * σ) (finalAct σ) x y) :=
  ⟨crossAt_out_iff, boundary_iff_reaches_outside, back_condition_iff_deposits,
   ⟨a_return_step_can_deposit_two.2.2.1, a_return_step_can_deposit_two.2.2.2⟩,
   onBoundary_iff_reaches_outside, cellOf_out_end, composed_iff_joined_through_the_outside⟩

/-! ## Axiom footprint -/

#print axioms crossAt_out_iff
#print axioms crossing_out_is_the_return_leg
#print axioms boundary_iff_reaches_outside
#print axioms back_condition_iff_deposits
#print axioms Coherent.back_of_deposits
#print axioms a_return_step_can_deposit_two
#print axioms onBoundary_iff_reaches_outside
#print axioms cellOf_out_end
#print axioms boundary_closure_steps_out_by_the_return_leg
#print axioms joined_iff_both_reach
#print axioms composed_iff_joined_through_the_outside
#print axioms every_return_step_deposits_a_closure

end RET.Convergence.EveryReturnStepDepositsAClosure
