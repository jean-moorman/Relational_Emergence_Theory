/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Architecture.DualPair: `DualPairRole`, the four cells of the closure cycle's register-typed
  structure (`ClosureCycleIsForcedAtEveryLevel.canonical`), with `registerHalfTurn` and `scaleHalfTurn`
  its two half-turns; and the leg reversal, which is on the poles the exchange `D ↔ S`, on the scopes the
  scope dual, and on the ruler's leg signs `projectionDual`

## The 2×2

`DualPairRole := ZMod 2 × ZMod 2`, carrying `dualPairCycle := ClosureCycleIsForcedAtEveryLevel.canonical`:
the first coordinate is the scale address, moved by `scaleHalfTurn` and kept by `registerHalfTurn`; the second
is the register face, moved by `registerHalfTurn` and kept by `scaleHalfTurn`. From the register-typed
structure alone: four cells, the two half-turns commute, none of the three moves fixes a cell, and the
two half-turns are the only ones typed against the two coordinates (`the_two_by_two`).

## One exchange on three carriers

`one_exchange_on_three_carriers`: the reversal of the arrow's two legs sends the pole of a leg to the pole
of the reversed leg — on the vertices `D ↔ S` (`TheTrinarysOnlyExchangeIsTheReversal.trinaryExchange`);
it is the scope dual on the poles' scopes (`DualScopeIsTheRegisterExchange.dualScope`); and it acts on
the legs' signs as `projectionDual`, the negation of the scale ruler
(`TheScaleDualIsTheLegReversal.legSignR_legSwap`). So the exchange of the two poles and the reflection
of the scale ruler are one exchange, the leg reversal; and on the cells it is the face move of
`registerHalfTurn`, under every identification of the legs with the two face values
(`leg_reversal_is_the_face_move`).
-/

import RET.Convergence.TheScaleDualIsTheLegReversal
import RET.Neuro.ClosureCycleIsForcedAtEveryLevel

namespace RET.Architecture.DualPair

open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)
open RET.Convergence.TheLegsForceTheDoubling (legSwap legSwap_no_fixed_point)
open RET.Convergence.TheScaleDualIsTheLegReversal (legVertex trinaryExchange_legVertex
  legSignR_legSwap scopeAt_legVertex_legSwap)
open RET.Convergence.TheTrinarysOnlyExchangeIsTheReversal (trinaryExchange)
open RET.Convergence.TheClosureCycleActsOnThePlane (legSignR)
open RET.Foundations.GroundedRoutes.Correspondences.MacroMicroProjectionOffset (projectionDual)
open RET.Neuro.ScopeIsIndexedByTheVertex (scopeAt)
open RET.Neuro.DualScopeIsTheRegisterExchange (dualScope)
open RET.Neuro.ClosureCycleIsForcedAtEveryLevel (RegisterTypedCycle canonical card_is_four
  half_turns_commute no_corner_is_a_weld cycle_is_unique twist)

/-! ## §1 — the 2×2 -/

/-- The four cells: scale address × register face. -/
abbrev DualPairRole : Type := ZMod 2 × ZMod 2

/-- The register-typed structure on the cells (`ClosureCycleIsForcedAtEveryLevel.canonical`). -/
def dualPairCycle : RegisterTypedCycle DualPairRole := canonical

/-- The register half-turn: moves the register face, keeps the scale address. -/
def registerHalfTurn : DualPairRole → DualPairRole := dualPairCycle.dual

/-- The radial half-turn: moves the scale address, keeps the register face. -/
def scaleHalfTurn : DualPairRole → DualPairRole := dualPairCycle.flex

/-- **F — the 2×2 from the register-typed structure.** Four cells; the two half-turns commute; none of
the three moves fixes a cell; and any register-typed structure on the same two coordinates has the same
two half-turns. -/
theorem the_two_by_two :
    Fintype.card DualPairRole = 4 ∧
    (∀ a, registerHalfTurn (scaleHalfTurn a) = scaleHalfTurn (registerHalfTurn a)) ∧
    (∀ a, scaleHalfTurn a ≠ a ∧ registerHalfTurn a ≠ a ∧ twist dualPairCycle a ≠ a) ∧
    (∀ C' : RegisterTypedCycle DualPairRole, (∀ x, C'.addr x = dualPairCycle.addr x) →
      (∀ x, C'.face x = dualPairCycle.face x) →
      ∀ a, C'.flex a = scaleHalfTurn a ∧ C'.dual a = registerHalfTurn a) :=
  ⟨card_is_four dualPairCycle ⟨(0, 0)⟩, half_turns_commute dualPairCycle,
   no_corner_is_a_weld dualPairCycle, fun C' ha hf a => cycle_is_unique dualPairCycle C' ha hf a⟩

/-- **F — each half-turn is an involution.** -/
theorem half_turns_involutive (a : DualPairRole) :
    registerHalfTurn (registerHalfTurn a) = a ∧ scaleHalfTurn (scaleHalfTurn a) = a :=
  ⟨dualPairCycle.dual_invol a, dualPairCycle.flex_invol a⟩

/-- **F — `registerHalfTurn` moves the face and keeps the address; `scaleHalfTurn` the reverse.** -/
theorem the_half_turns_are_register_typed (a : DualPairRole) :
    (registerHalfTurn a).1 = a.1 ∧ (registerHalfTurn a).2 = a.2 + 1 ∧
    (scaleHalfTurn a).1 = a.1 + 1 ∧ (scaleHalfTurn a).2 = a.2 :=
  ⟨dualPairCycle.dual_fixes_addr a, dualPairCycle.dual_moves_face a,
   dualPairCycle.flex_moves_addr a, dualPairCycle.flex_fixes_face a⟩

/-! ## §2 — the leg reversal on the poles, the scopes and the ruler -/

/-- **F — ONE EXCHANGE, THREE READINGS.** The leg reversal sends the pole of a leg to the pole of the
reversed leg (on the vertices, `D ↔ S`), is the scope dual on their scopes, and acts on the legs' signs
as `projectionDual`. -/
theorem one_exchange_on_three_carriers (l : Leg) :
    trinaryExchange (legVertex l) = legVertex (legSwap l) ∧
    scopeAt (legVertex (legSwap l)) = dualScope (scopeAt (legVertex l)) ∧
    legSignR (legSwap l) = projectionDual (legSignR l) :=
  ⟨trinaryExchange_legVertex l, scopeAt_legVertex_legSwap l, legSignR_legSwap l⟩

/-- **F — ON THE CELLS THE LEG REVERSAL IS THE REGISTER HALF-TURN'S FACE MOVE**, under every
identification of the two legs with the two face values: the reversed leg's face is the leg's face plus
one, which is what `registerHalfTurn` does to the face. -/
theorem leg_reversal_is_the_face_move (f : Leg ≃ ZMod 2) (l : Leg) (a : ZMod 2) :
    f (legSwap l) = f l + 1 ∧ (registerHalfTurn (a, f l)).2 = f (legSwap l) := by
  have hne : f (legSwap l) ≠ f l := fun h => legSwap_no_fixed_point l (f.injective h)
  have key : ∀ x y : ZMod 2, x ≠ y → x = y + 1 := by decide
  refine ⟨key _ _ hne, ?_⟩
  rw [(the_half_turns_are_register_typed (a, f l)).2.1]
  exact (key _ _ hne).symm

#print axioms the_two_by_two
#print axioms leg_reversal_is_the_face_move
#print axioms half_turns_involutive
#print axioms the_half_turns_are_register_typed
#print axioms one_exchange_on_three_carriers

end RET.Architecture.DualPair
