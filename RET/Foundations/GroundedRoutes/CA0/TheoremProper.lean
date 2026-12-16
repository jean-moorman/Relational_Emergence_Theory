/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.CA0.TheoremProper — `couplingToClass` is `kindClass ∘ label`: the
  class of a name is the kind of the derived edge it labels, and each class's fibre is that kind's
  count of derived edges

`kindClass` reads a class off a derived edge (`TheCouplingsAreTheDerivedEdges`): a loop reading
`ambientCell` is intrinsic-recursive, a loop reading a position internal, a drive with index `false`
granular-ambient and with index `true` integration; a step joining `sourceCell` to `sinkCell` unmediated
is phase (tested first), a step composing to `ambientCell` global-collapsed, and any other step
cross-view. No edge has class `phase` (`kindClass_ne_phase`); the proof uses that the step from
`sourceCell` to `sinkCell` is mediated (`TheCouplingsAreTheDerivedEdges.the_pole_joining_step_is_mediated`).

`couplingToClass := kindClass ∘ label` (`Architecture.CA0.label`). Each fibre is a count of derived
edges (`fiber_*`): `card Pos * card Pos` internal, `card Pos` granular-ambient and integration, the two
unmediated steps cross-view, none phase, `card Cell` intrinsic-recursive, the one collapsing step
global-collapsed; the seven fibres sum to `card Coupling` (`fibres_sum`).
-/

import RET.Architecture.CA0
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.DeriveFintype

namespace RET.Foundations.GroundedRoutes.CA0.TheoremProper

open RET.Architecture.CA0 (Coupling label card_filter_label card_eq_derived)
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
  (Cell ambientCell sourceCell sinkCell Mediated)
open RET.Convergence.TheCouplingsAreTheDerivedEdges
  (DerivedEdge Pos stepComposite IsIntrinsic IsInternal IsGranular IsIntegration IsCrossView
   IsMediatedStep pos_card intrinsic_card internal_card granular_card integration_card
   crossView_card mediated_card derivedEdge_card carriesTheCollapse_iff_mediated)

/-! ## §1 — the seven classes, and the class of a derived edge -/

/-- The seven classes. -/
inductive CouplingClass
  | globalCollapsed
  | internal
  | granularAmbient
  | crossView
  | integration
  | phase
  | intrinsicRecursive
deriving DecidableEq, Repr, Fintype

theorem coupling_class_card : Fintype.card CouplingClass = 7 := by decide

/-- The class of a derived edge, read off its data. -/
def kindClass : DerivedEdge → CouplingClass
  | .inl ⟨_, d⟩ => if d.1 = ambientCell then .intrinsicRecursive else .internal
  | .inr (.inl (_, false)) => .granularAmbient
  | .inr (.inl (_, true)) => .integration
  | .inr (.inr s) =>
      if s.1 = (sourceCell, sinkCell) ∧ ¬ Mediated s.1.1 s.1.2 then .phase
      else if stepComposite s = ambientCell then .globalCollapsed
      else .crossView

/-- **F — no derived edge has class `phase`**: the only step `kindClass` could class `phase` joins
`sourceCell` to `sinkCell` unmediated, and that step is mediated. -/
theorem kindClass_ne_phase (d : DerivedEdge) : kindClass d ≠ .phase := by
  rcases d with ⟨_, ⟨r, _⟩⟩ | (⟨_, v⟩ | s)
  · simp only [kindClass]; split_ifs <;> simp
  · cases v <;> simp [kindClass]
  · simp only [kindClass]
    split_ifs with h1 h2
    · exact absurd (RET.Convergence.TheCouplingsAreTheDerivedEdges.the_pole_joining_step_is_mediated
        s h1.1).1 h1.2
    · simp
    · simp

theorem kindClass_intrinsic_iff (d : DerivedEdge) :
    kindClass d = .intrinsicRecursive ↔ IsIntrinsic d := by revert d; decide
theorem kindClass_internal_iff (d : DerivedEdge) :
    kindClass d = .internal ↔ IsInternal d := by revert d; decide
theorem kindClass_granular_iff (d : DerivedEdge) :
    kindClass d = .granularAmbient ↔ IsGranular d := by revert d; decide
theorem kindClass_integration_iff (d : DerivedEdge) :
    kindClass d = .integration ↔ IsIntegration d := by revert d; decide
theorem kindClass_crossView_iff (d : DerivedEdge) :
    kindClass d = .crossView ↔ IsCrossView d := by revert d; decide
theorem kindClass_globalCollapsed_iff (d : DerivedEdge) :
    kindClass d = .globalCollapsed ↔ IsMediatedStep d := by revert d; decide

/-! ## §2 — the class of a name -/

/-- The class of a name: the class of the derived edge it labels. -/
def couplingToClass (c : Coupling) : CouplingClass := kindClass (label c)

/-! ## §3 — the fibres are counts of derived edges -/

theorem fiber_internal :
    (Finset.univ.filter (fun c : Coupling => couplingToClass c = .internal)).card = 9 := by
  rw [card_filter_label (fun c => couplingToClass c = .internal) IsInternal
    (fun c => kindClass_internal_iff (label c)), internal_card,
    pos_card]; rfl

theorem fiber_granular_ambient :
    (Finset.univ.filter (fun c : Coupling => couplingToClass c = .granularAmbient)).card = 3 := by
  rw [card_filter_label (fun c => couplingToClass c = .granularAmbient) IsGranular
    (fun c => kindClass_granular_iff (label c)), granular_card,
    pos_card]; rfl

theorem fiber_cross_view :
    (Finset.univ.filter (fun c : Coupling => couplingToClass c = .crossView)).card = 2 := by
  rw [card_filter_label (fun c => couplingToClass c = .crossView) IsCrossView
    (fun c => kindClass_crossView_iff (label c)), crossView_card]

theorem fiber_integration :
    (Finset.univ.filter (fun c : Coupling => couplingToClass c = .integration)).card = 3 := by
  rw [card_filter_label (fun c => couplingToClass c = .integration) IsIntegration
    (fun c => kindClass_integration_iff (label c)),
    integration_card, pos_card]; rfl

/-- **F — the phase fibre is empty**, because no derived edge has class `phase`. -/
theorem fiber_phase :
    (Finset.univ.filter (fun c : Coupling => couplingToClass c = .phase)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _
  exact kindClass_ne_phase (label c)

theorem fiber_intrinsic_recursive :
    (Finset.univ.filter (fun c : Coupling => couplingToClass c = .intrinsicRecursive)).card = 4 := by
  rw [card_filter_label (fun c => couplingToClass c = .intrinsicRecursive) IsIntrinsic
    (fun c => kindClass_intrinsic_iff (label c)), intrinsic_card]
  rfl

theorem fiber_global_collapsed :
    (Finset.univ.filter (fun c : Coupling => couplingToClass c = .globalCollapsed)).card = 1 := by
  rw [card_filter_label (fun c => couplingToClass c = .globalCollapsed) IsMediatedStep
    (fun c => kindClass_globalCollapsed_iff (label c)),
    mediated_card]

/-- **F — the seven fibres sum to the number of names.** -/
theorem fibres_sum :
    (Finset.univ.filter (fun c : Coupling => couplingToClass c = .internal)).card +
      (Finset.univ.filter (fun c : Coupling => couplingToClass c = .granularAmbient)).card +
      (Finset.univ.filter (fun c : Coupling => couplingToClass c = .crossView)).card +
      (Finset.univ.filter (fun c : Coupling => couplingToClass c = .integration)).card +
      (Finset.univ.filter (fun c : Coupling => couplingToClass c = .phase)).card +
      (Finset.univ.filter (fun c : Coupling => couplingToClass c = .intrinsicRecursive)).card +
      (Finset.univ.filter (fun c : Coupling => couplingToClass c = .globalCollapsed)).card =
      Fintype.card Coupling := by
  rw [fiber_internal, fiber_granular_ambient, fiber_cross_view, fiber_integration, fiber_phase,
    fiber_intrinsic_recursive, fiber_global_collapsed, card_eq_derived, derivedEdge_card]

/-! ## §4 — capstone -/

/-- **F (capstone).** The class of a name is the class of the derived edge it labels; the fibres are
`9, 3, 2, 3, 0, 4, 1`, each a count of derived edges, and they sum to the number of names, `22`. -/
theorem CA0_TheoremProper :
    Fintype.card Coupling = 22
    ∧ (∀ c : Coupling, couplingToClass c = kindClass (label c))
    ∧ (∀ d : DerivedEdge, kindClass d ≠ .phase)
    ∧ (Finset.univ.filter (fun c : Coupling => couplingToClass c = .internal)).card = 9
    ∧ (Finset.univ.filter (fun c : Coupling => couplingToClass c = .granularAmbient)).card = 3
    ∧ (Finset.univ.filter (fun c : Coupling => couplingToClass c = .crossView)).card = 2
    ∧ (Finset.univ.filter (fun c : Coupling => couplingToClass c = .integration)).card = 3
    ∧ (Finset.univ.filter (fun c : Coupling => couplingToClass c = .phase)).card = 0
    ∧ (Finset.univ.filter (fun c : Coupling => couplingToClass c = .intrinsicRecursive)).card = 4
    ∧ (Finset.univ.filter (fun c : Coupling => couplingToClass c = .globalCollapsed)).card = 1 :=
  ⟨by rw [card_eq_derived, derivedEdge_card], fun _ => rfl, kindClass_ne_phase,
   fiber_internal, fiber_granular_ambient, fiber_cross_view, fiber_integration, fiber_phase,
   fiber_intrinsic_recursive, fiber_global_collapsed⟩

#print axioms kindClass_ne_phase
#print axioms fiber_internal
#print axioms fiber_granular_ambient
#print axioms fiber_cross_view
#print axioms fiber_integration
#print axioms fiber_phase
#print axioms fiber_intrinsic_recursive
#print axioms fiber_global_collapsed
#print axioms fibres_sum
#print axioms CA0_TheoremProper

end RET.Foundations.GroundedRoutes.CA0.TheoremProper
