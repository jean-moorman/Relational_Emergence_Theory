/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCrossViewsAreTheArityTwoOperations — the three cross-views are the three elementary operations
  of arity two, `{D,B}`, `{B,S}`, `{D,S}`, the endpoint sets of the trinary edges `X_DB`, `X_BS`, `φ`;
  the reversal, acting on them through the septet exchange, swaps `{D,B}` and `{B,S}` and fixes
  `{D,S}`

## §1 — the type

  > `CrossView := {o : ElemOp // arity o = 2}`

`ElemOp` is the nonempty subsets of the trinary vertices (`ElementaryOperationsAreTheTrinarySubsets`).
Its arity-two members are exactly `opDB = {D,B}`, `opBS = {B,S}` and `discreteSpectralPair = {D,S}`
(`TheReversalSwapsTheTwoBridgeCouplingsAndFixesThePhase.crossviews_as_pairs`), so the type has three
elements (`card_crossView`, `crossView_cases`), named `xDB`, `xBS`, `xDS`. They are the endpoint sets
of the three edges joining distinct trinary vertices, `X_DB`, `X_BS` and `φ` (`ops_are_the_edge_ends`,
`the_trinary_edges`).

## §2 — the reversal on it

The septet exchange `opDual` applies the trinary exchange to every vertex an operation relates; on
vertices it is `TheTrinarysOnlyExchangeIsTheReversal.trinaryExchange`, the reversal
(`vertexDual_eq_trinaryExchange`). It preserves arity (`opDual_preserves_arity`), so it restricts to
the cross-views (`CrossView.reverse`), and there

  > **`reverse_swaps_and_fixes`** — `reverse xDB = xBS`, `reverse xBS = xDB`, `reverse xDS = xDS`,

with `xDS` its only fixed cross-view (`reverse_fixed_iff`). On the edges the same reversal carries
`X_DB`'s endpoints to `X_BS`'s and back and fixes `φ`'s (`endpoints_reversed`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheReversalSwapsTheTwoBridgeCouplingsAndFixesThePhase
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheCrossViewsAreTheArityTwoOperations

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex EdgeLabel endpoints)
open RET.Convergence.ElementaryOperationsAreTheTrinarySubsets
  (ElemOp arity opDual opDual_preserves_arity opDual_involutive discreteSpectralPair vertexDual)
open RET.Convergence.TheTrinarysOnlyExchangeIsTheReversal (trinaryExchange)
open RET.Convergence.TheReversalSwapsTheTwoBridgeCouplingsAndFixesThePhase
  (opDB opBS crossviews_as_pairs ops_are_the_edge_ends reverseEnds endpoints_reversed)

/-! ## §1 — the type -/

/-- The cross-views: the elementary operations of arity two. -/
abbrev CrossView : Type := {o : ElemOp // arity o = 2}

/-- `{D, B}`, the endpoint set of `X_DB`. -/
def CrossView.xDB : CrossView := ⟨opDB, (crossviews_as_pairs.2.2.2 opDB).2 (Or.inl rfl)⟩

/-- `{B, S}`, the endpoint set of `X_BS`. -/
def CrossView.xBS : CrossView := ⟨opBS, (crossviews_as_pairs.2.2.2 opBS).2 (Or.inr (Or.inl rfl))⟩

/-- `{D, S}`, the endpoint set of `φ`. -/
def CrossView.xDS : CrossView :=
  ⟨discreteSpectralPair, (crossviews_as_pairs.2.2.2 _).2 (Or.inr (Or.inr rfl))⟩

/-- Display a cross-view by its name (`Finset`'s own `Repr` is unsafe). -/
instance (priority := high) : Repr CrossView where
  reprPrec v _ :=
    if v = CrossView.xDB then "xDB" else if v = CrossView.xBS then "xBS" else "xDS"

/-- **F — every cross-view is one of the three.** -/
theorem crossView_cases (v : CrossView) :
    v = CrossView.xDB ∨ v = CrossView.xBS ∨ v = CrossView.xDS := by
  rcases (crossviews_as_pairs.2.2.2 v.val).1 v.property with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Subtype.ext h))

/-- **F — and the three are distinct.** -/
theorem crossViews_distinct :
    CrossView.xDB ≠ CrossView.xBS ∧ CrossView.xBS ≠ CrossView.xDS ∧
    CrossView.xDB ≠ CrossView.xDS := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — so there are three cross-views.** -/
theorem card_crossView : Fintype.card CrossView = 3 := by
  rw [Fintype.card_subtype]
  exact RET.Convergence.ElementaryOperationsAreTheTrinarySubsets.arity_grading.2.1

/-- **F — they are the endpoint sets of `X_DB`, `X_BS` and `φ`**, the three edges joining distinct
trinary vertices. -/
theorem crossViews_are_the_edge_ends :
    CrossView.xDB.val.val.image Subtype.val = {(endpoints .X_DB).1, (endpoints .X_DB).2} ∧
    CrossView.xBS.val.val.image Subtype.val = {(endpoints .X_BS).1, (endpoints .X_BS).2} ∧
    CrossView.xDS.val.val.image Subtype.val = {(endpoints .phi).1, (endpoints .phi).2} :=
  ops_are_the_edge_ends

/-! ## §2 — the reversal on it -/

/-- **F — the septet exchange acts on each vertex by the reversal `trinaryExchange`.** -/
theorem vertexDual_eq_trinaryExchange (v : Vertex) : vertexDual v = trinaryExchange v := by
  revert v; decide

/-- The reversal on the cross-views: the septet exchange, which preserves arity. -/
def CrossView.reverse (v : CrossView) : CrossView :=
  ⟨opDual v.val, (opDual_preserves_arity v.val).trans v.property⟩

/-- **F — it is an involution.** -/
theorem reverse_involutive (v : CrossView) : v.reverse.reverse = v :=
  Subtype.ext (opDual_involutive v.val)

/-- **F — THE REVERSAL SWAPS `xDB` AND `xBS` AND FIXES `xDS`.** -/
theorem reverse_swaps_and_fixes :
    CrossView.xDB.reverse = CrossView.xBS ∧ CrossView.xBS.reverse = CrossView.xDB ∧
    CrossView.xDS.reverse = CrossView.xDS :=
  ⟨Subtype.ext crossviews_as_pairs.1, Subtype.ext crossviews_as_pairs.2.1,
   Subtype.ext crossviews_as_pairs.2.2.1⟩

/-- **F — `xDS` is its only fixed cross-view.** -/
theorem reverse_fixed_iff (v : CrossView) : v.reverse = v ↔ v = CrossView.xDS := by
  obtain ⟨h1, h2, h3⟩ := reverse_swaps_and_fixes
  obtain ⟨d1, d2, d3⟩ := crossViews_distinct
  rcases crossView_cases v with rfl | rfl | rfl
  · rw [h1]; exact ⟨fun h => absurd h.symm d1, fun h => absurd h d3⟩
  · rw [h2]; exact ⟨fun h => absurd h d1, fun h => absurd h d2⟩
  · exact ⟨fun _ => rfl, fun _ => h3⟩

/-! ## §3 — capstone -/

/-- **F (capstone) — the cross-views are the arity-two operations.**

(i) There are three, `xDB = {D,B}`, `xBS = {B,S}`, `xDS = {D,S}`, the endpoint sets of `X_DB`, `X_BS`,
`φ`.
(ii) The septet exchange acts on vertices by the reversal `trinaryExchange`; on the cross-views it
swaps `xDB` and `xBS` and fixes `xDS`, its only fixed cross-view; on the edges it swaps the endpoints
of `X_DB` and `X_BS` and fixes `φ`'s. -/
theorem the_cross_views_are_the_arity_two_operations :
    Fintype.card CrossView = 3 ∧
    (∀ v : CrossView, v = CrossView.xDB ∨ v = CrossView.xBS ∨ v = CrossView.xDS) ∧
    (CrossView.xDB.val.val.image Subtype.val = {(endpoints .X_DB).1, (endpoints .X_DB).2} ∧
      CrossView.xBS.val.val.image Subtype.val = {(endpoints .X_BS).1, (endpoints .X_BS).2} ∧
      CrossView.xDS.val.val.image Subtype.val = {(endpoints .phi).1, (endpoints .phi).2}) ∧
    (∀ v : Vertex, vertexDual v = trinaryExchange v) ∧
    (CrossView.xDB.reverse = CrossView.xBS ∧ CrossView.xBS.reverse = CrossView.xDB ∧
      CrossView.xDS.reverse = CrossView.xDS) ∧
    (∀ v : CrossView, v.reverse = v ↔ v = CrossView.xDS) ∧
    (reverseEnds (endpoints .X_DB) = endpoints .X_BS ∧
      reverseEnds (endpoints .X_BS) = endpoints .X_DB ∧
      reverseEnds (endpoints .phi) = endpoints .phi) :=
  ⟨card_crossView, crossView_cases, crossViews_are_the_edge_ends, vertexDual_eq_trinaryExchange,
   reverse_swaps_and_fixes, reverse_fixed_iff, endpoints_reversed⟩

/-! ## Axiom footprint -/

#print axioms crossView_cases
#print axioms crossViews_distinct
#print axioms card_crossView
#print axioms crossViews_are_the_edge_ends
#print axioms vertexDual_eq_trinaryExchange
#print axioms reverse_involutive
#print axioms reverse_swaps_and_fixes
#print axioms reverse_fixed_iff
#print axioms the_cross_views_are_the_arity_two_operations

end RET.Convergence.TheCrossViewsAreTheArityTwoOperations
