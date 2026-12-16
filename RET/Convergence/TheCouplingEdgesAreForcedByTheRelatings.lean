/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCouplingEdgesAreForcedByTheRelatings — `EdgeLabel` and `TheCouplingsAreTheDerivedEdges.DerivedEdge`
  have equinumerous edges on every vertex pair (`pair_counts_agree`) and on the mirror
  (`mirror_pair_counts_agree`); each `EdgeLabel`, read through `bridge` and `label`, is a derived edge
  with its endpoints (`label_bridge_endpoints`); a pair is joined by an `EdgeLabel` exactly when it is
  joined by a derived edge (`shipped_edge_iff_derived_edge`)

## §1–§4 — the derived edges

The derived edges, their endpoints and the out-and-back's two iterates are
`TheCouplingsAreTheDerivedEdges` (`DerivedEdge`, `dEndpoints`, `cascadeSelf`, `derivedEdge_card`). Here:
at the ambient only the Nothing value is available (`at_the_ambient_only_nothing`); at each locus exactly
one loop reads the ambient closure (`one_ambient_reading_per_locus`); and the mediated step composes to
the ambient closure (`the_mediated_step_composes_to_the_ambient_closure`).

## §5 — the table is the derived multigraph

For every pair of vertices, the shipped edges with those endpoints and the derived edges with those
end-cells are equinumerous (`pair_counts_agree`), and likewise class by class, reading the shipped
labels through `CA0TwentyTwoBridge.bridge` and `TheoremProper.couplingToClass`, the derived edges through
`TheoremProper.kindClass` (`class_counts_agree`); since `couplingToClass = kindClass ∘ label`, the class
agreement reduces to the endpoint agreement `label_bridge_endpoints`. The mirror register agrees too (`mirror_pair_counts_agree`). Two edge
assignments with the same counts differ by a relabelling within each class.

## §6 — completeness from the derived edges

Any two distinct vertices are joined by a derived edge (`derived_skeleton_complete`), and a pair is
joined by a shipped edge exactly when it is joined by a derived one (`shipped_edge_iff_derived_edge`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
import RET.Convergence.TheCouplingsAreTheDerivedEdges
import RET.Convergence.CA0TwentyTwoBridge
import RET.Convergence.CA0MirrorGraph
import RET.Foundations.GroundedRoutes.CA0.TheoremProper
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheCouplingEdgesAreForcedByTheRelatings

open RET.Philosophy.PriorityFromInitiality (Source Sink Nothing nothing_self_relation_is_identity)
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
  (Cell ambientCell sourceCell sinkCell bridgeCell comp WithinStep Mediated ends ends_bijective)
open RET.Convergence.GPNStrongReturnFlow (GenC GenCQ ReturnRel fwdQ retQ fwdQ_retQ_id)
open RET.Convergence.SevenCouplingTower (TowerLevel)
open RET.Convergence.TheCouplingsAreTheDerivedEdges
  (Available LoopReading outAndBack outAndBack_idempotent outAndBack_ne_id cascadeSelf
   iterates_of_the_out_and_back LoopEdge DriveEdge StepEdge DerivedEdge dEndpoints derivedEdge_card
   loops_at_the_ambient)
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (EdgeLabel Vertex endpoints)
open RET.Foundations.GroundedRoutes.CA0.TheoremProper (CouplingClass couplingToClass kindClass)
open RET.Convergence.CA0TwentyTwoBridge (bridge)
open RET.Convergence.CA0MirrorGraph (mirrorEndpoints)

/-! ## §1–§4 — the derived edges (`TheCouplingsAreTheDerivedEdges`) -/

/-- **F (re-exported) — readings through the arrow's ends exist and are unique**: out of the source
and into the sink, at every carrier. -/
theorem readings_through_the_arrows_ends (β : Type) :
    (Nonempty (Source.{0} → β) ∧ ∀ f g : Source.{0} → β, f = g) ∧
    (Nonempty (β → Sink.{0}) ∧ ∀ f g : β → Sink.{0}, f = g) :=
  ⟨RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.readings_out_of_the_source β,
   RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.readings_into_the_sink β⟩

/-- **F (re-exported) — Nothing has exactly one self-relation, the identity.** -/
theorem the_ambient_has_one_self_relation :
    Nonempty (Nothing.{0} → Nothing.{0}) ∧ ∀ f : Nothing.{0} → Nothing.{0}, f = id :=
  ⟨⟨id⟩, nothing_self_relation_is_identity⟩

/-- **F — at the ambient only the Nothing value is available.** -/
theorem at_the_ambient_only_nothing (b : Bool) : Available ambientCell b ↔ b = false := by
  cases b <;> decide

/-- **F — at each locus exactly one loop reads the ambient closure.** -/
theorem one_ambient_reading_per_locus (loc : Cell) :
    Fintype.card {d : LoopReading loc // d.1 = ambientCell} = 1 := by
  revert loc; decide

/-- **F — the out-and-back's cell is the composite of the two leg cells, the ambient cell.** -/
theorem the_out_and_back_is_the_legs_composite : comp sourceCell sinkCell rfl = ambientCell := rfl

/-- **F — the one mediated step composes to the ambient closure**, which is the out-and-back. -/
theorem the_mediated_step_composes_to_the_ambient_closure :
    Mediated sourceCell sinkCell ∧ comp sourceCell sinkCell rfl = ambientCell := ⟨by decide, rfl⟩

/-! ## §5 — the table is the derived multigraph -/

/-- **F — PAIR BY PAIR.** For every pair of vertices, the shipped edges and the derived edges with
those endpoints are equinumerous. -/
theorem pair_counts_agree (u v : Vertex) :
    Fintype.card {e : EdgeLabel // endpoints e = (u, v)} =
      Fintype.card {d : DerivedEdge // dEndpoints d = (ends u, ends v)} := by
  revert v; revert u; decide

/-- **F — EACH SHIPPED EDGE'S LABELLED DERIVED EDGE HAS ITS ENDPOINTS.** Reading a `MultiGraph` edge
through `bridge` and `Architecture.CA0.label` gives a derived edge whose end cells are the cells of the
shipped edge's endpoints. -/
theorem label_bridge_endpoints (e : EdgeLabel) :
    dEndpoints (RET.Architecture.CA0.label (bridge e)) = (ends (endpoints e).1, ends (endpoints e).2) := by
  revert e; decide

/-- **F — class by class.** Both sides' classes are read off derived edges: the shipped side's through
`label ∘ bridge`, since `couplingToClass = kindClass ∘ label`. So this is not an agreement of two
independent classifications; given `label_bridge_endpoints`, its content is the endpoint agreement. -/
theorem class_counts_agree (u v : Vertex) (k : CouplingClass) :
    Fintype.card {e : EdgeLabel // endpoints e = (u, v) ∧ couplingToClass (bridge e) = k} =
      Fintype.card {d : DerivedEdge // dEndpoints d = (ends u, ends v) ∧ kindClass d = k} := by
  revert k; revert v; revert u; decide

/-- **F — the mirror register agrees**: reversing every shipped edge and every derived edge gives
equinumerous edges on every pair. -/
theorem mirror_pair_counts_agree (u v : Vertex) :
    Fintype.card {e : EdgeLabel // mirrorEndpoints e = (u, v)} =
      Fintype.card {d : DerivedEdge // Prod.swap (dEndpoints d) = (ends u, ends v)} := by
  revert v; revert u; decide

/-! ## §6 — completeness from the derived edges -/

/-- **F — any two distinct vertices are joined by a derived edge**, in one direction or the other. -/
theorem derived_skeleton_complete (u v : Vertex) (h : u ≠ v) :
    ∃ d : DerivedEdge, dEndpoints d = (ends u, ends v) ∨ dEndpoints d = (ends v, ends u) := by
  revert h; revert v; revert u; decide

/-- **F — a shipped edge joins a pair exactly when a derived edge does.** -/
theorem shipped_edge_iff_derived_edge (u v : Vertex) :
    (∃ e : EdgeLabel, endpoints e = (u, v)) ↔ ∃ d : DerivedEdge, dEndpoints d = (ends u, ends v) := by
  have h := pair_counts_agree u v
  constructor
  · rintro ⟨e, he⟩
    have hpos : 0 < Fintype.card {d : DerivedEdge // dEndpoints d = (ends u, ends v)} := by
      rw [← h]; exact Fintype.card_pos_iff.mpr ⟨⟨e, he⟩⟩
    obtain ⟨⟨d, hd⟩⟩ := Fintype.card_pos_iff.mp hpos
    exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩
    have hpos : 0 < Fintype.card {e : EdgeLabel // endpoints e = (u, v)} := by
      rw [h]; exact Fintype.card_pos_iff.mpr ⟨⟨d, hd⟩⟩
    obtain ⟨⟨e, he⟩⟩ := Fintype.card_pos_iff.mp hpos
    exact ⟨e, he⟩

/-! ## §7 — capstone -/

/-- **F (capstone).** -/
theorem the_coupling_edges_are_forced_by_the_relatings :
    (∀ b, Available ambientCell b ↔ b = false) ∧
    Fintype.card (LoopReading ambientCell) = 1 ∧
    (∀ loc : RET.Convergence.TheCouplingsAreTheDerivedEdges.Pos,
      Fintype.card (LoopReading loc.1) = Fintype.card Cell) ∧
    (∀ {α : Type} (L : TowerLevel) (q : GenCQ α), outAndBack L (outAndBack L q) = outAndBack L q) ∧
    (∀ {α : Type} (L : TowerLevel), outAndBack (α := α) L ≠ id) ∧
    (∀ {α : Type} (L : TowerLevel),
      Set.range (fun k : ℕ => (outAndBack (α := α) L)^[k]) = Set.range (cascadeSelf (α := α) L)) ∧
    Fintype.card DerivedEdge = 22 ∧
    (∀ u v : Vertex, Fintype.card {e : EdgeLabel // endpoints e = (u, v)} =
      Fintype.card {d : DerivedEdge // dEndpoints d = (ends u, ends v)}) ∧
    (∀ (u v : Vertex) (k : CouplingClass),
      Fintype.card {e : EdgeLabel // endpoints e = (u, v) ∧ couplingToClass (bridge e) = k} =
        Fintype.card {d : DerivedEdge // dEndpoints d = (ends u, ends v) ∧ kindClass d = k}) ∧
    (∀ u v : Vertex, Fintype.card {e : EdgeLabel // mirrorEndpoints e = (u, v)} =
      Fintype.card {d : DerivedEdge // Prod.swap (dEndpoints d) = (ends u, ends v)}) ∧
    (∀ u v : Vertex, u ≠ v →
      ∃ d : DerivedEdge, dEndpoints d = (ends u, ends v) ∨ dEndpoints d = (ends v, ends u)) :=
  ⟨at_the_ambient_only_nothing, loops_at_the_ambient,
   RET.Convergence.TheCouplingsAreTheDerivedEdges.loops_at_a_position,
   fun L q => outAndBack_idempotent L q, fun L => outAndBack_ne_id L,
   fun L => iterates_of_the_out_and_back L, derivedEdge_card, pair_counts_agree, class_counts_agree,
   mirror_pair_counts_agree, derived_skeleton_complete⟩

/-! ## Axiom footprint -/

#print axioms readings_through_the_arrows_ends
#print axioms the_ambient_has_one_self_relation
#print axioms at_the_ambient_only_nothing
#print axioms one_ambient_reading_per_locus
#print axioms the_mediated_step_composes_to_the_ambient_closure
#print axioms pair_counts_agree
#print axioms label_bridge_endpoints
#print axioms class_counts_agree
#print axioms mirror_pair_counts_agree
#print axioms derived_skeleton_complete
#print axioms shipped_edge_iff_derived_edge
#print axioms the_coupling_edges_are_forced_by_the_relatings

end RET.Convergence.TheCouplingEdgesAreForcedByTheRelatings
