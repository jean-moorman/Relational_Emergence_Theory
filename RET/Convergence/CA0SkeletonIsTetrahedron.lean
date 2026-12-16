/-
Copyright (c) 2026 RET program. GPL-3.0.

# CA0SkeletonIsTetrahedron — `phi`, the unique `D → S` edge, is the one edge whose endpoints' within-step
  is mediated (`isDerived_iff_phi`); without it the edges' underlying graph is K₄ minus `{D, S}`, and with
  it K₄, the tetrahedron 1-skeleton (`skeleton_is_tetrahedron`)

## `phi` and the classes

`CA0Geom.MultiGraph` draws `phi` as a `D → S` edge (1 of its 22), and `TheoremProper.fiber_phase = 0`.
These do not conflict: `phi` is a cell, and its class is global-collapse, not phase.

**What each coupling owns.** On the derived edges (`TheCouplingsAreTheDerivedEdges`) the one step
joining the two poles is mediated, its route through the bridge being the direct composite
(`the_pole_joining_step_is_mediated`), so no step joins the poles unmediated (`unmediated_pole_card`):
the phase class owns no derived edge (`TheoremProper.kindClass_ne_phase`, `fiber_phase`). The same step
is the one step composing to `ambientCell` (`carriesTheCollapse_iff_mediated`, `collapse_card`): the
global-collapse class owns it (`fiber_global_collapsed`). The multigraph draws that edge as `phi`, the
unique `D → S` cell (`CA0TwentyTwoBridge.phi_unique_DS`), and the bridge sends it to the taxonomy's
collapse cell (`collapse_only_via_phi`).

Here `phi` is stratified as the unique DERIVED edge (`IsDerived`, `derived_card`,
`generator_card`). An edge is derived when the within-step between its endpoints' relatings is
mediated (`TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.Mediated`): its endpoints meet within only
through a third relating, and the route through it is the direct composite
(`the_route_through_the_bridge_is_the_direct_one`). `isDerived_iff_mediated` states it.

## The unlock: the skeleton theorems

At GENERATOR grade the underlying simple graph is K₄ minus exactly the {D, S} pair
(`gen_DS_missing`, `gen_others_present`) — the discrete–spectral pair is the one pair with no
generating edge, and D reaches S only through the bridge vertex (`gen_bridge_path`). Adding the
derived edge completes it (`derived_edge_completes`, `skeleton_complete`): the full element-grade
skeleton is the complete graph on {D, B, S, A} — **the tetrahedron 1-skeleton**
(`skeleton_is_tetrahedron`: 4 vertices = tetra V, 12 ordered adjacent pairs = 2 × tetra E, welded
to the shipped `JitterbugHalfSystolePassage.Platonic` inventory).

**`phi` completes the tetrahedron through the bridge**: the one missing pair is `{D, S}`, and the
edge that closes it is `phi`, whose endpoints meet within only through `B`.

The decorated inventory, all theorem-grade (`pair_multiplicities`, `loop_card`): K₄ with per-pair
edge multiplicities (D,B):1 (D,S):1 (B,S):1 (A,D):2 (A,B):2 (A,S):2 — 9 directed edges — plus 13
self-loops (9 internal + 4 IRC) and the GCC as vertex-A datum (the mirror register's one-locus
compression, `CA0MirrorGraph`). This lands the "decorated tetrahedron" identification the
2026-07-28 audit graded ABSENT: the K₄ statement is now unconditional at element grade, and its
generator-grade qualification (K₄ ∖ {D,S}, bridge-completed) is stated rather than hidden.

## What is proved

0-sorry, no `native_decide`: the generator/derived stratification, computed from the endpoints'
relatings, and its counts (21/1); the generator skeleton (K₄ minus exactly {D,S}; the bridge path);
the completion and the complete element-grade skeleton; that every two distinct vertices' relatings
are related (`relatings_are_pairwise_related`); the tetrahedron cardinality weld to the shipped
`Platonic` inventory; the decoration inventory (pair multiplicities, loop count); and the phase and
global-collapse fibres (re-exporting `fiber_phase`, `fiber_global_collapsed`, `collapse_only_via_phi`).
-/

import RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph
import RET.Foundations.GroundedRoutes.CA0.TheoremProper
import RET.Convergence.CA0TwentyTwoBridge
import RET.Convergence.JitterbugHalfSystolePassage
import RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
import RET.Convergence.TheCouplingEdgesAreForcedByTheRelatings
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.CA0SkeletonIsTetrahedron

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (EdgeLabel Vertex endpoints)
open RET.Foundations.GroundedRoutes.CA0.TheoremProper
  (couplingToClass fiber_phase fiber_global_collapsed)
open RET.Foundations.GroundedRoutes.CA0.CouplingsAsRelationKinds (couplingToRelationKind)
open RET.Convergence.CA0TwentyTwoBridge (bridge collapse_only_via_phi phi_unique_DS)
open RET.Convergence.JitterbugHalfSystolePassage (Platonic PolyCount)
open RET.Architecture.CA0 (Coupling)

/-! ## §1 — the one edge whose endpoints' within-step is mediated -/

open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds (ends Mediated WithinStep Related)

/-- The derived-edge stratification: an edge is **derived** when the within-step between its
endpoints' relatings is mediated. -/
def IsDerived (e : EdgeLabel) : Bool :=
  decide (WithinStep (ends (endpoints e).1) (ends (endpoints e).2) ∧
    Mediated (ends (endpoints e).1) (ends (endpoints e).2))

/-- **F — an edge is derived exactly when its endpoints' within-step is mediated.** -/
theorem isDerived_iff_mediated (e : EdgeLabel) :
    IsDerived e = true ↔
      (WithinStep (ends (endpoints e).1) (ends (endpoints e).2) ∧
        Mediated (ends (endpoints e).1) (ends (endpoints e).2)) := by
  unfold IsDerived; exact decide_eq_true_iff

/-- **F — the derived edge is `phi`, and only `phi`.** -/
theorem isDerived_iff_phi (e : EdgeLabel) : IsDerived e = true ↔ e = .phi := by
  revert e; decide

/-- **F — exactly one derived edge.** -/
theorem derived_card :
    (Finset.univ.filter fun e : EdgeLabel => IsDerived e = true).card = 1 := by decide

/-- **F — 21 generators.** The generator-grade count of the phase class is 0 — `fiber_phase`'s
statement, now visible on the edge presentation. -/
theorem generator_card :
    (Finset.univ.filter fun e : EdgeLabel => IsDerived e = false).card = 21 := by decide

/-! ## §2 — the underlying skeletons, generator-grade and element-grade -/

/-- Element-grade adjacency: some edge (any of the 22) realizes the pair, in either direction. -/
def Adj (u v : Vertex) : Prop :=
  u ≠ v ∧ ∃ e : EdgeLabel, endpoints e = (u, v) ∨ endpoints e = (v, u)

instance (u v : Vertex) : Decidable (Adj u v) := by unfold Adj; infer_instance

/-- Generator-grade adjacency: some GENERATOR (derived edge excluded) realizes the pair. -/
def GenAdj (u v : Vertex) : Prop :=
  u ≠ v ∧ ∃ e : EdgeLabel, IsDerived e = false ∧ (endpoints e = (u, v) ∨ endpoints e = (v, u))

instance (u v : Vertex) : Decidable (GenAdj u v) := by unfold GenAdj; infer_instance

/-- **F — at generator grade, exactly the discrete–spectral pair is missing.** -/
theorem gen_DS_missing : ¬ GenAdj Vertex.D Vertex.S := by decide

/-- **F — every other pair is generator-adjacent**: the generator skeleton is K₄ ∖ {D,S}. -/
theorem gen_others_present : ∀ u v : Vertex, u ≠ v →
    ¬((u = Vertex.D ∧ v = Vertex.S) ∨ (u = Vertex.S ∧ v = Vertex.D)) → GenAdj u v := by
  decide

/-- **F — D reaches S through the bridge vertex**: the two-step generator path `D → B → S` exists.
`phi` joins the same two vertices. -/
theorem gen_bridge_path : GenAdj Vertex.D Vertex.B ∧ GenAdj Vertex.B Vertex.S := by decide

/-- **F — the derived edge completes the missing pair.** -/
theorem derived_edge_completes : Adj Vertex.D Vertex.S := by decide

/-- **F — THE SKELETON IS COMPLETE at element grade**: every pair of distinct vertices is
adjacent — the underlying simple graph of the CA-0 multigraph is K₄. Any two distinct vertices are
joined by a derived edge (`TheCouplingEdgesAreForcedByTheRelatings.derived_skeleton_complete`), and a
pair is joined by a shipped edge exactly when it is joined by a derived one
(`shipped_edge_iff_derived_edge`). -/
theorem skeleton_complete : ∀ u v : Vertex, u ≠ v → Adj u v := by
  intro u v h
  refine ⟨h, ?_⟩
  obtain ⟨d, hd | hd⟩ :=
    RET.Convergence.TheCouplingEdgesAreForcedByTheRelatings.derived_skeleton_complete u v h
  · obtain ⟨e, he⟩ :=
      (RET.Convergence.TheCouplingEdgesAreForcedByTheRelatings.shipped_edge_iff_derived_edge u v).mpr
        ⟨d, hd⟩
    exact ⟨e, Or.inl he⟩
  · obtain ⟨e, he⟩ :=
      (RET.Convergence.TheCouplingEdgesAreForcedByTheRelatings.shipped_edge_iff_derived_edge v u).mpr
        ⟨d, hd⟩
    exact ⟨e, Or.inr he⟩

/-- **F — and every two distinct vertices' relatings are related**: they compose one way or the
other, or are the two composites of one pair. From the relatings alone, with no edge consulted. -/
theorem relatings_are_pairwise_related (u v : Vertex) (h : u ≠ v) : Related (ends u) (ends v) :=
  RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.cells_are_pairwise_related _ _
    (fun he => h (RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.ends_bijective.1 he))

/-! ## §3 — the tetrahedron weld -/

/-- **F — the skeleton IS the tetrahedron 1-skeleton**, welded to the shipped Platonic inventory:
4 vertices = the tetrahedron's vertex count, and 12 ordered adjacent pairs = 2 × the tetrahedron's
edge count 6. -/
theorem skeleton_is_tetrahedron :
    Fintype.card Vertex = Platonic.tetra.count.V ∧
    (Finset.univ.filter fun p : Vertex × Vertex => Adj p.1 p.2).card
      = 2 * Platonic.tetra.count.E := by
  constructor
  · decide
  · decide

/-! ## §4 — the decoration inventory (the "decorated tetrahedron", theorem-grade) -/

/-- **F — per-pair directed-edge multiplicities**: (D,B) 1 · (B,S) 1 · (D,S) 1 · (A,D) 2 ·
(A,B) 2 · (A,S) 2 — nine directed edges over the six skeleton pairs (σ ∥ I doubling the three
ambient pairs). -/
theorem pair_multiplicities :
    (Finset.univ.filter fun e : EdgeLabel => endpoints e = (Vertex.D, Vertex.B)).card = 1 ∧
    (Finset.univ.filter fun e : EdgeLabel => endpoints e = (Vertex.B, Vertex.S)).card = 1 ∧
    (Finset.univ.filter fun e : EdgeLabel => endpoints e = (Vertex.D, Vertex.S)).card = 1 ∧
    (Finset.univ.filter fun e : EdgeLabel => endpoints e = (Vertex.A, Vertex.D)).card = 2 ∧
    (Finset.univ.filter fun e : EdgeLabel => endpoints e = (Vertex.A, Vertex.B)).card = 2 ∧
    (Finset.univ.filter fun e : EdgeLabel => endpoints e = (Vertex.A, Vertex.S)).card = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **F — thirteen self-loops** (9 internal + 4 IRC) decorate the four vertices. -/
theorem loop_card :
    (Finset.univ.filter fun e : EdgeLabel => (endpoints e).1 = (endpoints e).2).card = 13 := by
  decide

/-! ## §5 — the phase and global-collapse fibres -/

/-- **F (assembled).** The phase fibre is `0` and the global-collapse fibre `1`, each a count of
derived edges (`TheoremProper.fiber_phase`, `fiber_global_collapsed`), and the bridge carries the
multigraph's `phi` exactly onto the collapse cell. -/
theorem the_phase_and_collapse_fibres :
    (Finset.univ.filter fun c : Coupling => couplingToClass c = .phase).card = 0 ∧
    (Finset.univ.filter fun c : Coupling => couplingToClass c = .globalCollapsed).card = 1 ∧
    (∀ e : EdgeLabel, couplingToRelationKind (bridge e) = .globalCollapse ↔ e = .phi) :=
  ⟨fiber_phase, fiber_global_collapsed, collapse_only_via_phi⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — `phi` and the tetrahedron 1-skeleton.**

(i) 21 edges whose endpoints' within-step is unmediated + 1 derived edge; the derived edge is the unique `D → S` cell
(`phi_unique_DS`, reused), realizing the composite through the bridge.
(ii) Phase fibre 0 ∧ collapse fibre 1 (each a count of derived edges) ∧ the bridge maps the
derived edge onto the collapse cell.
(iii) The generator skeleton is K₄ minus exactly the discrete–spectral pair, which connects
through the bridge vertex; the derived edge completes it.
(iv) The element-grade skeleton is complete: CA-0's underlying simple graph is K₄ — the
tetrahedron 1-skeleton (4 vertices, 6 pairs, welded to the shipped Platonic inventory), decorated
by 9 directed edges (multiplicities 1,1,1,2,2,2) and 13 self-loops, with the GCC as the vertex-A
datum. The coupling architecture's own body-skeleton is the tetrahedron, closed by its bridge. -/
theorem phi_completes_the_tetrahedron :
    ((Finset.univ.filter fun e : EdgeLabel => IsDerived e = false).card = 21 ∧
      (Finset.univ.filter fun e : EdgeLabel => IsDerived e = true).card = 1) ∧
    ((Finset.univ.filter fun c : Coupling => couplingToClass c = .phase).card = 0 ∧
      (Finset.univ.filter fun c : Coupling => couplingToClass c = .globalCollapsed).card = 1) ∧
    (¬ GenAdj Vertex.D Vertex.S ∧ (GenAdj Vertex.D Vertex.B ∧ GenAdj Vertex.B Vertex.S) ∧
      Adj Vertex.D Vertex.S) ∧
    (∀ u v : Vertex, u ≠ v → Adj u v) ∧
    (Fintype.card Vertex = Platonic.tetra.count.V ∧
      (Finset.univ.filter fun p : Vertex × Vertex => Adj p.1 p.2).card
        = 2 * Platonic.tetra.count.E) :=
  ⟨⟨generator_card, derived_card⟩,
   ⟨fiber_phase, fiber_global_collapsed⟩,
   ⟨gen_DS_missing, gen_bridge_path, derived_edge_completes⟩,
   skeleton_complete, skeleton_is_tetrahedron⟩

/-! ## Axiom footprint -/

#print axioms derived_card
#print axioms generator_card
#print axioms gen_DS_missing
#print axioms gen_others_present
#print axioms gen_bridge_path
#print axioms derived_edge_completes
#print axioms skeleton_complete
#print axioms skeleton_is_tetrahedron
#print axioms pair_multiplicities
#print axioms loop_card
#print axioms the_phase_and_collapse_fibres
#print axioms phi_completes_the_tetrahedron

end RET.Convergence.CA0SkeletonIsTetrahedron
