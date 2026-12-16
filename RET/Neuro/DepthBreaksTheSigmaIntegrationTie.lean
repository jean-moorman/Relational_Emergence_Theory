/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.DepthBreaksTheSigmaIntegrationTie — the section and the cascade are separated by
  COMPOSITION DEPTH: one factor against two; depth is a coupling datum
  because the mirror preserves it; and the depth difference is exactly the gluing floor against
  generation, so the tie-break is a derivation and not a matched naming

## ⚠ RETRACTED 2026-09-13 — composition depth as the tie-break

The tie-break below reads integration's cells as the two-cell list
`cascadeComposite := [sigma_D, phi]`, taking the factor count of `gcc ∘ granular` as the integration
coupling's own composition depth. That reads integration as defined from GCC and granular. All seven
couplings are primitive: integration's own cells are `I_D`, `I_B`, `I_S`
(`WhichCellsALevelOwns.cellsOf .integration`), each one edge. `integration = gcc ∘ granular` is the
radial presentation of the return collapse, derived in every return realization
(`TheReturnIsRealizedOnTheCover.the_radial_presentation_in_every_return_realization`), not a clause of
the coupling quotient, on which no integration output is a collapse output
(`GPNStrongFullCouplingLaws.integrationF_ne_gccF`). So `cascadeComposite` is not integration's
composite, and `the_depths_differ` does not separate the two couplings.

Every theorem below remains true as a statement about the two lists and the cited facts; what is
withdrawn is its role as the separator of granular and integration. The two couplings are separated
in the passage: by scope (`CanonicalCouplingOrder.the_meta_trinary`: finite-exact against
limit-only), by generativity (`OnlyTheCascadeGenerates.generative_iff_integration`), and by face
(`TheSinkReadingIsTheSourceReading.the_flow_face_loses_nothing` against
`TheSinkReadingIsTheSourceReading.sinkReading_radialDisp`).

## What this replaced (retracted above)

`WhichCellsALevelOwns` joins the passage's seven couplings to the taxonomy's seven classes, and the
cell fiber pins five of them. The remaining two — `granular` and `integration` — provably cannot be
pinned by the cell presentation: their cells are parallel (`endpoints I_D = endpoints sigma_D`), so
fiber, endpoints and span all agree (`the_pair_shares_every_endpoint_invariant`).

That module broke the tie with **composedness**, presented as *"two independently shipped facts"*:
the taxonomy's relation kinds (`σ_* ↦ .pointing`, `I_* ↦ .composedCorrespondence`) and the
composition `integration = gcc ∘ granular`, then stated as a quotient clause; it is now derived as the
radial presentation of the return collapse
(`TheReturnIsRealizedOnTheCover.the_radial_presentation_in_every_return_realization`). But
`couplingToRelationKind` is a definition by cases over constructor names in its own module, so one of
the two "facts" is a **naming**, and matching a naming to a law is weaker than the module presented it
as being.

## The replacement: depth, which is derived on both counts

**Depth is licensed as a COUPLING datum, and orientation is not.**
`DepthDescendsOrientationDoesNot` derives the criterion — a property belongs to a coupling exactly
when the mirror leaves it alone, because a coupling is what its forward and mirror faces agree on
(`MirrorFaceReconciliation.forward_meets_mirror`). Orientation fails: it is the mirror's own
character, `orient (k+1) = −orient k`. Depth passes: the mirror reverses a composite, permuting its
factors without creating or destroying any, so the count survives (`mirror_preserves_depth`). So
*"this coupling's depth"* has an answer where *"this coupling's orientation"* has none.

**And the two lists' lengths are computed, not assigned.** That module's own docstring names
the composites and computes none of them: *"the composites in the architecture are two-factor (a
phase edge over two cross-views, **an integration over a section and a collapse**)"*. This module
computes them.

  * the **section** is one factor. `granularF` is a single quotient operation, and it conserves
    everything — `transmit s = s` — so it composes nothing.
  * the **two-cell list** is the section's `σ` and the collapse's `phi` — `phi` being the **unique**
    cell of the collapse class (`CA0TwentyTwoBridge.collapse_only_via_phi`).

`depth sectionComposite = 1`, `depth cascadeComposite = 2`, and they differ.

**Why the endpoint invariants could not see it.** Depth is a count of factors and endpoints are the
ends of a path; composing the section with an *identification* — the collapse is the vertex-`A` datum,
not a movement — leaves the ends where they were. So the parallelism `endpoints I_D = endpoints
sigma_D` is what a two-factor composite through a collapse *looks like* from the endpoints, and
`depth_separates_where_endpoints_cannot` states the two side by side: three endpoint invariants agree
and the depth differs.

**And the difference is the one the CD ladder makes.** `IntegrationCouplingDepthLadder`: content at
the gluing floor (depth ≤ 2) is associative and pairwise-reconstructible — which is exactly what a
faithful section is, since it conserves everything — while generation appears at depth 3 as the
associator, *"irreducibly three-way content, NOT reconstructible from pairwise products"*. So the
factor-count difference is not a bookkeeping artefact; it is the gluing/generation split.

**The passage side's separator is itself derived.** `OnlyTheCascadeGenerates.generative_iff_integration`
decides `Generative` uniquely onto the cascade over all seven couplings, from the passage graph and
the shipped scope function, with the predicate naming no coupling; in every return realization the
generative coupling's output is the collapse of the section's output
(`TheReturnIsRealizedOnTheCover.the_radial_presentation_in_every_return_realization`), and on the cover
realization in particular (`TheReturnIsRealizedOnTheCover.the_radial_presentation_on_the_cover`).

## What is proved

F (0-sorry, no `native_decide`, this module): the two lists and their lengths; depth's
mirror-invariance and orientation's failure, re-exported as the bearer license; that the pair's three
endpoint invariants agree while the depths differ; the uniqueness of the collapse class's cell; the
section's conservation and the collapse's annihilation; the gluing floor and the depth-3 associator;
that `Generative` is decided uniquely onto the cascade; and the integration's output on the cover
realization as the collapse of the section's output.

`cascadeComposite` is a two-cell list whose second cell is the unique cell of the collapse class; no
theorem of this module relates it to the integration coupling (header). `couplingToClass` and
`couplingToRelationKind` are definitions by cases over constructor names, and no theorem of this module
consumes `couplingToRelationKind`. `depth` is computed for the two lists only.

No domain term occurs in any statement.
-/

import RET.Neuro.WhichCellsALevelOwns
import RET.Neuro.DepthDescendsOrientationDoesNot
import RET.Convergence.OnlyTheCascadeGenerates
import RET.Convergence.IntegrationCouplingDepthLadder
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.DepthBreaksTheSigmaIntegrationTie

open RET.Convergence.CanonicalCouplingOrder (Coupling)
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (EdgeLabel Vertex endpoints)
open RET.Neuro.DepthDescendsOrientationDoesNot
  (Composite depth mirrorComposite mirror_preserves_depth mirrorComposite_involutive
   orientation_is_not_mirror_invariant orientation_flips_under_the_mirror)
open RET.Neuro.WhichCellsALevelOwns
  (cellsOf classOfCoupling the_pair_shares_every_endpoint_invariant the_arbor_cells)
open RET.Neuro.IndividuationTypesAreSeven (viewsOf)
open RET.Convergence.CA0TwentyTwoBridge (bridge collapse_only_via_phi)
open RET.Convergence.OnlyTheCascadeGenerates
  (Generative generative_iff_integration deposit_alone_is_decisive
   the_section_conserves the_collapse_annihilates)
open RET.Convergence.TheReturnIsRealizedOnTheCover (coverQ the_radial_presentation_on_the_cover)

/-! ## §1 — the two lists -/

/-- The **section's** factor list: one cell. `granularF` is a single quotient operation, and the
section conserves everything (`transmit s = s`), so it composes nothing. -/
def sectionComposite : Composite := [EdgeLabel.sigma_D]

/-- A two-cell list: the section's cell and the collapse's cell. ⚠ Not integration's composite — see
the header retraction; integration's own cells are `I_D`, `I_B`, `I_S`. -/
def cascadeComposite : Composite := [EdgeLabel.sigma_D, EdgeLabel.phi]

/-- **F (re-exported) — and the collapse factor's cell is unique.** `phi` is the only cell of the
whole 22 whose class is the collapse, so the cascade's second factor is not a selection. -/
theorem the_collapse_factor_cell_is_unique :
    ∀ e : EdgeLabel,
      RET.Foundations.GroundedRoutes.CA0.CouplingsAsRelationKinds.couplingToRelationKind
        (bridge e) = .globalCollapse ↔ e = EdgeLabel.phi :=
  collapse_only_via_phi

/-- **F (re-exported) — and the section factor's cells are the three σ's.** -/
theorem the_section_factor_cells :
    cellsOf Coupling.granular =
      {EdgeLabel.sigma_D, EdgeLabel.sigma_B, EdgeLabel.sigma_S} :=
  the_arbor_cells

/-- **F — the two lists' lengths**, one and two. -/
theorem the_two_depths :
    depth sectionComposite = 1 ∧ depth cascadeComposite = 2 := by
  refine ⟨rfl, rfl⟩

/-- **F — and they differ.** ⚠ Not a separation of granular and integration (header). -/
theorem the_depths_differ : depth sectionComposite ≠ depth cascadeComposite := by decide

/-! ## §2 — the bearer license: depth descends to the coupling, orientation does not -/

/-- **F (re-exported) — DEPTH IS MIRROR-INVARIANT**, hence a property of the coupling. Reversal
permutes the factors and creates none, so the count survives. -/
theorem depth_is_a_coupling_datum (p : Composite) : depth (mirrorComposite p) = depth p :=
  mirror_preserves_depth p

/-- **F (re-exported) — orientation is NOT**, at every return index: it is the mirror's own
character. So the tie-break could not have been run on orientation, and this is why. -/
theorem orientation_is_not_a_coupling_datum (k : ℕ) :
    RET.Convergence.OrientationBinaryAndSystoleDoubling.orient (k + 1) ≠
      RET.Convergence.OrientationBinaryAndSystoleDoubling.orient k :=
  orientation_is_not_mirror_invariant k

/-- **F — the two lists' lengths survive the mirror.** -/
theorem the_separation_survives_the_mirror :
    depth (mirrorComposite sectionComposite) = depth sectionComposite ∧
    depth (mirrorComposite cascadeComposite) = depth cascadeComposite ∧
    depth (mirrorComposite sectionComposite) ≠ depth (mirrorComposite cascadeComposite) := by
  refine ⟨mirror_preserves_depth _, mirror_preserves_depth _, ?_⟩
  rw [mirror_preserves_depth, mirror_preserves_depth]
  exact the_depths_differ

/-! ## §3 — the endpoint invariants agree, and the two lists' lengths differ -/

/-- **F (assembled).** The pair's fiber, endpoints and span all agree — the three invariants the
22-cell presentation carries — and the two lists' lengths differ. ⚠ The lists are not the couplings'
composites (header). -/
theorem depth_separates_where_endpoints_cannot :
    ((cellsOf Coupling.granular).card = (cellsOf Coupling.integration).card) ∧
    (endpoints EdgeLabel.I_D = endpoints EdgeLabel.sigma_D) ∧
    (viewsOf EdgeLabel.sigma_D = viewsOf EdgeLabel.I_D) ∧
    (depth sectionComposite ≠ depth cascadeComposite) :=
  ⟨the_pair_shares_every_endpoint_invariant.1,
   the_pair_shares_every_endpoint_invariant.2.1,
   the_pair_shares_every_endpoint_invariant.2.2,
   the_depths_differ⟩

/-! ## §4 — what the depth difference IS: the gluing floor against generation -/

/-- **F (re-exported) — the gluing floor associates.** Depth-≤2 content is pairwise-reconstructible
(Artin: any two elements generate an associative subalgebra) — which is what a faithful section is. -/
theorem the_gluing_floor_associates :
    (RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1 *
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e2) *
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1 =
    RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1 *
      (RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e2 *
        RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1) :=
  RET.Convergence.IntegrationCouplingDepthLadder.gluing_floor_associates

/-- **F (re-exported) — and generation is irreducibly three-way.** The depth-3 associator is nonzero:
content not reconstructible from pairwise products. -/
theorem generation_is_irreducibly_three_way :
    RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e2
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.eL ≠ 0 :=
  RET.Convergence.IntegrationCouplingDepthLadder.generation_at_depth_three

/-- **F (re-exported) — the section conserves everything.** It transmits its argument unchanged, so
it loses no distinction: pairwise data, at the floor. -/
theorem the_section_is_conservative (s : ℂ) :
    RET.Convergence.GranularAmbientViewAsPointing.transmit s = s :=
  the_section_conserves s

/-- **F (re-exported) — while the collapse annihilates the radial.** Multiplier `0`: it does not
scale the magnitude, it destroys it. -/
theorem the_collapse_annihilates_the_radial (s : ℂ) :
    RET.Convergence.GranularAmbientViewAsPointing.radialDisp
        (RET.Convergence.GCCSpectralCollapse.gccCollapse s) =
      0 * RET.Convergence.GranularAmbientViewAsPointing.radialDisp s :=
  the_collapse_annihilates s

/-! ## §5 — the passage's separator, and the integration on the cover -/

/-- **F (re-exported) — `Generative` is decided uniquely onto the cascade**, over all seven
couplings, from the passage graph and the shipped scope function. Its predicate names no coupling, so
this is a computation over the seven and not a relabelling of one of them. -/
theorem the_passage_separator_is_derived (c : Coupling) :
    Generative c ↔ c = Coupling.integration :=
  generative_iff_integration c

/-- **F (re-exported) — and one clause carries it.** Leaving the passage already picks out the
cascade; the conjunction is not an intersection of three independent conditions. -/
theorem one_clause_carries_it (c : Coupling) :
    RET.Convergence.OnlyTheCascadeGenerates.DepositsOutside c ↔ c = Coupling.integration :=
  deposit_alone_is_decisive c

/-- **F (assembled) — the passage's separator and the integration on the cover, side by side.**
`Generative` is decided uniquely onto the integration cascade, and on the cover realization that
coupling's output is the collapse of the section's output. -/
theorem generation_and_the_integration_on_the_cover {α : Type} (b : ℂ)
    (q : RET.Convergence.GPNStrongFullCouplingLaws.GenF α) :
    (∀ c : Coupling, Generative c ↔ c = Coupling.integration) ∧
    (coverQ b (RET.Convergence.GPNStrongFullCouplingLaws.integrationF q) =
      coverQ b (RET.Convergence.GPNStrongFullCouplingLaws.gccF
        (RET.Convergence.GPNStrongFullCouplingLaws.granularF q))) :=
  ⟨generative_iff_integration, the_radial_presentation_on_the_cover b q⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — ⚠ retracted as the tie-break (header, 2026-09-13); the conjunction's statements
stand as written.**

(i) The pair's fiber, endpoints and span agree — the three invariants the cell presentation carries —
so the tie cannot be broken there, and that is a theorem rather than a failure to find one.
(ii) The one-cell list and the two-cell list have lengths one and two; `collapse_only_via_phi` gives
the collapse class's cell uniquely.
(iii) List length is mirror-invariant; orientation is not, being the mirror's own character.
(iv) The gluing floor associates, and the depth-3 associator is nonzero.
(v) `Generative` is decided uniquely onto the integration cascade from the passage graph; the section
conserves everything and the collapse annihilates the radial.

Nothing above consumes `couplingToRelationKind`. -/
theorem depth_breaks_the_sigma_integration_tie :
    (((cellsOf Coupling.granular).card = (cellsOf Coupling.integration).card) ∧
      (endpoints EdgeLabel.I_D = endpoints EdgeLabel.sigma_D) ∧
      (viewsOf EdgeLabel.sigma_D = viewsOf EdgeLabel.I_D)) ∧
    (depth sectionComposite = 1 ∧ depth cascadeComposite = 2) ∧
    (depth sectionComposite ≠ depth cascadeComposite) ∧
    (∀ p : Composite, depth (mirrorComposite p) = depth p) ∧
    (∀ k : ℕ, RET.Convergence.OrientationBinaryAndSystoleDoubling.orient (k + 1) ≠
      RET.Convergence.OrientationBinaryAndSystoleDoubling.orient k) ∧
    (∀ e : EdgeLabel,
      RET.Foundations.GroundedRoutes.CA0.CouplingsAsRelationKinds.couplingToRelationKind
        (bridge e) = .globalCollapse ↔ e = EdgeLabel.phi) ∧
    (∀ c : Coupling, Generative c ↔ c = Coupling.integration) ∧
    (∀ s : ℂ, RET.Convergence.GranularAmbientViewAsPointing.transmit s = s) ∧
    (∀ s : ℂ, RET.Convergence.GranularAmbientViewAsPointing.radialDisp
        (RET.Convergence.GCCSpectralCollapse.gccCollapse s) =
      0 * RET.Convergence.GranularAmbientViewAsPointing.radialDisp s) :=
  ⟨⟨the_pair_shares_every_endpoint_invariant.1,
    the_pair_shares_every_endpoint_invariant.2.1,
    the_pair_shares_every_endpoint_invariant.2.2⟩,
   the_two_depths, the_depths_differ, depth_is_a_coupling_datum,
   orientation_is_not_a_coupling_datum, the_collapse_factor_cell_is_unique,
   the_passage_separator_is_derived, the_section_is_conservative,
   the_collapse_annihilates_the_radial⟩

/-! ## Axiom footprint -/

#print axioms the_collapse_factor_cell_is_unique
#print axioms the_section_factor_cells
#print axioms the_two_depths
#print axioms the_depths_differ
#print axioms depth_is_a_coupling_datum
#print axioms orientation_is_not_a_coupling_datum
#print axioms the_separation_survives_the_mirror
#print axioms depth_separates_where_endpoints_cannot
#print axioms the_gluing_floor_associates
#print axioms generation_is_irreducibly_three_way
#print axioms the_section_is_conservative
#print axioms the_collapse_annihilates_the_radial
#print axioms the_passage_separator_is_derived
#print axioms one_clause_carries_it
#print axioms generation_and_the_integration_on_the_cover
#print axioms depth_breaks_the_sigma_integration_tie

end RET.Neuro.DepthBreaksTheSigmaIntegrationTie
