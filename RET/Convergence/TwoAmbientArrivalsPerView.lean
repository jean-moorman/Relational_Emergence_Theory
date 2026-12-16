/-
Copyright (c) 2026 RET program. GPL-3.0.

# TwoAmbientArrivalsPerView — the ambient reaches each view exactly twice, and the two arrivals are
  the only two kinds there are: an idempotent face conveys or it identifies, with no third value
  available

## What this states, and at which index

The ambient's relation to a view is realized by **two parallel edges with identical endpoints** — the
faithful section and the integration cascade. That is shipped as three separate instances
(`CA0MirrorGraph.sigma_parallel_integration`) and as a count
(`CA0SkeletonIsTetrahedron.pair_multiplicities`: each ambient pair has multiplicity two). What is
missing is the statement quantified over views, together with the reason the number is two.

**The reason is that two is all there is.** `TheIdentificationIsTheCollapse.idempotent_displacement_multiplier`
forces an idempotent face's displacement multiplier to `0` or `1`, and those two are exactly the two
kinds of relation available: `unit_multiplier_conveys` — μ = 1 preserves the displacement, conflating
nothing — against `zero_multiplier_identifies` — μ = 0 sends every displacement to zero, conflating
what differed. `identifies_iff_multiplier_zero` makes the split exhaustive for idempotent faces. So
the count is not a tally over the shipped edge list; it is the μ-dichotomy realized, and
`exactly_two_kinds` below states it with no graph in it at all.

**The cascade's face is the collapse itself.** `the_carry_is_the_identity` proves `transmit s = s`,
so `gccCollapse ∘ transmit = gccCollapse` on the nose (`cascadeFace_eq_gccCollapse`). The section's
face is the identity, which is why the two arrivals differ *exactly* by the collapse and by nothing
else. `integration = gcc ∘ granular` is the radial presentation of the return collapse, derived in
every return realization
(`TheReturnIsRealizedOnTheCover.the_radial_presentation_in_every_return_realization`),
not a clause of the coupling quotient.

## The index, stated so it is not conflated

This is the **object-level** statement: it quantifies over the trinary's three views, the vertices of
the CA-0 multigraph. It is not the window statement. `MediationRequiresTwoSides.identification_exists_iff_in_window`
locates identifications on the five **positions** of the forced passage — coupling *types*, not
vertices — and the two are different registers, computed by the same shipped `scopeOfProfile` at two
levels (the object trinary `D/B/S`, and the meta-trinary pole/window/pole that `CanonicalCouplingOrder`
derives over the seven positions). The coupling types instantiate as edges with different arities —
internal nine, IRC four, section three, cascade three, cross-view two, phase one, GCC none — so a
count of positions and a count of edges are not comparable, and nothing below compares them.

## What is proved

F (0-sorry, no `native_decide`, this module): that each view receives exactly two ambient arrivals
and that they are the section and the cascade, distinct and sharing endpoints; that the ambient's
six non-loop out-edges are two per view; that the composite face is the collapse; the multipliers of
both faces and the idempotence of both; that one conveys and the other identifies; and
`exactly_two_kinds` — that an idempotent face is one of those two and there is no third.

`cascadeFace` is defined as `gccCollapse ∘ transmit`; the multiplier, the idempotence and the
identification are computed from that definition. In every realization carrying the collapse to
`gccCollapse`, the section to `transmit` and the integration to a map that returns each content to the
mediator of its two end-presentations, or to a return face of the ends' exchange with no privileged
point, the integration's output is `cascadeFace` of its argument's
(`TheReturnIsRealizedOnTheCover.the_radial_presentation_in_every_return_realization`).

No domain term occurs in any statement.
-/

import RET.Convergence.CA0SkeletonIsTetrahedron
import RET.Convergence.TheIdentificationIsTheCollapse
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TwoAmbientArrivalsPerView

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (EdgeLabel Vertex endpoints)
open RET.Convergence.GranularAmbientViewAsPointing (transmit transmit_faithful radialDisp)
open RET.Convergence.GCCSpectralCollapse (gccCollapse gccCollapse_idempotent)
open RET.Convergence.CouplingOutwardLegInstantiation (ActsOnDisp)
open RET.Convergence.TheIdentificationIsTheCollapse
  (IdentifiesRadially idempotent_displacement_multiplier zero_multiplier_identifies
   unit_multiplier_conveys identifies_iff_multiplier_zero gccCollapse_multiplier
   transmit_multiplier the_carry_is_the_identity)

/-! ## §1 — the two kinds, with no graph in the statement -/

/-- **F — AN IDEMPOTENT FACE IS ONE OF EXACTLY TWO KINDS.** Its displacement multiplier is `0` or
`1`, and those are precisely identifying and conveying. So a relation that is an identification
rather than a permutation admits two forms and no third: the count below is this dichotomy, not a
tally. -/
theorem exactly_two_kinds {f : ℂ → ℂ} {mu : ℝ}
    (ha : ActsOnDisp f mu) (hi : ∀ s, f (f s) = f s) :
    (mu = 0 ∧ IdentifiesRadially f) ∨ (mu = 1 ∧ ¬ IdentifiesRadially f) := by
  rcases idempotent_displacement_multiplier ha hi with h | h
  · exact Or.inl ⟨h, zero_multiplier_identifies (h ▸ ha)⟩
  · exact Or.inr ⟨h, unit_multiplier_conveys (h ▸ ha)⟩

/-- **F — and the two kinds are genuinely two**: no face is both. -/
theorem the_two_kinds_are_disjoint {f : ℂ → ℂ} {mu : ℝ}
    (ha : ActsOnDisp f mu) (hi : ∀ s, f (f s) = f s) :
    ¬ (IdentifiesRadially f ∧ mu = 1) := by
  rintro ⟨hid, h1⟩
  exact unit_multiplier_conveys (h1 ▸ ha) hid

/-! ## §2 — the two faces: the section and the composite -/

/-- The **section's face**: the faithful carry. -/
noncomputable def sectionFace : ℂ → ℂ := transmit

/-- The **cascade's face** (a definition): `gccCollapse ∘ transmit`. In every return realization the
integration's output is this map of its argument's
(`TheReturnIsRealizedOnTheCover.the_radial_presentation_in_every_return_realization`). -/
noncomputable def cascadeFace : ℂ → ℂ := fun s => gccCollapse (transmit s)

/-- **F — THE CASCADE'S FACE IS THE COLLAPSE ITSELF.** The carry is the identity map, so the cascade's
face is `gccCollapse` on the nose. This is why
the two arrivals differ *exactly* by the collapse. -/
theorem cascadeFace_eq_gccCollapse (s : ℂ) : cascadeFace s = gccCollapse s := by
  unfold cascadeFace
  rw [the_carry_is_the_identity]

/-- **F — the section conveys unchanged.** -/
theorem sectionFace_is_the_identity (s : ℂ) : sectionFace s = s := transmit_faithful s

/-- **F — both faces are idempotent**, so `§1` applies to each. -/
theorem both_faces_idempotent :
    (∀ s, sectionFace (sectionFace s) = sectionFace s) ∧
    (∀ s, cascadeFace (cascadeFace s) = cascadeFace s) := by
  constructor
  · intro s; rw [sectionFace_is_the_identity, sectionFace_is_the_identity]
  · intro s
    rw [cascadeFace_eq_gccCollapse, cascadeFace_eq_gccCollapse, gccCollapse_idempotent]

/-- **F — the section's multiplier is `1`.** -/
theorem sectionFace_multiplier : ActsOnDisp sectionFace 1 := transmit_multiplier

/-- **F — and the cascade's is `0`.** -/
theorem cascadeFace_multiplier : ActsOnDisp cascadeFace 0 := by
  intro s
  rw [cascadeFace_eq_gccCollapse]
  exact gccCollapse_multiplier s

/-- **F — so the section conveys and the cascade identifies**, by `§1` applied to each. The two
ambient arrivals are one of each kind, and by `exactly_two_kinds` there is no other kind for a third
arrival to be. -/
theorem one_conveys_one_identifies :
    (¬ IdentifiesRadially sectionFace) ∧ IdentifiesRadially cascadeFace :=
  ⟨unit_multiplier_conveys sectionFace_multiplier,
   zero_multiplier_identifies cascadeFace_multiplier⟩

/-- **F — and the cascade is the unique identifier of the two**, stated through the biconditional
rather than by inspection: for an idempotent face, identifying *is* having multiplier zero. -/
theorem identifying_is_the_zero_multiplier :
    (IdentifiesRadially cascadeFace ↔ (0 : ℝ) = 0) ∧
    (IdentifiesRadially sectionFace ↔ (1 : ℝ) = 0) :=
  ⟨identifies_iff_multiplier_zero cascadeFace_multiplier both_faces_idempotent.2,
   identifies_iff_multiplier_zero sectionFace_multiplier both_faces_idempotent.1⟩

/-! ## §3 — the arrivals, quantified over views -/

/-- The **ambient arrivals** at a vertex: the edges running from the ambient into it. -/
def ambientArrivals (v : Vertex) : Finset EdgeLabel :=
  Finset.univ.filter (fun e => endpoints e = (Vertex.A, v))

/-- The **section edge** at a view. (Its value at the ambient is immaterial; every statement below
is guarded by `v ≠ A`.) -/
def sectionEdge : Vertex → EdgeLabel
  | .D => .sigma_D | .B => .sigma_B | .S => .sigma_S | .A => .sigma_D

/-- The **cascade edge** at a view. -/
def cascadeEdge : Vertex → EdgeLabel
  | .D => .I_D | .B => .I_B | .S => .I_S | .A => .I_D

/-- **F — EVERY VIEW RECEIVES EXACTLY TWO AMBIENT ARRIVALS.** Quantified over the views rather than
exhibited at three of them. -/
theorem two_arrivals_per_view :
    ∀ v : Vertex, v ≠ Vertex.A → (ambientArrivals v).card = 2 := by decide

/-- **F — and the two are the section and the cascade.** -/
theorem the_arrivals_are_section_and_cascade :
    ∀ v : Vertex, v ≠ Vertex.A →
      ambientArrivals v = {sectionEdge v, cascadeEdge v} := by decide

/-- **F — they are distinct edges.** -/
theorem section_ne_cascade :
    ∀ v : Vertex, v ≠ Vertex.A → sectionEdge v ≠ cascadeEdge v := by decide

/-- **F — with identical endpoints**: the cascade runs *through* the section rather than beside it,
so it shares its place and differs only in kind. -/
theorem arrivals_share_endpoints :
    ∀ v : Vertex, v ≠ Vertex.A →
      endpoints (sectionEdge v) = endpoints (cascadeEdge v) := by decide

/-- **F — and both run from the ambient into the view.** -/
theorem arrivals_run_from_the_ambient :
    ∀ v : Vertex, v ≠ Vertex.A →
      endpoints (sectionEdge v) = (Vertex.A, v) ∧
      endpoints (cascadeEdge v) = (Vertex.A, v) := by decide

/-- **F — the ambient's six non-loop out-edges are two per view.** The count from the ambient's
side, agreeing with the per-view count. -/
theorem ambient_out_edges_are_six :
    (Finset.univ.filter fun e : EdgeLabel =>
      (endpoints e).1 = Vertex.A ∧ (endpoints e).2 ≠ Vertex.A).card = 6 := by decide

/-- **F — and there are exactly three views**, which is why six and not some other number. -/
theorem three_views :
    (Finset.univ.filter fun v : Vertex => v ≠ Vertex.A).card = 3 := by decide

/-- **F (re-exported) — the graph's own multiplicity count.** Each ambient pair carries two edges. -/
theorem pair_multiplicities_at_the_ambient :
    (Finset.univ.filter fun e : EdgeLabel => endpoints e = (Vertex.A, Vertex.D)).card = 2 ∧
    (Finset.univ.filter fun e : EdgeLabel => endpoints e = (Vertex.A, Vertex.B)).card = 2 ∧
    (Finset.univ.filter fun e : EdgeLabel => endpoints e = (Vertex.A, Vertex.S)).card = 2 :=
  ⟨RET.Convergence.CA0SkeletonIsTetrahedron.pair_multiplicities.2.2.2.1,
   RET.Convergence.CA0SkeletonIsTetrahedron.pair_multiplicities.2.2.2.2.1,
   RET.Convergence.CA0SkeletonIsTetrahedron.pair_multiplicities.2.2.2.2.2⟩

/-! ## §4 — there is no room for a third arrival -/

/-- **F — no view receives a third ambient arrival.** Any edge from the ambient into a view is one
of the two; the count leaves no room, and `exactly_two_kinds` leaves no kind for it to be. -/
theorem no_third_arrival :
    ∀ v : Vertex, v ≠ Vertex.A → ∀ e : EdgeLabel, endpoints e = (Vertex.A, v) →
      e = sectionEdge v ∨ e = cascadeEdge v := by decide

/-- **F (assembled) — the two-arrival structure, per view.** Exactly two, distinct, sharing
endpoints, running from the ambient into the view, with no third. -/
theorem the_two_arrival_structure (v : Vertex) (hv : v ≠ Vertex.A) :
    (ambientArrivals v).card = 2 ∧
    ambientArrivals v = {sectionEdge v, cascadeEdge v} ∧
    sectionEdge v ≠ cascadeEdge v ∧
    endpoints (sectionEdge v) = endpoints (cascadeEdge v) ∧
    (∀ e : EdgeLabel, endpoints e = (Vertex.A, v) → e = sectionEdge v ∨ e = cascadeEdge v) :=
  ⟨two_arrivals_per_view v hv, the_arrivals_are_section_and_cascade v hv,
   section_ne_cascade v hv, arrivals_share_endpoints v hv, no_third_arrival v hv⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — the ambient reaches each view exactly twice, and two is all there is.**

(i) An idempotent face's displacement multiplier is `0` or `1`, and those are exactly identifying and
conveying — so a relation of this kind admits two forms and no third, with no graph in the statement.
(ii) The cascade's face is the collapse itself, because the carry is the identity: the two arrivals
differ exactly by the collapse.
(iii) The section conveys (μ = 1, identifies nothing) and the cascade identifies (μ = 0), each by the
dichotomy rather than by inspection.
(iv) Every view receives exactly two ambient arrivals; they are the section and the cascade, distinct,
with identical endpoints, both running from the ambient into the view; and no edge from the ambient
into a view is a third.
(v) The ambient's six non-loop out-edges are two per view across the three views. -/
theorem two_ambient_arrivals_per_view :
    (∀ {f : ℂ → ℂ} {mu : ℝ}, ActsOnDisp f mu → (∀ s, f (f s) = f s) →
      (mu = 0 ∧ IdentifiesRadially f) ∨ (mu = 1 ∧ ¬ IdentifiesRadially f)) ∧
    (∀ s : ℂ, cascadeFace s = gccCollapse s) ∧
    (ActsOnDisp sectionFace 1 ∧ ActsOnDisp cascadeFace 0) ∧
    ((¬ IdentifiesRadially sectionFace) ∧ IdentifiesRadially cascadeFace) ∧
    (∀ v : Vertex, v ≠ Vertex.A → (ambientArrivals v).card = 2) ∧
    (∀ v : Vertex, v ≠ Vertex.A → ambientArrivals v = {sectionEdge v, cascadeEdge v}) ∧
    (∀ v : Vertex, v ≠ Vertex.A →
      endpoints (sectionEdge v) = endpoints (cascadeEdge v) ∧
      sectionEdge v ≠ cascadeEdge v) ∧
    (∀ v : Vertex, v ≠ Vertex.A → ∀ e : EdgeLabel, endpoints e = (Vertex.A, v) →
      e = sectionEdge v ∨ e = cascadeEdge v) ∧
    ((Finset.univ.filter fun e : EdgeLabel =>
      (endpoints e).1 = Vertex.A ∧ (endpoints e).2 ≠ Vertex.A).card = 6) ∧
    ((Finset.univ.filter fun v : Vertex => v ≠ Vertex.A).card = 3) :=
  ⟨fun ha hi => exactly_two_kinds ha hi,
   cascadeFace_eq_gccCollapse,
   ⟨sectionFace_multiplier, cascadeFace_multiplier⟩,
   one_conveys_one_identifies,
   two_arrivals_per_view,
   the_arrivals_are_section_and_cascade,
   fun v hv => ⟨arrivals_share_endpoints v hv, section_ne_cascade v hv⟩,
   no_third_arrival,
   ambient_out_edges_are_six,
   three_views⟩

/-! ## Axiom footprint -/

#print axioms exactly_two_kinds
#print axioms the_two_kinds_are_disjoint
#print axioms cascadeFace_eq_gccCollapse
#print axioms sectionFace_is_the_identity
#print axioms both_faces_idempotent
#print axioms sectionFace_multiplier
#print axioms cascadeFace_multiplier
#print axioms one_conveys_one_identifies
#print axioms identifying_is_the_zero_multiplier
#print axioms two_arrivals_per_view
#print axioms the_arrivals_are_section_and_cascade
#print axioms section_ne_cascade
#print axioms arrivals_share_endpoints
#print axioms arrivals_run_from_the_ambient
#print axioms ambient_out_edges_are_six
#print axioms three_views
#print axioms pair_multiplicities_at_the_ambient
#print axioms no_third_arrival
#print axioms the_two_arrival_structure
#print axioms two_ambient_arrivals_per_view

end RET.Convergence.TwoAmbientArrivalsPerView
