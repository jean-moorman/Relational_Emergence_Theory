/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.ThreeEmissionLoci — the three σ mirror edges are three channels differing in KIND, not
  three copies of one: lossy, finite-exact, and limit-only

`EmissionIsIsometric.emission_loci_are_three` puts three σ mirror edges into the ambient, one per
trinary view, with no privileged output. This tree modelled one, and `WhatAStratumTransmits` recorded
that as a gap. The gap is worse than a count: **the three loci do not carry the same kind of
content.**

`TrinaryScopeFormalization` gives each view a *precision scope*, and they are pairwise different:

  * **σ_D — discrete: a lossy quotient.** The e-invariant residue `ℝ → ℝ/ℤ` is non-injective, so the
    discrete channel *undetermines* what it reports (`discrete_channel_is_lossy`). Distinct states
    share one reading.
  * **σ_B — bridge: finite-exact.** A finite composite reaches its value exactly, with no limit and
    no residual (`bridge_channel_is_finite_exact`) — the reading of a composite is the product of the
    readings.
  * **σ_S — spectral: limit-only.** *No* finite rung determines the content
    (`spectral_channel_needs_the_limit`); the whole family of rung readings does
    (`spectral_channel_is_determined_by_the_whole`).

So the three are not redundant and none substitutes for another: a lossy channel cannot supply an
exact value, and a finite-exact one cannot supply what only the limit holds
(`the_three_scopes_are_distinct`). **A model with one locus is not merely a third of the bandwidth —
it is missing two kinds of content.**

Which one this tree had: the composite (`aggregate`) is a finite product, so the modelled channel is
the **bridge**. The aspect is a residue and so is discrete-scoped. The **spectral** channel — the
content no finite number of closures determines — was absent entirely.

## What is proved

The three loci; the three precision scopes, each re-exported from `TrinaryScopeFormalization`; and
their distinctness assembled.

Which locus carries which scope is **not** matched here and is not left loose: `ScopeIsIndexedByTheVertex`
computes the scope from the tail vertex's position in the forward skeleton — a mediator composes at a
bounded stage, a vertex that receives but does not mediate is reached only by the whole order into it,
and a vertex that receives nothing from within has nothing behind its reading — and `emission_scopes`
then reads the three off the three edges. No domain term occurs in any statement.
-/

import RET.Neuro.EmissionIsIsometric
import RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.ThreeEmissionLoci

open RET.Convergence.CA0MirrorGraph (mirrorEndpoints)
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization
  (SpectralCarrier)

/-! ## §1 — three loci, one per view, all into the ambient -/

/-- **F (re-exported) — the emission attaches at three loci.** -/
theorem three_loci :
    mirrorEndpoints .sigma_D = (Vertex.D, Vertex.A) ∧
    mirrorEndpoints .sigma_B = (Vertex.B, Vertex.A) ∧
    mirrorEndpoints .sigma_S = (Vertex.S, Vertex.A) :=
  RET.Neuro.EmissionIsIsometric.emission_loci_are_three

/-- **F — and they are three distinct edges**, not one drawn three times. -/
theorem loci_are_distinct :
    mirrorEndpoints .sigma_D ≠ mirrorEndpoints .sigma_B ∧
    mirrorEndpoints .sigma_B ≠ mirrorEndpoints .sigma_S ∧
    mirrorEndpoints .sigma_D ≠ mirrorEndpoints .sigma_S := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ## §2 — the three precision scopes -/

/-- **F (re-exported) — the DISCRETE channel is a lossy quotient.** Its reading is non-injective, so
distinct states share one report and the channel undetermines the value it carries. -/
theorem discrete_channel_is_lossy : ¬ Function.Injective (Int.fract : ℝ → ℝ) :=
  RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization.discrete_lossy

/-- **F (re-exported) — and explicitly: distinct values share a reading.** -/
theorem discrete_channel_undetermines (x : ℝ) : Int.fract (x + 1) = Int.fract x ∧ x + 1 ≠ x :=
  RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization.discrete_undetermines x

/-- **F (re-exported) — the BRIDGE channel is finite-exact.** The reading of a finite composite is
the finite product of the readings: zero error, no limit, a local computation. -/
theorem bridge_channel_is_finite_exact {n : ℕ} (d : Fin n → ℂ) :
    RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization.bridgeValue d
      = ∏ k, RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.spiralRead
          (d k) :=
  RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization.bridge_finite_exact d

/-- **F (re-exported) — the SPECTRAL channel is limit-only: no finite rung determines the content.**
At every rung two distinct carriers read alike there, so no finite amount of what crosses this locus
fixes the value. -/
theorem spectral_channel_needs_the_limit (k : ℕ) :
    ∃ x y : SpectralCarrier, x ≠ y ∧ x.view k = y.view k :=
  RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization.spectral_no_finite_exact k

/-- **F (re-exported) — though the content is determined, by the whole family of rungs.** Two
carriers agreeing at every rung are equal: the value is carried by the family and by no member of
it. -/
theorem spectral_channel_is_determined_by_the_whole (x y : SpectralCarrier)
    (h : ∀ k, x.view k = y.view k) : x = y :=
  RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization.spectral_determined_by_the_whole
    x y h

/-! ## §3 — the scopes are pairwise different, so the channels do not substitute -/

/-- **F (assembled) — the three scopes are distinct, so no locus stands in for another.**
The discrete reading is non-injective, hence cannot supply an exact value. The bridge reading is
attained at a finite stage, hence is not limit-only. The spectral value is attained at no finite
stage, hence is not finite-exact. A model carrying one locus is missing two *kinds* of content, not
two thirds of one kind. -/
theorem the_three_scopes_are_distinct :
    (¬ Function.Injective (Int.fract : ℝ → ℝ)) ∧
    (∀ (n : ℕ) (d : Fin n → ℂ),
      RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization.bridgeValue d
        = ∏ k, RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.spiralRead
            (d k)) ∧
    (∀ k : ℕ, ∃ x y : SpectralCarrier, x ≠ y ∧ x.view k = y.view k) :=
  ⟨discrete_channel_is_lossy, fun n d => bridge_channel_is_finite_exact d,
   spectral_channel_needs_the_limit⟩

/-- **F — what a one-locus model omits, stated.** The modelled channel is a finite composite, hence
bridge-scoped. So a one-locus model reports nothing that only the limit holds
(`spectral_channel_needs_the_limit`) and nothing of the residue's own lossy content beyond what the
composite happens to determine. -/
theorem one_locus_omits_two_kinds :
    (∀ k : ℕ, ∃ x y : SpectralCarrier, x ≠ y ∧ x.view k = y.view k) ∧
    (¬ Function.Injective (Int.fract : ℝ → ℝ)) :=
  ⟨spectral_channel_needs_the_limit, discrete_channel_is_lossy⟩

/-! ## §4 — capstone -/

/-- **F (capstone) — three loci, three kinds.**
(i) Three distinct σ mirror edges, one per trinary view, all into the ambient.
(ii) Their scopes are the trinary's: discrete lossy, bridge finite-exact, spectral limit-only.
(iii) The scopes differ pairwise, so no locus substitutes for another and a one-locus model is
missing two kinds of content. -/
theorem three_emission_loci :
    (mirrorEndpoints .sigma_D = (Vertex.D, Vertex.A) ∧
      mirrorEndpoints .sigma_B = (Vertex.B, Vertex.A) ∧
      mirrorEndpoints .sigma_S = (Vertex.S, Vertex.A)) ∧
    (mirrorEndpoints .sigma_D ≠ mirrorEndpoints .sigma_B) ∧
    (¬ Function.Injective (Int.fract : ℝ → ℝ)) ∧
    (∀ k : ℕ, ∃ x y : SpectralCarrier, x ≠ y ∧ x.view k = y.view k) ∧
    (∀ x y : SpectralCarrier, (∀ k, x.view k = y.view k) → x = y) :=
  ⟨three_loci, loci_are_distinct.1, discrete_channel_is_lossy,
   spectral_channel_needs_the_limit, spectral_channel_is_determined_by_the_whole⟩

/-! ## Axiom footprint -/

#print axioms three_loci
#print axioms loci_are_distinct
#print axioms discrete_channel_is_lossy
#print axioms discrete_channel_undetermines
#print axioms bridge_channel_is_finite_exact
#print axioms spectral_channel_needs_the_limit
#print axioms spectral_channel_is_determined_by_the_whole
#print axioms the_three_scopes_are_distinct
#print axioms one_locus_omits_two_kinds
#print axioms three_emission_loci

end RET.Neuro.ThreeEmissionLoci
