/-
Copyright (c) 2026 RET program. GPL-3.0.

# GeneratedTermsAreRealizedOnTheWeld — a generated term is an output of the unique generative
  coupling; on the coupling quotient no generated term is a collapse output; on the cover realization
  every generated term has real part `½`, lies in the exchange's weld and is fixed by the collapse

## §1 — what a generated term is

Generation is decided onto the integration cascade over all seven couplings, by a predicate naming none
of them (`OnlyTheCascadeGenerates.generative_iff_integration`, re-exported as
`generation_is_the_cascade`). A **generated term** is defined as an output of that coupling's operation:

  > `GeneratedTerm q := ∃ p, q = integrationF p`

The class of every `integration`-headed term is generated (`mk_integration_is_generated`), the canonical
cascade among them (`canonicalCascade_is_generated`).

## §2 — on the quotient, no generated term is a collapse output

`GPNStrongFullCouplingLaws.integrationF_ne_gccF`: no integration output equals a collapse output. So no
generated term is in the image of `gccF` (`no_generated_term_is_a_collapse_output`).
`integration = gcc ∘ granular` is not a clause of the coupling quotient; it is the radial presentation
of the return collapse, derived in every realization on `ℂ` carrying the collapse to `gccCollapse`,
the section to `transmit`, and the integration to a map that returns each content to the mediator of its
two end-presentations or to a return face of the ends' exchange with no privileged point
(`TheReturnIsRealizedOnTheCover.the_radial_presentation_in_every_return_realization`). `gccF` is
idempotent, so its image is exactly its fixed locus (`collapse_image_is_its_fixed_locus`).

## §3 — on the cover, every generated term is realized on the weld

On the cover realization `TheReturnIsRealizedOnTheCover.coverQ b`, every generated term has real part
`½`, lies in `Weld zUnifier`, and is fixed by `gccCollapse`, at every bedrock `b`
(`generated_terms_are_realized_on_the_weld`). On `ℂ`, `gccCollapse` is a return face of `zUnifier` whose
every value has real part `½` and satisfies `NoExternalReferent` (`the_collapse_is_a_return_face_on_C`,
`the_collapse_image_on_C`); `gccF` and `gccCollapse` are each idempotent, `gccF`'s image is its fixed
locus, and every value of `gccCollapse` has real part `½` (`both_collapses_are_idempotent_retractions`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheReturnRetractsToTheWeld
import RET.Convergence.TheReturnIsRealizedOnTheCover
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.GeneratedTermsAreRealizedOnTheWeld

open RET.Convergence.GPNStrongSevenCouplingGeneration (Gen canonicalCascade)
open RET.Convergence.GPNStrongFullCouplingLaws (GenF gccF integrationF gccF_idem integrationF_ne_gccF)
open RET.Convergence.CanonicalCouplingOrder (Coupling)
open RET.Convergence.GCCSpectralCollapse (gccCollapse gccCollapse_fixed_iff_onLine)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier)
open RET.Convergence.ReturnFaceIsTheSymmetrization (IsReturnFace Weld)
open RET.Convergence.TheReturnIsRealizedOnTheCover (coverQ every_generated_term_is_realized_on_the_weld)

variable {α : Type}

/-! ## §1 — what a generated term is -/

/-- A **generated term** (a definition): an output of the integration cascade's operation on the
coupling quotient. -/
def GeneratedTerm (q : GenF α) : Prop := ∃ p : GenF α, q = integrationF p

/-- **F (re-exported) — generation is the integration cascade, uniquely.** -/
theorem generation_is_the_cascade (c : Coupling) :
    RET.Convergence.OnlyTheCascadeGenerates.Generative c ↔ c = Coupling.integration :=
  RET.Convergence.OnlyTheCascadeGenerates.generative_iff_integration c

/-- **F — the class of any `integration`-headed term is generated.** -/
theorem mk_integration_is_generated (x : Gen α) :
    GeneratedTerm (RET.Convergence.GPNStrongFullCouplingLaws.GenF.mk (Gen.integration x)) :=
  ⟨RET.Convergence.GPNStrongFullCouplingLaws.GenF.mk x, rfl⟩

/-- **F — the canonical cascade is a generated term.** -/
theorem canonicalCascade_is_generated :
    GeneratedTerm (RET.Convergence.GPNStrongFullCouplingLaws.GenF.mk
      (canonicalCascade : Gen α)) :=
  mk_integration_is_generated _

/-! ## §2 — on the quotient, no generated term is a collapse output -/

/-- **F — NO GENERATED TERM IS A COLLAPSE OUTPUT** on the coupling quotient. -/
theorem no_generated_term_is_a_collapse_output {q : GenF α} (h : GeneratedTerm q) (r : GenF α) :
    q ≠ gccF r := by
  obtain ⟨p, rfl⟩ := h
  exact integrationF_ne_gccF p r

/-- **F — the collapse's image is exactly its fixed locus**, from idempotence. -/
theorem collapse_image_is_its_fixed_locus (q : GenF α) :
    (∃ r : GenF α, q = gccF r) ↔ gccF q = q := by
  constructor
  · rintro ⟨r, rfl⟩
    exact gccF_idem r
  · intro h
    exact ⟨q, h.symm⟩

/-! ## §3 — on the cover, every generated term is realized on the weld -/

/-- **F — EVERY GENERATED TERM IS REALIZED ON THE WELD.** On the cover realization at any bedrock `b`, a
generated term has real part `½`, lies in `Weld zUnifier`, and is fixed by `gccCollapse`. -/
theorem generated_terms_are_realized_on_the_weld (b : ℂ) {q : GenF α} (h : GeneratedTerm q) :
    (coverQ b q).re = 1 / 2 ∧ coverQ b q ∈ Weld zUnifier ∧ gccCollapse (coverQ b q) = coverQ b q := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨hre, hw⟩ := every_generated_term_is_realized_on_the_weld b p
  exact ⟨hre, hw, (gccCollapse_fixed_iff_onLine _).mpr hre⟩

/-- **F (re-exported) — on `ℂ` the collapse is a return face of `zUnifier`.** -/
theorem the_collapse_is_a_return_face_on_C : IsReturnFace zUnifier gccCollapse :=
  RET.Convergence.TheReturnRetractsToTheWeld.the_collapse_is_a_return_face

/-- **F (re-exported) — every value of `gccCollapse` has real part `½` and no external referent.** -/
theorem the_collapse_image_on_C (s : ℂ) :
    (gccCollapse s).re = 1 / 2 ∧
    RET.Convergence.SpectralGPNStrongInstantiation.NoExternalReferent (gccCollapse s) :=
  ⟨RET.Convergence.TheReturnRetractsToTheWeld.collapse_image_re s,
   RET.Convergence.TheReturnRetractsToTheWeld.collapse_image_has_no_external_referent s⟩

/-- **F — `gccF` and `gccCollapse` are each idempotent; `gccF`'s image is its fixed locus; every value
of `gccCollapse` has real part `½`.** -/
theorem both_collapses_are_idempotent_retractions :
    (∀ q : GenF α, gccF (gccF q) = gccF q) ∧
    (∀ q : GenF α, (∃ r : GenF α, q = gccF r) ↔ gccF q = q) ∧
    (∀ s : ℂ, gccCollapse (gccCollapse s) = gccCollapse s) ∧
    (∀ s : ℂ, (gccCollapse s).re = 1 / 2) :=
  ⟨gccF_idem, collapse_image_is_its_fixed_locus,
   RET.Convergence.GCCSpectralCollapse.gccCollapse_idempotent,
   RET.Convergence.TheReturnRetractsToTheWeld.collapse_image_re⟩

/-! ## §4 — capstone -/

/-- **F (capstone) — generated terms are realized on the weld.**

(i) Generation is the integration cascade, uniquely, and the canonical cascade is a generated term.
(ii) On the coupling quotient no integration output is a collapse output, so no generated term is one;
`gccF`'s image is its fixed locus.
(iii) On the cover realization, at every bedrock, every generated term has real part `½`, lies in
`Weld zUnifier`, and is fixed by `gccCollapse`.
(iv) On `ℂ`, `gccCollapse` is a return face of `zUnifier` whose every value has real part `½` and no
external referent. -/
theorem generated_terms_capstone :
    (∀ c : Coupling, RET.Convergence.OnlyTheCascadeGenerates.Generative c ↔
      c = Coupling.integration) ∧
    (GeneratedTerm (RET.Convergence.GPNStrongFullCouplingLaws.GenF.mk
      (canonicalCascade : Gen α))) ∧
    (∀ p r : GenF α, integrationF p ≠ gccF r) ∧
    (∀ q : GenF α, (∃ r : GenF α, q = gccF r) ↔ gccF q = q) ∧
    (∀ (b : ℂ) (q : GenF α), GeneratedTerm q →
      (coverQ b q).re = 1 / 2 ∧ coverQ b q ∈ Weld zUnifier ∧
        gccCollapse (coverQ b q) = coverQ b q) ∧
    (IsReturnFace zUnifier gccCollapse) ∧
    (∀ s : ℂ, (gccCollapse s).re = 1 / 2 ∧
      RET.Convergence.SpectralGPNStrongInstantiation.NoExternalReferent (gccCollapse s)) :=
  ⟨generation_is_the_cascade, canonicalCascade_is_generated, integrationF_ne_gccF,
   collapse_image_is_its_fixed_locus,
   fun b _ h => generated_terms_are_realized_on_the_weld b h,
   the_collapse_is_a_return_face_on_C, the_collapse_image_on_C⟩

/-! ## Axiom footprint -/

#print axioms generation_is_the_cascade
#print axioms mk_integration_is_generated
#print axioms canonicalCascade_is_generated
#print axioms no_generated_term_is_a_collapse_output
#print axioms collapse_image_is_its_fixed_locus
#print axioms generated_terms_are_realized_on_the_weld
#print axioms the_collapse_is_a_return_face_on_C
#print axioms the_collapse_image_on_C
#print axioms both_collapses_are_idempotent_retractions
#print axioms generated_terms_capstone

end RET.Convergence.GeneratedTermsAreRealizedOnTheWeld
