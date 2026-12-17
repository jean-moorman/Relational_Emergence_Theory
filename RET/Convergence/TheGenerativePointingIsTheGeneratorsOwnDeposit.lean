/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheGenerativePointingIsTheGeneratorsOwnDeposit — on the cover, a generated term's realization lies in
  the collapse's fixed locus, so a generated term supplies a pointing into that locus; the canonical
  cascade supplies one; and the pointing carries the deposit and not the three-way break

## §1 — an idempotent supplies a pointing into its own fixed locus

Over any type, an idempotent `C` sends every `x` into `{y // C y = y}`, so it supplies a pointing
`GenerativePointing {y // C y = y}` (`an_idempotent_supplies_a_pointing_into_its_fixed_locus`).

## §2 — the realized locus

`RealizedLocus` is defined as the fixed locus of `gccCollapse` on `ℂ`, `{s : ℂ // gccCollapse s = s}`.
On the cover realization `TheReturnIsRealizedOnTheCover.coverQ b`, every integration output has real
part `½` (`TheReturnIsRealizedOnTheCover.every_generated_term_is_realized_on_the_weld`), so it is fixed
by `gccCollapse` (`GCCSpectralCollapse.gccCollapse_fixed_iff_onLine`). On the coupling quotient,
`gccF`'s image is its fixed locus (`the_image_is_the_fixed_locus`).

## §3 — generation supplies the pointing

At every bedrock `b`, a generated term `q` supplies the pointing into `RealizedLocus` whose value is
`coverQ b q` (`generation_supplies_the_pointing`, `a_generated_term_gives_a_pointing`); the canonical
cascade supplies one (`the_pointing_is_inhabited_by_the_canonical_cascade`), and its value lies in
`RealizedLocus` (`the_locus_is_realized_by_generation`).

## §4 — the positional criterion beside the realized locus

Exactly one coupling deposits outside the passage, the integration cascade
(`OnlyTheCascadeGenerates.deposit_alone_is_decisive`, re-exported as `the_positional_criterion`), and
on the cover every generated term is fixed by `gccCollapse` (`the_positional_form_of_pointing`).

## §5 — what the pointing does not carry

The associator is not a function of its first two arguments (`GenerationIsNotLinear`, re-exported as
`the_three_way_content_is_elsewhere`); a pointing `Sink → Fix` does not express that.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.GeneratedTermsAreRealizedOnTheWeld
import RET.Convergence.GenerationIsNotLinear
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheGenerativePointingIsTheGeneratorsOwnDeposit

open RET.Convergence.GenerationIsReinforcing (GenerativePointing generation_iff_reinforcing)
open RET.Convergence.GPNStrongSevenCouplingGeneration (Gen canonicalCascade)
open RET.Convergence.GPNStrongFullCouplingLaws (GenF gccF)
open RET.Convergence.GeneratedTermsAreRealizedOnTheWeld
  (GeneratedTerm canonicalCascade_is_generated collapse_image_is_its_fixed_locus)
open RET.Convergence.TheReturnIsRealizedOnTheCover (coverQ every_generated_term_is_realized_on_the_weld)
open RET.Convergence.GCCSpectralCollapse (gccCollapse gccCollapse_fixed_iff_onLine)
open RET.Convergence.CanonicalCouplingOrder (Coupling)

/-! ## §1 — an idempotent supplies a pointing into its own fixed locus -/

/-- **F — ANY IDEMPOTENT DEPOSITS INTO ITS OWN FIXED LOCUS.** Over any type, `C x` is fixed by `C`, so
`C` supplies a pointing into `{y // C y = y}`. (A definition: it produces the pointing.) -/
def an_idempotent_supplies_a_pointing_into_its_fixed_locus {X : Type} (C : X → X)
    (hidem : ∀ x, C (C x) = C x) (x : X) :
    GenerativePointing {y : X // C y = y} :=
  fun _ => ⟨C x, hidem x⟩

/-! ## §2 — the realized locus -/

/-- The **realized locus** (a definition): the fixed locus of `gccCollapse` on `ℂ`. -/
abbrev RealizedLocus : Type := {s : ℂ // gccCollapse s = s}

/-- **F (re-exported) — on the coupling quotient, `gccF`'s image is its fixed locus.** -/
theorem the_image_is_the_fixed_locus {α : Type} (q : GenF α) :
    (∃ r : GenF α, q = gccF r) ↔ gccF q = q :=
  collapse_image_is_its_fixed_locus q

/-! ## §3 — generation supplies the pointing -/

/-- **F — A GENERATED TERM SUPPLIES A POINTING INTO THE REALIZED LOCUS**, at every bedrock `b`: its
value is the generated term's cover realization `coverQ b q`, which `gccCollapse` fixes because every
integration output is realized with real part `½`. (A definition: it produces the pointing.) -/
noncomputable def generation_supplies_the_pointing {α : Type} (b : ℂ) {q : GenF α}
    (h : GeneratedTerm q) : GenerativePointing RealizedLocus :=
  fun _ => ⟨coverQ b q, by
    obtain ⟨p, rfl⟩ := h
    exact (gccCollapse_fixed_iff_onLine _).mpr (every_generated_term_is_realized_on_the_weld b p).1⟩

/-- **F — the propositional form of §1**, for use where a `Prop` is wanted. -/
theorem an_idempotent_pointing_exists {X : Type} (C : X → X)
    (hidem : ∀ x, C (C x) = C x) (x : X) :
    Nonempty (GenerativePointing {y : X // C y = y}) :=
  ⟨an_idempotent_supplies_a_pointing_into_its_fixed_locus C hidem x⟩

/-- **F — and the propositional form of §3**: a generated term gives a pointing into the realized
locus whose value is its cover realization. -/
theorem a_generated_term_gives_a_pointing {α : Type} (b : ℂ) {q : GenF α} (h : GeneratedTerm q) :
    ∃ π : GenerativePointing RealizedLocus, ∀ u, (π u).1 = coverQ b q :=
  ⟨generation_supplies_the_pointing b h, fun _ => rfl⟩

/-- **F — the canonical cascade gives one**: a pointing into the realized locus whose value is the
canonical cascade's cover realization. -/
theorem the_pointing_is_inhabited_by_the_canonical_cascade (α : Type) (b : ℂ) :
    ∃ π : GenerativePointing RealizedLocus,
      ∀ u, (π u).1 = coverQ b (RET.Convergence.GPNStrongFullCouplingLaws.GenF.mk
        (canonicalCascade : Gen α)) :=
  a_generated_term_gives_a_pointing b canonicalCascade_is_generated

/-- **F — both sides of `generation_iff_reinforcing` hold on the realized locus**, with the canonical
cascade's cover realization as the value of the pointing and as the point of the locus. -/
theorem the_locus_is_realized_by_generation (α : Type) (b : ℂ) :
    (∃ π : GenerativePointing RealizedLocus,
      ∀ u, (π u).1 = coverQ b (RET.Convergence.GPNStrongFullCouplingLaws.GenF.mk
        (canonicalCascade : Gen α))) ∧
    ∃ x : RealizedLocus, x.1 = coverQ b (RET.Convergence.GPNStrongFullCouplingLaws.GenF.mk
      (canonicalCascade : Gen α)) := by
  obtain ⟨π, hπ⟩ := the_pointing_is_inhabited_by_the_canonical_cascade α b
  exact ⟨⟨π, hπ⟩, ⟨π RET.Philosophy.PriorityFromInitiality.sinkPoint, hπ RET.Philosophy.PriorityFromInitiality.sinkPoint⟩⟩

/-! ## §4 — the positional criterion, beside the realized locus -/

/-- **F (re-exported) — exactly one coupling deposits outside the passage**, by a predicate that names
none of the seven. -/
theorem the_positional_criterion (c : Coupling) :
    RET.Convergence.OnlyTheCascadeGenerates.DepositsOutside c ↔ c = Coupling.integration :=
  RET.Convergence.OnlyTheCascadeGenerates.deposit_alone_is_decisive c

/-- **F (assembled) — the positional criterion and the realized locus, side by side.** The positional
criterion picks the integration cascade uniquely, and on the cover every generated term's realization
is fixed by `gccCollapse`. -/
theorem the_positional_form_of_pointing :
    (∀ c : Coupling,
      RET.Convergence.OnlyTheCascadeGenerates.DepositsOutside c ↔ c = Coupling.integration) ∧
    (∀ {α : Type} (b : ℂ) {q : GenF α}, GeneratedTerm q → gccCollapse (coverQ b q) = coverQ b q) :=
  ⟨the_positional_criterion, fun b _ h => (generation_supplies_the_pointing b h RET.Philosophy.PriorityFromInitiality.sinkPoint).2⟩

/-! ## §5 — what the pointing encodes, and what carries the rest -/

/-- **F (re-exported) — the associator is not a function of its first two arguments.** -/
theorem the_three_way_content_is_elsewhere :
    ¬ (∀ x y z w : RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.OO,
        RET.Convergence.GenerationIsNotLinear.assoc x y z
          = RET.Convergence.GenerationIsNotLinear.assoc x y w) :=
  RET.Convergence.GenerationIsNotLinear.the_associator_is_not_determined_by_the_first_two

/-! ## §6 — capstone -/

/-- **F (capstone) — the generative pointing is the generator's own deposit, on the cover.**

(i) An idempotent supplies a pointing into its own fixed locus, over any type.
(ii) On the cover, at every bedrock, every generated term's realization is fixed by `gccCollapse`.
(iii) So a generated term gives a pointing into the realized locus whose value is its cover
realization, and the canonical cascade gives one.
(iv) The positional criterion picks the integration cascade uniquely.
(v) The associator is not a function of its first two arguments. -/
theorem the_generative_pointing_is_the_generators_own_deposit :
    (∀ (X : Type) (C : X → X), (∀ x, C (C x) = C x) → ∀ x : X,
      Nonempty (GenerativePointing {y : X // C y = y})) ∧
    (∀ {α : Type} (b : ℂ) {q : GenF α}, GeneratedTerm q → gccCollapse (coverQ b q) = coverQ b q) ∧
    (∀ {α : Type} (b : ℂ) {q : GenF α}, GeneratedTerm q →
      ∃ π : GenerativePointing RealizedLocus, ∀ u, (π u).1 = coverQ b q) ∧
    (∀ (α : Type) (b : ℂ), ∃ π : GenerativePointing RealizedLocus,
      ∀ u, (π u).1 = coverQ b (RET.Convergence.GPNStrongFullCouplingLaws.GenF.mk
        (canonicalCascade : Gen α))) ∧
    (∀ c : Coupling,
      RET.Convergence.OnlyTheCascadeGenerates.DepositsOutside c ↔ c = Coupling.integration) ∧
    (¬ (∀ x y z w : RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.OO,
        RET.Convergence.GenerationIsNotLinear.assoc x y z
          = RET.Convergence.GenerationIsNotLinear.assoc x y w)) :=
  ⟨fun X C hidem x => an_idempotent_pointing_exists C hidem x,
   the_positional_form_of_pointing.2,
   fun b _ h => a_generated_term_gives_a_pointing b h,
   the_pointing_is_inhabited_by_the_canonical_cascade,
   the_positional_criterion,
   the_three_way_content_is_elsewhere⟩

/-! ## Axiom footprint -/

#print axioms an_idempotent_supplies_a_pointing_into_its_fixed_locus
#print axioms the_image_is_the_fixed_locus
#print axioms generation_supplies_the_pointing
#print axioms an_idempotent_pointing_exists
#print axioms a_generated_term_gives_a_pointing
#print axioms the_pointing_is_inhabited_by_the_canonical_cascade
#print axioms the_locus_is_realized_by_generation
#print axioms the_positional_criterion
#print axioms the_positional_form_of_pointing
#print axioms the_three_way_content_is_elsewhere
#print axioms the_generative_pointing_is_the_generators_own_deposit

end RET.Convergence.TheGenerativePointingIsTheGeneratorsOwnDeposit
