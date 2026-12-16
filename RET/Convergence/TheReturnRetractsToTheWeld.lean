/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheReturnRetractsToTheWeld — the weld is a fixed locus, not a residence; the generator is the
  return; and the return's collapse factor ANNIHILATES the radial, so the weld is the return's image

## What this module replaces, and why (2026-09-03)

This supersedes `GeneratedContentIsOnTheWeld`, whose title and mechanism were both wrong even though
its conclusion survives. Two faults, and the second is the instructive one.

**Fault 1 — the name asserts a category error.** A weld is the **fixed locus of an exchange**
(`ReturnFaceIsTheSymmetrization.Weld σ = {x | σ x = x}`), and
`MutualForcingNoSelfMediation.pairExchange_fixed_iff` makes a mediator the fixed point of the pair's
own exchange: it is the mutual-mediation relation between the two registers — the bridge aspect —
not a place. The substrate says so outright: the closure cycle's welds are **empty**
(`cycle_welds_are_empty`), so no content of the cycle is ever at its weld. "Content is on the weld"
names something that cannot be the case. What *is* the case is that a return **lands** there.

**Fault 2 — it identified the wrong leg as generative.** Its argument was: *a forward step advances
the winding by `pitch·i` and nothing real, so generation cannot leave the weld — not forbidden,
unavailable.* But `OnlyTheCascadeGenerates` §4 is titled **"generation is the return"**:
`DepositsOutside c := ¬ SendsWithin (site c)` — *"its only outbound leg is the return into the
ambient; this is the positional form of pointing into the realized locus"* — decided uniquely onto
the integration cascade at the spectral pole, with `generation_is_reinforcing` (a generative pointing
exists **iff** the relation returns) and `no_return_no_generation`. The forward deck step is a
translation by `pitch·i`: an **isometry**, and not the return. So the old argument's own content
shows that the leg it called generative generates nothing.

## The re-founding, and it is stronger

The conclusion does not merely survive on the correct leg — it becomes a theorem about a
**retraction**, and every step is shipped:

1. **A return face lands in its own weld.** `returnFace_maps_into_weld` — general, over any type:
   idempotence puts the image in the fixed locus. This is the law; the rest is instantiation.
2. **The collapse IS a return face** (`gccCollapse_is_the_returnFace`), whose weld is the self-dual
   line.
3. **And it annihilates the radial.** `the_collapse_annihilates`: `radialDisp (gccCollapse s) = 0 *
   radialDisp s` — multiplier `0`. It does not *fail to move* the magnitude, it **destroys** it.
   Meanwhile it preserves the isometric coordinate exactly.
4. **The section conserves everything** (`transmit s = s`), and on the cover realization the
   generator's output is the collapse of the section's output
   (`TheReturnIsRealizedOnTheCover.the_radial_presentation_on_the_cover`).

Hence the return's image is the weld — `collapse_image_is_the_weld` — and the closure's antecedent
holds on that image directly (`collapse_image_has_no_external_referent`), with no appeal to any
winding coordinate.

**The difference this makes.** The old route reached the weld by claiming generation could not move
radially. The true situation is the opposite and stronger: generation moves the radial register
maximally — it annihilates it — and *that* is why its image is the weld. Retraction, not confinement.

## What was true in the old module, kept and correctly labelled (§5)

That the deck's forward step is purely isometric, and that it preserves the radial coordinate, are
**true** — they are just facts about the *forward* step, which is not the generator.
`forward_step_is_purely_isometric` and `forward_step_preserves_radial` are kept under their own names
with their signatures unchanged, so the one module that consumed them needs only its import line
changed. They now sit under a heading that says what they are about.

## What is proved

F (0-sorry, no `native_decide`, this module): that the cycle's welds are empty, so a weld is not a
residence; the general return-face law and its two instantiations; that the collapse is a return face
which annihilates the radial and preserves the isometric; that its image lies on the self-dual line
and satisfies `NoExternalReferent`; the generator's output on the cover realization as the collapse of
the section's output; and the forward-step facts of §5, correctly labelled.

**On the RH antecedent.** `SpectralGPNStrongInstantiation.gpnStrong_forces_onLine` takes
`NoExternalReferent ρ` as an explicit antecedent. §4 discharges it **on the collapse's image** — for
every `s`, `NoExternalReferent (gccCollapse s)` — which is a sharper and smaller claim than the old
module's, and does not route through the placement residual that module named (*that a cascade term's
scale coordinate is its winding, recentred*). **That placement is not repaired here and is not used
here**; the maintainer's 2026-09-03 correction is that it drops the radial register entirely, since
the radial displacement comes from the return's action and not from the deck. Anything still resting
on it should be re-examined.

NOT claimed: that all RET content is in the collapse's image. What is proved is that the image of the
return's collapse factor is the weld.

On the coupling quotient no generated term is in `gccF`'s image
(`GeneratedTermsAreRealizedOnTheWeld.no_generated_term_is_a_collapse_output`, downstream, cited by
name). On the cover realization every generated term has real part `½` and is fixed by `gccCollapse`
(`GeneratedTermsAreRealizedOnTheWeld.generated_terms_are_realized_on_the_weld`).

`TheRealizationIsTheSpiral.spiral` carries the quotient's `gccF` to `ℂ`'s `gccCollapse` at every
winding, and `spiral_generated_content_has_no_external_referent` gives every generated term's
realization real part `½`, no external referent and `SelfRelates`, for every winding and every bedrock
scale (`no_realization_of_the_collapse_moves_the_isometric`, `the_isometric_leg_is_unique`).
-/

import RET.Convergence.TheDeckIsTheDegreeSpectrum
import RET.Convergence.ReturnFaceIsTheSymmetrization
import RET.Convergence.OnlyTheCascadeGenerates
import RET.Convergence.SigmaTLegsOnTheWeldLine
import RET.Convergence.RETRiemannClosureNative
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.TheReturnRetractsToTheWeld

open Complex
open RET.Convergence.GPNStrongReturnFlow (GenC)
open RET.Convergence.SevenCouplingTower (TowerLevel)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (deckHom pitch)
open RET.Convergence.TheDeckIsTheDegreeSpectrum
  (winding winding_irc one_forward_step_is_one_deck_generator
   one_return_step_is_one_deck_generator_back every_deck_point_is_a_winding)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.GranularAmbientViewAsPointing (radialDisp transmit)
open RET.Convergence.ReturnFaceIsTheSymmetrization
  (IsReturnFace Weld returnFace_maps_into_weld returnFace_fixes_the_weld
   gccCollapse_is_the_returnFace cycle_welds_are_empty)
open RET.Convergence.RETRiemannClosureNative (SelfRelates selfRelates_iff_onWeld)
open RET.Convergence.SpectralGPNStrongInstantiation (NoExternalReferent spectral_instantiation)

universe u

/-! ## §1 — a weld is a FIXED LOCUS, not a residence -/

/-- **F (re-exported) — the closure cycle's welds are EMPTY.** No content of the cycle is at its
weld, for any of the three half-turns. So a weld is not somewhere content sits; the phrase "content
on the weld" names something the substrate rules out. -/
theorem the_cycles_welds_are_empty :
    Weld RET.Convergence.JitterbugHalfSystolePassage.dualOp =
      (∅ : Set RET.Convergence.JitterbugHalfSystolePassage.Corner) :=
  cycle_welds_are_empty.2.1

/-- **F (re-exported) — and the weld lies outside the cycle**, existing one level out as the
self-dual body. Content is *carried to* a weld; it does not reside there. -/
theorem the_weld_lies_outside :
    (∀ c : RET.Convergence.JitterbugHalfSystolePassage.Corner,
      ¬ RET.Convergence.JitterbugHalfSystolePassage.SelfDual c.count) ∧
    RET.Convergence.JitterbugHalfSystolePassage.SelfDual
      RET.Convergence.JitterbugHalfSystolePassage.Platonic.tetra.count :=
  ⟨RET.Convergence.ReturnFaceIsTheSymmetrization.no_corner_selfDual_derived,
   RET.Convergence.JitterbugHalfSystolePassage.tetra_selfDual⟩

/-! ## §2 — the law: a return face lands in its own weld -/

/-- **F (re-exported) — THE LAW.** A return face's image lies in its own weld, over any type: its
idempotence puts the image in its own fixed locus, and the weld clause converts that into being fixed
by the exchange. Everything below is this law instantiated. -/
theorem a_return_face_lands_in_its_weld {X : Type*} {σ C : X → X}
    (h : IsReturnFace σ C) (x : X) : C x ∈ Weld σ :=
  returnFace_maps_into_weld h x

/-- **F (re-exported) — and it moves nothing already welded.** So the weld is the retraction's fixed
set, which is what makes "the image" the right notion and "residence" the wrong one. -/
theorem a_return_face_fixes_the_weld {X : Type*} {σ C : X → X}
    (h : IsReturnFace σ C) {x : X} (hx : x ∈ Weld σ) : C x = x :=
  returnFace_fixes_the_weld h hx

/-! ## §3 — the collapse is a return face, and it ANNIHILATES the radial -/

/-- **F (re-exported) — the collapse is a return face** of the functional-equation reflection. -/
theorem the_collapse_is_a_return_face :
    IsReturnFace RET.Convergence.RHConverterFixedPointAssembly.zUnifier gccCollapse :=
  gccCollapse_is_the_returnFace

/-- **F (re-exported) — THE ANNIHILATING FACTOR.** The collapse's multiplier on the radial
displacement is `0`. It does not scale the magnitude, it destroys it — the strongest possible action
on that register, and the opposite of the old module's claim that generation could not act there. -/
theorem the_collapse_annihilates_the_radial (s : ℂ) :
    radialDisp (gccCollapse s) = 0 * radialDisp s :=
  RET.Convergence.OnlyTheCascadeGenerates.the_collapse_annihilates s

/-- **F — while preserving the isometric coordinate exactly.** The two registers are treated
oppositely by the one map: annihilated and preserved. -/
theorem the_collapse_preserves_the_isometric (s : ℂ) : (gccCollapse s).im = s.im := rfl

/-- **F — so the collapse's image is on the self-dual line.** -/
theorem collapse_image_re (s : ℂ) : (gccCollapse s).re = 1 / 2 := rfl

/-- **F (assembled) — THE RETURN'S IMAGE IS THE WELD.** The collapse is a return face, so its image
lies in its own weld by the general law; and that weld is the self-dual line. The weld is reached by
retraction, not inhabited by persistence. -/
theorem collapse_image_is_the_weld (s : ℂ) :
    gccCollapse s ∈ Weld RET.Convergence.RHConverterFixedPointAssembly.zUnifier ∧
    (gccCollapse s).re = 1 / 2 :=
  ⟨a_return_face_lands_in_its_weld the_collapse_is_a_return_face s, collapse_image_re s⟩

/-! ## §4 — the section, and the antecedent discharged on the collapse's image -/

/-- **F (re-exported) — the section conserves everything.** -/
theorem the_section_conserves (s : ℂ) : transmit s = s :=
  RET.Convergence.OnlyTheCascadeGenerates.the_section_conserves s

/-- **F — THE ANTECEDENT, DISCHARGED ON THE IMAGE.** Everything in the collapse's image satisfies
`NoExternalReferent` — its source and sink roles coincide. Directly, from the image being on the
line: no winding coordinate, no recentring, and no appeal to the placement residual. -/
theorem collapse_image_has_no_external_referent (s : ℂ) : NoExternalReferent (gccCollapse s) :=
  (spectral_instantiation (gccCollapse s)).2.mpr (collapse_image_re s)

/-- **F — and it is the self-relation.** `SelfRelates` and `NoExternalReferent` are the same
proposition, so the collapse's image is the self-relation's own content. -/
theorem collapse_image_selfRelates (s : ℂ) : SelfRelates (gccCollapse s) :=
  (selfRelates_iff_onWeld _).mpr (collapse_image_re s)

/-- **F (assembled) — the retraction, end to end.** The section conserves everything; the collapse
annihilates the radial and preserves the isometric; its image is on the self-dual line, carries no
external referent, and is the self-relation. -/
theorem the_return_retracts_to_the_weld (s : ℂ) :
    (transmit s = s) ∧
    (radialDisp (gccCollapse s) = 0 * radialDisp s) ∧
    ((gccCollapse s).im = s.im) ∧
    ((gccCollapse s).re = 1 / 2) ∧
    NoExternalReferent (gccCollapse s) ∧
    SelfRelates (gccCollapse s) :=
  ⟨the_section_conserves s, the_collapse_annihilates_the_radial s,
   the_collapse_preserves_the_isometric s, collapse_image_re s,
   collapse_image_has_no_external_referent s, collapse_image_selfRelates s⟩

/-! ## §5 — the forward step: true facts, correctly labelled

These were the old module's theorems. They are true and they are kept, but they are facts about the
**forward** step of the cascade — the leg that is *not* the generator. Nothing about generation
follows from them, which is precisely the error the old module made. -/

/-- **F — the deck generator carries no radial part.** `deckHom n = n·(pitch·i)` is purely imaginary:
the pitch is the *isometric* extent of one winding. -/
theorem deckHom_re (n : ℤ) : (deckHom n).re = 0 := by
  simp [deckHom]

/-- **F — so every cascade term's winding is purely isometric.** A count of turns has no radial
part — a fact about the *deck*, not about generation. -/
theorem winding_re_zero {α : Type u} (g : GenC α) : (winding g).re = 0 := by
  unfold winding
  exact deckHom_re _

/-- **F — a FORWARD step advances the winding by exactly one pitch, purely imaginary.** True, and
about the forward leg: an isometry, hence not the generator. -/
theorem forward_step_is_purely_isometric {α : Type u} (L : TowerLevel) (x : GenC α) :
    winding (GenC.fwd L x) - winding x = (pitch : ℂ) * Complex.I := by
  rw [one_forward_step_is_one_deck_generator]
  ring

/-- **F — and it does not move the radial coordinate at all.** Again: a fact about the forward leg.
The generator, by contrast, moves that register maximally — it annihilates it (§3). -/
theorem forward_step_preserves_radial {α : Type u} (L : TowerLevel) (x : GenC α) :
    (winding (GenC.fwd L x)).re = (winding x).re := by
  rw [winding_re_zero, winding_re_zero]

/-- **F — the RETURN step moves the deck by one generator back.** Stated beside the forward one so
the contrast is visible: the two legs move the same lattice in opposite directions, and it is the
return that carries the generative content. -/
theorem return_step_is_one_generator_back {α : Type u} (L : TowerLevel) (x : GenC α) :
    winding (GenC.ret L x) = winding x - (pitch : ℂ) * Complex.I :=
  one_return_step_is_one_deck_generator_back L x

/-- **F (re-exported) — and the deck is realised by the cascade**, point for point. -/
theorem every_winding_is_realised {α : Type u} (n : ℤ) :
    ∃ g : GenC α, winding g = deckHom n :=
  every_deck_point_is_a_winding n

/-! ## §6 — capstone -/

/-- **F (capstone) — the return retracts to the weld.**

(i) A weld is a **fixed locus**, not a residence: the closure cycle's welds are empty, so no content
of the cycle is ever at its weld, and the weld exists one level out.
(ii) The law is that a **return face lands in its own weld** — general, over any type.
(iii) The collapse is such a face; it **annihilates** the radial register (multiplier `0`) while
preserving the isometric one; so its image is the self-dual line.
(iv) On the cover realization the generator's output is the collapse of the section's output.
(v) Hence the closure's antecedent holds on that image directly: everything there carries no external
referent and is the self-relation.

The superseded module reached (v) by claiming generation could not act radially. The truth is the
reverse and stronger: it acts there maximally, and that is why the image is the weld. -/
theorem the_return_retracts_to_the_weld_capstone :
    (Weld RET.Convergence.JitterbugHalfSystolePassage.dualOp =
      (∅ : Set RET.Convergence.JitterbugHalfSystolePassage.Corner)) ∧
    (∀ {X : Type} {σ C : X → X}, IsReturnFace σ C → ∀ x : X, C x ∈ Weld σ) ∧
    (IsReturnFace RET.Convergence.RHConverterFixedPointAssembly.zUnifier gccCollapse) ∧
    (∀ s : ℂ, radialDisp (gccCollapse s) = 0 * radialDisp s) ∧
    (∀ s : ℂ, (gccCollapse s).im = s.im) ∧
    (∀ s : ℂ, (gccCollapse s).re = 1 / 2) ∧
    (∀ s : ℂ, NoExternalReferent (gccCollapse s)) ∧
    (∀ {α : Type} (b : ℂ) (q : RET.Convergence.GPNStrongFullCouplingLaws.GenF α),
      RET.Convergence.TheReturnIsRealizedOnTheCover.coverQ b
          (RET.Convergence.GPNStrongFullCouplingLaws.integrationF q) =
        RET.Convergence.TheReturnIsRealizedOnTheCover.coverQ b
          (RET.Convergence.GPNStrongFullCouplingLaws.gccF
            (RET.Convergence.GPNStrongFullCouplingLaws.granularF q))) :=
  ⟨the_cycles_welds_are_empty,
   fun h x => a_return_face_lands_in_its_weld h x,
   the_collapse_is_a_return_face,
   the_collapse_annihilates_the_radial,
   the_collapse_preserves_the_isometric,
   collapse_image_re,
   collapse_image_has_no_external_referent,
   fun b q => RET.Convergence.TheReturnIsRealizedOnTheCover.the_radial_presentation_on_the_cover b q⟩

/-! ## Axiom footprint -/

#print axioms the_cycles_welds_are_empty
#print axioms the_weld_lies_outside
#print axioms a_return_face_lands_in_its_weld
#print axioms a_return_face_fixes_the_weld
#print axioms the_collapse_is_a_return_face
#print axioms the_collapse_annihilates_the_radial
#print axioms the_collapse_preserves_the_isometric
#print axioms collapse_image_re
#print axioms collapse_image_is_the_weld
#print axioms the_section_conserves
#print axioms collapse_image_has_no_external_referent
#print axioms collapse_image_selfRelates
#print axioms the_return_retracts_to_the_weld
#print axioms deckHom_re
#print axioms winding_re_zero
#print axioms forward_step_is_purely_isometric
#print axioms forward_step_preserves_radial
#print axioms return_step_is_one_generator_back
#print axioms the_return_retracts_to_the_weld_capstone

end RET.Convergence.TheReturnRetractsToTheWeld
