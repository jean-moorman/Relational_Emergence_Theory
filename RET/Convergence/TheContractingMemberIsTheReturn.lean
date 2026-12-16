/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheContractingMemberIsTheReturn — on the radial pair `{λ⁻¹, λ}` the forward leg reads the expanding
  member and the return leg the contracting one: the forward leg advances the ruler by one rung, a
  factor `φ²`, and the return's face carries content to the weld, which only the contracting member
  approaches; the leg swap is the pair's exchange, and the labelling is the only one meeting both

## ⚠ AUDIT 2026-10-06 — content is not off the weld

The module reads the pair's members as moving content toward or away from the weld
(`contracting_member_moves_toward_the_weld`, `expanding_member_moves_away_from_the_weld`,
`contracting_member_reaches_the_return`, `the_leg_labelling_is_pinned`). Content does not sit off the weld: the weld is the bridge's reconciliation of the two registers'
binary content, and content off it would carry an external referent. So `radialDisp s = Re s − ½` is not
a coordinate of content that can be non-zero and be moved; the `iff`s that characterize the line stand,
and readings of expansion away from the weld or contraction back to it do not. The radial content is
the rung: one advance per passage, the factor `φ²` on the scale reading from within and `+1` on the
carried count from outside (`TheRealizationIsTheSpiral.one_advance_two_readings`); the realization on
that target is `TheRealizationIsTheSpiral` §2b (maintainer, 2026-10-06). Standing:
the pair labelled by the legs, the leg swap as the pair's exchange, and the forward leg reading the rung
`φ²` (`the_forward_leg_reads_the_rung`).

## The pair, labelled by the legs

`pairAtLeg λ` sends the forward leg to `λ` and the return leg to `λ⁻¹`. The leg swap of
`TheLegsForceTheDoubling` is the pair's own exchange, inversion (`the_leg_swap_is_the_pairs_exchange`),
and the two members multiply to `1` (`pairAtLeg_product`).

## The forward leg reads the expanding member

The forward leg advances the depth ruler: one rung up multiplies the scale by `φ² > 1`
(`TheLegsForceTheDoubling.rung_step`), so its member at the doubled level is `φ²`
(`the_forward_leg_reads_the_rung`).

## The return leg reads the contracting member

The return's face annihilates the radial register, so its image is the weld (`the_return_annihilates`,
`the_returns_image_is_the_weld`). A member scales the distance to the weld by its absolute value
(`member_scales_the_distance`): one step of the contracting member strictly decreases the distance
(`contracting_member_moves_toward_the_weld`), one step of the expanding member strictly increases it
(`expanding_member_moves_away_from_the_weld`), and the contracting member's iterates converge to the
return's multiplier `0` (`contracting_member_reaches_the_return`).

## The pin

For `λ > 1`, a labelling of the pair by the legs whose return member moves content toward the weld is
`pairAtLeg λ` (`the_leg_labelling_is_pinned`); the swapped labelling moves the return's member away
(`the_swapped_labelling_fails`). At the doubled level the return's member is the shipped contraction
flow's unit-time factor `(φ²)⁻¹` (`the_generative_member_is_the_contracting_one`).
-/

import RET.Convergence.TheGenuinePairHasAContractingMember
import RET.Convergence.TheLegsForceTheDoubling
import RET.Convergence.IdempotentLawForcesTheFaceMultiplier
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheContractingMemberIsTheReturn

open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)
open RET.Convergence.TheLegsForceTheDoubling (legSwap rung_step)
open RET.Convergence.MutualForcingNoSelfMediation (pairExchange)
open RET.Convergence.RadialBinaryCollapseIsTheTraceBoundary (exchange_is_inversion)
open RET.Convergence.TheGenuinePairHasAContractingMember (the_genuine_pair_has_a_contracting_member)
open RET.Convergence.GranularAmbientViewAsPointing (radialDisp closure_is_radial_vanishing)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.TheIdentificationIsTheCollapse (gccCollapse_multiplier)
open RET.Convergence.InternalSelfRelationClosure
  (internalSelfRel internalSelfRel_scales_radial internalSelfRel_iterate_radial)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (scaleAddress)

/-! ## §1 — the pair, labelled by the legs -/

/-- The radial pair labelled by the legs: the forward leg's member is `λ`, the return leg's `λ⁻¹`. -/
noncomputable def pairAtLeg (lam : ℝ) : Leg → ℝ
  | .forward => lam
  | .back => lam⁻¹

theorem pairAtLeg_forward (lam : ℝ) : pairAtLeg lam Leg.forward = lam := rfl

theorem pairAtLeg_back (lam : ℝ) : pairAtLeg lam Leg.back = lam⁻¹ := rfl

/-- **F — the two members multiply to `1`.** -/
theorem pairAtLeg_product (lam : ℝ) (h : lam ≠ 0) :
    pairAtLeg lam Leg.forward * pairAtLeg lam Leg.back = 1 :=
  mul_inv_cancel₀ h

/-- **F — the leg swap is the pair's exchange.** Inversion carries each leg's member to the other's. -/
theorem the_leg_swap_is_the_pairs_exchange (lam : ℝ) (l : Leg) :
    pairExchange 1 (pairAtLeg lam l) = pairAtLeg lam (legSwap l) := by
  cases l
  · exact exchange_is_inversion lam
  · show pairExchange 1 lam⁻¹ = lam
    rw [exchange_is_inversion, inv_inv]

/-! ## §2 — the forward leg reads the expanding member -/

/-- **F — the forward leg advances the ruler by one rung, a factor `φ² > 1`.** So its member at the
doubled level is the expanding one. -/
theorem the_forward_leg_reads_the_rung (d : ℝ) :
    scaleAddress (d + 1) =
      scaleAddress d *
        pairAtLeg (RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi
          ^ 2) Leg.forward ∧
    1 < RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi ^ 2 :=
  ⟨rung_step d, RET.Convergence.TheGenuinePairHasAContractingMember.phiSq_gt_one⟩

/-! ## §3 — the return leg reads the contracting member -/

/-- **F (re-exported) — the return's face annihilates the radial register.** -/
theorem the_return_annihilates (s : ℂ) : radialDisp (gccCollapse s) = 0 * radialDisp s :=
  gccCollapse_multiplier s

/-- **F — so the return's image has vanishing radial displacement.** -/
theorem the_returns_image_is_the_weld (s : ℂ) : radialDisp (gccCollapse s) = 0 := by
  rw [the_return_annihilates]
  ring

/-- **F (re-exported) — and vanishing radial displacement is the weld.** -/
theorem weld_is_radial_vanishing (s : ℂ) : radialDisp s = 0 ↔ s.re = 1 / 2 :=
  closure_is_radial_vanishing s

/-- **F — a member scales the distance to the weld by its own absolute value.** -/
theorem member_scales_the_distance (mu : ℝ) (s : ℂ) :
    |radialDisp (internalSelfRel mu s)| = |mu| * |radialDisp s| := by
  rw [internalSelfRel_scales_radial mu s, abs_mul]

/-- **F — the contracting member moves toward the weld**: one step strictly decreases the distance,
off the weld. -/
theorem contracting_member_moves_toward_the_weld {lam : ℝ} (h : 1 < lam) (s : ℂ)
    (hs : radialDisp s ≠ 0) :
    |radialDisp (internalSelfRel lam⁻¹ s)| < |radialDisp s| := by
  obtain ⟨-, hpos, hlt⟩ := the_genuine_pair_has_a_contracting_member h
  have hd : 0 < |radialDisp s| := abs_pos.mpr hs
  rw [member_scales_the_distance, abs_of_pos hpos]
  nlinarith [hlt, hd]

/-- **F — the expanding member moves away from it**: one step strictly increases the distance, off the
weld. -/
theorem expanding_member_moves_away_from_the_weld {lam : ℝ} (h : 1 < lam) (s : ℂ)
    (hs : radialDisp s ≠ 0) :
    |radialDisp s| < |radialDisp (internalSelfRel lam s)| := by
  have hd : 0 < |radialDisp s| := abs_pos.mpr hs
  rw [member_scales_the_distance, abs_of_pos (by linarith : (0 : ℝ) < lam)]
  nlinarith [h, hd]

/-- **F — the contracting member reaches the return**: its iterates drive the radial displacement to
`0`, the return's multiplier. -/
theorem contracting_member_reaches_the_return {lam : ℝ} (h : 1 < lam) (s : ℂ) :
    Filter.Tendsto (fun n : ℕ => radialDisp ((internalSelfRel lam⁻¹)^[n] s))
      Filter.atTop (nhds 0) := by
  obtain ⟨-, hpos, hlt⟩ := the_genuine_pair_has_a_contracting_member h
  have hfun : (fun n : ℕ => radialDisp ((internalSelfRel lam⁻¹)^[n] s))
      = fun n : ℕ => lam⁻¹ ^ n * radialDisp s := by
    funext n
    exact internalSelfRel_iterate_radial lam⁻¹ s n
  rw [hfun]
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hpos) hlt
  simpa using hpow.mul_const (radialDisp s)

/-! ## §4 — the pin -/

/-- **F — on the leg labelling, the return's member moves toward the weld and the forward leg's away.** -/
theorem the_return_member_moves_toward_the_weld {lam : ℝ} (h : 1 < lam) (s : ℂ)
    (hs : radialDisp s ≠ 0) :
    radialDisp (gccCollapse s) = 0 ∧
    |radialDisp (internalSelfRel (pairAtLeg lam Leg.back) s)| < |radialDisp s| ∧
    |radialDisp s| < |radialDisp (internalSelfRel (pairAtLeg lam Leg.forward) s)| :=
  ⟨the_returns_image_is_the_weld s, contracting_member_moves_toward_the_weld h s hs,
   expanding_member_moves_away_from_the_weld h s hs⟩

/-- **F — THE PIN.** For `λ > 1`, any labelling of the pair `{λ, λ⁻¹}` by the two legs whose return
member moves some point off the weld toward it is `pairAtLeg λ`. -/
theorem the_leg_labelling_is_pinned {lam : ℝ} (h : 1 < lam) (m : Leg → ℝ)
    (hpair : (m Leg.forward = lam ∧ m Leg.back = lam⁻¹) ∨ (m Leg.forward = lam⁻¹ ∧ m Leg.back = lam))
    (s : ℂ) (hs : radialDisp s ≠ 0)
    (htoward : |radialDisp (internalSelfRel (m Leg.back) s)| < |radialDisp s|) :
    m = pairAtLeg lam := by
  rcases hpair with ⟨hf, hb⟩ | ⟨hf, hb⟩
  · funext l; cases l
    · exact hf
    · exact hb
  · exfalso
    rw [hb] at htoward
    exact absurd htoward (not_lt.mpr (le_of_lt (expanding_member_moves_away_from_the_weld h s hs)))

/-- **F — the swapped labelling fails**: its return member moves content away from the weld. -/
theorem the_swapped_labelling_fails {lam : ℝ} (h : 1 < lam) (s : ℂ) (hs : radialDisp s ≠ 0) :
    ¬ (|radialDisp (internalSelfRel (pairAtLeg lam (legSwap Leg.back)) s)| < |radialDisp s|) :=
  not_lt.mpr (le_of_lt (expanding_member_moves_away_from_the_weld h s hs))

/-- **F — at the doubled level the return's member is the shipped contraction flow's unit-time factor,
`(φ²)⁻¹`, and it moves content toward the weld.** -/
theorem the_generative_member_is_the_contracting_one (s : ℂ) (hs : radialDisp s ≠ 0) :
    (∀ z : ℂ, RET.Convergence.GenerativeContractionFlow.contractionFlow
        RET.Convergence.GenerativeContractionFlow.lambda0 1 z
          = (((RET.Convergence.GL2ZMobiusOrbits.phi ^ 2)⁻¹ : ℝ) : ℂ) * z) ∧
    pairAtLeg (RET.Convergence.GL2ZMobiusOrbits.phi ^ 2) Leg.back
      = (RET.Convergence.GL2ZMobiusOrbits.phi ^ 2)⁻¹ ∧
    |radialDisp (internalSelfRel
        (pairAtLeg (RET.Convergence.GL2ZMobiusOrbits.phi ^ 2) Leg.back) s)| < |radialDisp s| :=
  ⟨RET.Convergence.TheGenuinePairHasAContractingMember.contractionFlow_unit_is_the_contracting_member,
   pairAtLeg_back _,
   contracting_member_moves_toward_the_weld
     RET.Convergence.TheGenuinePairHasAContractingMember.phiSq_gt_one s hs⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — the contracting member is the return.**

(i) Labelled by the legs, the pair's members multiply to `1`, and the leg swap is the pair's exchange.
(ii) The forward leg advances the ruler one rung, a factor `φ² > 1`: it reads the expanding member.
(iii) The return's image is the weld; the contracting member moves content toward it and converges to
the return's multiplier, while the expanding member moves content away.
(iv) For `λ > 1` the leg labelling is the only one whose return member moves content toward the weld;
the swapped labelling fails. -/
theorem the_contracting_member_is_the_return :
    (∀ lam : ℝ, lam ≠ 0 → pairAtLeg lam Leg.forward * pairAtLeg lam Leg.back = 1) ∧
    (∀ (lam : ℝ) (l : Leg), pairExchange 1 (pairAtLeg lam l) = pairAtLeg lam (legSwap l)) ∧
    (∀ d : ℝ, scaleAddress (d + 1) =
      scaleAddress d *
        pairAtLeg (RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi
          ^ 2) Leg.forward) ∧
    (∀ s : ℂ, radialDisp (gccCollapse s) = 0) ∧
    (∀ lam : ℝ, 1 < lam → ∀ s : ℂ, radialDisp s ≠ 0 →
      |radialDisp (internalSelfRel (pairAtLeg lam Leg.back) s)| < |radialDisp s| ∧
      |radialDisp s| < |radialDisp (internalSelfRel (pairAtLeg lam Leg.forward) s)|) ∧
    (∀ lam : ℝ, 1 < lam → ∀ s : ℂ,
      Filter.Tendsto (fun n : ℕ => radialDisp ((internalSelfRel lam⁻¹)^[n] s))
        Filter.atTop (nhds 0)) ∧
    (∀ lam : ℝ, 1 < lam → ∀ m : Leg → ℝ,
      ((m Leg.forward = lam ∧ m Leg.back = lam⁻¹) ∨ (m Leg.forward = lam⁻¹ ∧ m Leg.back = lam)) →
      ∀ s : ℂ, radialDisp s ≠ 0 →
      |radialDisp (internalSelfRel (m Leg.back) s)| < |radialDisp s| → m = pairAtLeg lam) :=
  ⟨pairAtLeg_product, the_leg_swap_is_the_pairs_exchange,
   fun d => (the_forward_leg_reads_the_rung d).1,
   the_returns_image_is_the_weld,
   fun _ h s hs => (the_return_member_moves_toward_the_weld h s hs).2,
   fun _ h s => contracting_member_reaches_the_return h s,
   fun _ h m hp s hs ht => the_leg_labelling_is_pinned h m hp s hs ht⟩

/-! ## Axiom footprint -/

#print axioms pairAtLeg_product
#print axioms the_leg_swap_is_the_pairs_exchange
#print axioms the_forward_leg_reads_the_rung
#print axioms the_return_annihilates
#print axioms the_returns_image_is_the_weld
#print axioms member_scales_the_distance
#print axioms contracting_member_moves_toward_the_weld
#print axioms expanding_member_moves_away_from_the_weld
#print axioms contracting_member_reaches_the_return
#print axioms the_return_member_moves_toward_the_weld
#print axioms the_leg_labelling_is_pinned
#print axioms the_swapped_labelling_fails
#print axioms the_generative_member_is_the_contracting_one
#print axioms the_contracting_member_is_the_return

end RET.Convergence.TheContractingMemberIsTheReturn
