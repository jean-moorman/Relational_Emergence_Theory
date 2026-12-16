/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheUnitsInternalCoupling — the unit's own coupling is the internal one, so its face SCALES the
  radial register and fixes the isometric; that face is the first in the level ladder that is not
  idempotent, and the lift off a partial weld is that same scaling read on the magnitude

## What this transposes

`LevelAnchoringIsForced` anchors the seven couplings to the seven levels with no freedom
(`unique_anchoring`), and at position **V** it puts the **internal** coupling at the **unit** level.
Everything the internal coupling is, the unit therefore is — and the internal coupling is the one
whose action is `x(x) = x` recurring locally: `InternalSelfRelationClosure.internalSelfRel`, which
scales the radial coordinate and leaves the frequency alone.

Until now that lived in `Convergence`, over an abstract factor `lam`, attached to no level. This
module instantiates it at the unit, at the forced factor, and draws out the three consequences that
matter for the model.

**§1 — the unit's face.** `unitFace = internalSelfRel φ²` acts on the two registers and on nothing
else: it multiplies the radial displacement by `φ²` (`unitFace_scales_radial`) and returns the
isometric coordinate unchanged (`unitFace_fixes_isometric`, by `rfl`). Two registers, one multiplier
each — which is what a face is.

**§2 — it is the first face in the ladder that is not idempotent.** The granular coupling one level
down *conveys*: `transmit_conserves_radial` gives it multiplier `1`. The unit's multiplier is `φ²`,
and `φ² > 1`, so composing the unit's face with itself is not the face again
(`unitFace_not_idempotent`). An idempotent identifies and a conveying face carries; only an
amplifying one can generate, and the unit is where the ladder first amplifies.

**§3 — its fixed locus is the weld, and off the weld content escapes.** `unit_fixed_iff_weld`:
the unit's self-relation holds exactly at `Re = ½`. `unit_offweld_escapes`: off it, the content is
not stable under the cascade at all — its radial defect grows by `φ²` per closure. So the unit does
not merely *have* a fixed point; being off it is unstable, which is what makes the weld an attractor
of the level's own dynamics rather than a label on it.

**§4 — THE LIFT IS THIS SCALING, READ ON THE MAGNITUDE.** `WaveCycleClosure.radial_accumulates_off_S`
says an element off the weld set gains `+1` of radial *coordinate* per cycle. The scale reading
carries addition to multiplication (`group_law`) with one closure worth `φ²`
(`unit_depth_is_closure_quantum`), so that same element's *magnitude* is multiplied by `φ²` per
cycle — `lift_reads_as_the_internal_scaling`. And that is the very factor
`internalSelfRel_iterate_radial` gives for `n` applications of the unit's face
(`the_lift_and_the_internal_coupling_share_the_factor`).

So the partial weld's accumulation and the internal coupling's scaling are **one object in two
registers' vocabularies**, not two mechanisms that would each need building. The producer the model
lacks is the unit's own face.

## Honest scope

F (0-sorry, no `native_decide`, this module): the unit's face and its action on both registers; its
non-idempotence and the contrast with the conveying face below; the fixed locus and the instability
off it; the natural-power scale law; the lift's magnitude reading; and the shared factor.

**On the naming, which is not an identification.** `LevelAnchoringIsForced.unique_anchoring` proves
the coupling↔level map is the unique one consistent with the ladder, so which coupling sits at which
level is derived, not deferred. What remains is a *label*, and a label is not an identification. No
domain term occurs in any statement below, which is why the labels could be changed without touching
a proof.

**What this module does and does not instantiate.** The internal coupling has nine cells
(`SharedPositionIsBareAndArticulated.internal_is_views_times_roles`, three views × three roles) and
this one instantiates the **bridge** column's endomorphism — the column carrying the multiplier.
`TheUnitsThreeColumnsAreSeparatedByScope` takes the other two, and finds that they are separated by
what each reading **determines** rather than by any action on the registers: two maps with the same
two-register action are the same map, so the register route to a discrete or spectral endomorphism is
closed by theorem, not merely unexplored. A reading is not a motion, and only the bridge column
carries a multiplier.
-/

import RET.Convergence.InternalSelfRelationClosure
import RET.Neuro.WaveCycleClosure
import RET.Neuro.SharedPositionIsBareAndArticulated
import RET.Foundations.GroundedRoutes.Correspondences.CouplingFactorSetFromHopfTower
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheUnitsInternalCoupling

open RET.Convergence.GL2ZMobiusOrbits (phi phi_sq one_lt_phi)
open RET.Convergence.GranularAmbientViewAsPointing (radialDisp transmit transmit_conserves_radial)
open RET.Convergence.InternalSelfRelationClosure
  (CascadeStable internalSelfRel internalSelfRel_scales_radial internalSelfRel_iterate_radial
   internalSelfRel_fixed_iff_onLine offline_escapes)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (scaleAddress group_law)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (scaleAddress_zero)
open RET.Foundations.GroundedRoutes.Correspondences.CouplingFactorSetFromHopfTower
  (unit_depth_is_closure_quantum)
open RET.Neuro.WaveCycleClosure (cycle radial_accumulates_off_S)

/-! ## §1 — the unit's face -/

/-- **The unit's face**: the internal coupling at the forced trace-scaling factor. Not a new
construction — `internalSelfRel` instantiated at the level the anchoring puts it. -/
noncomputable def unitFace : ℂ → ℂ := internalSelfRel (phi ^ 2)

/-- **F — the face multiplies the radial displacement by `φ²`.** -/
theorem unitFace_scales_radial (s : ℂ) :
    radialDisp (unitFace s) = phi ^ 2 * radialDisp s :=
  internalSelfRel_scales_radial _ s

/-- **F — and returns the isometric coordinate unchanged.** The two registers, one multiplier each:
this is the face's whole content, and there is no third datum for it to carry. -/
theorem unitFace_fixes_isometric (s : ℂ) : (unitFace s).im = s.im := rfl

/-- **F — the two-register action, assembled.** -/
theorem unitFace_two_register_action (s : ℂ) :
    radialDisp (unitFace s) = phi ^ 2 * radialDisp s ∧ (unitFace s).im = s.im :=
  ⟨unitFace_scales_radial s, unitFace_fixes_isometric s⟩

/-! ## §2 — it is the first face in the ladder that amplifies -/

/-- **F — the multiplier exceeds one.** -/
theorem phiSq_gt_one : 1 < phi ^ 2 := by nlinarith [phi_sq, one_lt_phi]

theorem phiSq_ne_one : phi ^ 2 ≠ 1 := phiSq_gt_one.ne'

/-- **F (re-exported) — the level below CONVEYS**: the granular coupling's transmission leaves the
radial displacement exactly as it found it, i.e. multiplier `1`. -/
theorem the_level_below_conveys (s : ℂ) : radialDisp (transmit s) = radialDisp s :=
  transmit_conserves_radial s

/-- **F — the unit's face is NOT idempotent.** Composing it with itself multiplies the radial
displacement by `φ⁴`, not `φ²`, and the two differ because `φ² ≠ 1`. An idempotent identifies and a
conveying face carries; only an amplifying face can generate, and this is where the ladder first
amplifies. -/
theorem unitFace_not_idempotent : unitFace ∘ unitFace ≠ unitFace := by
  intro h
  have h0 : radialDisp ((unitFace ∘ unitFace) (0 : ℂ)) = radialDisp (unitFace (0 : ℂ)) := by
    rw [h]
  simp only [Function.comp_apply] at h0
  rw [unitFace_scales_radial, unitFace_scales_radial] at h0
  have hr : radialDisp (0 : ℂ) = -(1 / 2) := by
    show (0 : ℂ).re - 1 / 2 = -(1 / 2)
    simp
  rw [hr] at h0
  nlinarith [h0, phiSq_gt_one]

/-- **F (assembled) — conveying below, amplifying at the unit.** The two multipliers are `1` and
`φ²`, and they differ. -/
theorem the_ladder_first_amplifies_at_the_unit :
    (∀ s : ℂ, radialDisp (transmit s) = radialDisp s) ∧
    (∀ s : ℂ, radialDisp (unitFace s) = phi ^ 2 * radialDisp s) ∧
    phi ^ 2 ≠ 1 :=
  ⟨the_level_below_conveys, unitFace_scales_radial, phiSq_ne_one⟩

/-! ## §3 — the fixed locus is the weld, and off it content escapes -/

/-- **F — the unit's self-relation holds exactly on the weld.** -/
theorem unit_fixed_iff_weld (s : ℂ) : s = unitFace s ↔ s.re = 1 / 2 :=
  internalSelfRel_fixed_iff_onLine _ phiSq_ne_one s

/-- **F — and off the weld the content is not cascade-stable at all.** Its radial defect is
multiplied by `φ² > 1` at every closure, so it escapes. The weld is not a label on the level; being
off it is unstable under the level's own action. -/
theorem unit_offweld_escapes (s : ℂ) (hoff : s.re ≠ 1 / 2) :
    ¬ CascadeStable unitFace s :=
  offline_escapes _ phiSq_gt_one s hoff

/-- **F — the defect after `n` closures.** -/
theorem unit_defect_after_n (s : ℂ) (n : ℕ) :
    radialDisp (unitFace^[n] s) = (phi ^ 2) ^ n * radialDisp s :=
  internalSelfRel_iterate_radial _ s n

/-! ## §4 — the lift off a partial weld IS this scaling, read on the magnitude -/

/-- **F — the scale reading of a whole number of closures is `φ²` to that power.** The ruler carries
addition to multiplication and one closure is worth `φ²`, so `n` closures are worth `(φ²)ⁿ`. -/
theorem scaleAddress_natCast (n : ℕ) : scaleAddress (n : ℝ) = (phi ^ 2) ^ n := by
  induction n with
  | zero => simpa using scaleAddress_zero
  | succ k ih =>
      have hc : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hc, group_law, ih, unit_depth_is_closure_quantum]
      ring

/-- **F — THE LIFT, READ ON THE MAGNITUDE.** An element off the weld set gains `+1` of radial
coordinate per cycle; the scale reading turns that into multiplication by `φ²` per cycle. So the
accumulation the partial weld produces is a geometric scaling of the magnitude, at exactly the
internal coupling's factor. -/
theorem lift_reads_as_the_internal_scaling
    {ι : Type*} {m : ℝ} {S : Set ι} [DecidablePred (· ∈ S)]
    (d : ι → ℂ) (i : ι) (h : i ∉ S) (n : ℕ) :
    scaleAddress (((cycle m S)^[n] d i).re)
      = (phi ^ 2) ^ n * scaleAddress ((d i).re) := by
  rw [radial_accumulates_off_S d i h n, group_law, scaleAddress_natCast]
  ring

/-- **F — AND IT IS THE SAME FACTOR THE UNIT'S FACE APPLIES.** The lift off a partial weld and `n`
applications of the unit's own face both multiply by `(φ²)ⁿ` — one in the magnitude reading of an
accumulating coordinate, the other in the radial displacement. Two constructions, one factor: the
partial weld's accumulation and the internal coupling's scaling are one object in the two registers'
vocabularies, not two mechanisms. -/
theorem the_lift_and_the_internal_coupling_share_the_factor
    {ι : Type*} {m : ℝ} {S : Set ι} [DecidablePred (· ∈ S)]
    (d : ι → ℂ) (i : ι) (h : i ∉ S) (s : ℂ) (n : ℕ) :
    scaleAddress (((cycle m S)^[n] d i).re) = (phi ^ 2) ^ n * scaleAddress ((d i).re) ∧
    radialDisp (unitFace^[n] s) = (phi ^ 2) ^ n * radialDisp s :=
  ⟨lift_reads_as_the_internal_scaling d i h n, unit_defect_after_n s n⟩

/-! ## §5 — the cell this instantiates, and the eight it does not -/

/-- **F (re-exported) — the internal coupling has nine cells**: three views times three roles. This
module instantiates the endomorphism of one column — the one carrying the multiplier. -/
theorem the_internal_coupling_has_nine_cells :
    RET.Architecture.Trinaries.Trinary.all.length
      * RET.Architecture.Trinaries.Role.all.length = 9 :=
  RET.Neuro.SharedPositionIsBareAndArticulated.internal_is_views_times_roles

/-! ## §6 — capstone -/

/-- **F (capstone) — the unit's coupling is the internal one, and its face is the radial producer.**

(i) The unit's face acts on the two registers and nothing else: multiplier `φ²` on the radial,
identity on the isometric.
(ii) The level below conveys (multiplier `1`); the unit's multiplier exceeds one, so its face is not
idempotent — the ladder first amplifies here, and only an amplifying face can generate.
(iii) Its fixed locus is the weld, and off the weld content is not cascade-stable: the defect is
multiplied by `φ²` at every closure.
(iv) The lift off a partial weld, read on the magnitude, is multiplication by `(φ²)ⁿ` — the same
factor the face applies in `n` applications. The partial weld and the internal coupling are one
object. -/
theorem the_units_internal_coupling :
    (∀ s : ℂ, radialDisp (unitFace s) = phi ^ 2 * radialDisp s ∧ (unitFace s).im = s.im) ∧
    (∀ s : ℂ, radialDisp (transmit s) = radialDisp s) ∧
    (unitFace ∘ unitFace ≠ unitFace) ∧
    (∀ s : ℂ, s = unitFace s ↔ s.re = 1 / 2) ∧
    (∀ s : ℂ, s.re ≠ 1 / 2 → ¬ CascadeStable unitFace s) ∧
    (∀ (s : ℂ) (n : ℕ), radialDisp (unitFace^[n] s) = (phi ^ 2) ^ n * radialDisp s) ∧
    (∀ n : ℕ, scaleAddress (n : ℝ) = (phi ^ 2) ^ n) :=
  ⟨unitFace_two_register_action, the_level_below_conveys, unitFace_not_idempotent,
   unit_fixed_iff_weld, unit_offweld_escapes, unit_defect_after_n, scaleAddress_natCast⟩

/-! ## Axiom footprint -/

#print axioms unitFace_scales_radial
#print axioms unitFace_fixes_isometric
#print axioms phiSq_gt_one
#print axioms the_level_below_conveys
#print axioms unitFace_not_idempotent
#print axioms the_ladder_first_amplifies_at_the_unit
#print axioms unit_fixed_iff_weld
#print axioms unit_offweld_escapes
#print axioms unit_defect_after_n
#print axioms scaleAddress_natCast
#print axioms lift_reads_as_the_internal_scaling
#print axioms the_lift_and_the_internal_coupling_share_the_factor
#print axioms the_internal_coupling_has_nine_cells
#print axioms the_units_internal_coupling

end RET.Neuro.TheUnitsInternalCoupling
