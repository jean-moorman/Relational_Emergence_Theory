/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheBaseChannelReadsTheRadialRuler — the base factor of the coupling flow at `s` is one minus the
  inverse of the radial ruler's scale at `s`; the ruler reaches the mediator of the two presentations
  exactly at `s = (1 + rungDepth) / (2 · rungDepth)`, where the base weight is the mediator's inverse; at
  the weld coordinate `s = (1 + rungDepth) / 2` the base weight is instead the inverse of the crossed
  mediator `F mediator`; and these two coordinates differ

## §1 — the base factor

`flowFactor φ s = 1 − (scaleAddress s)⁻¹` (`base_factor_reads_the_ruler`).

## §2 — where the ruler meets the mediator

`scaleAddress s = mediator ↔ s = (1 + rungDepth) / (2 · rungDepth)` (`the_ruler_meets_the_mediator`,
from `TheDepthReadsAReadingAsCoordinateTimesRate.the_depth_of_the_radial_ruler` and
`TheTwoPresentationsExchangeAtTheirMediator.the_mediators_depth`), so the base weight there is
`mediator⁻¹` (`base_weight_at_the_mediator`).

## §3 — the weld coordinate

`scaleAddress ((1 + rungDepth) / 2) = F mediator` (`the_weld_coordinate_reads_the_crossed_mediator`), so
the base factor at the weld coordinate is `1 − (F mediator)⁻¹`; and
`(1 + rungDepth) / 2 ≠ (1 + rungDepth) / (2 · rungDepth)` (`the_two_coordinates_differ`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheTwoPresentationsExchangeAtTheirMediator

namespace RET.Convergence.TheBaseChannelReadsTheRadialRuler

open RET.Convergence.EIsTheScaleOfUnitDepth (depth depth_injective)
open RET.Convergence.TheDepthReadsAReadingAsCoordinateTimesRate (the_depth_of_the_radial_ruler)
open RET.Convergence.TheHalvingTowersReadTheHalfTurnAndTheRung (rungDepth rungDepth_pos rungDepth_eq_systole)
open RET.Convergence.TheTwoPresentationsExchangeAtTheirMediator (mediator mediator_pos the_mediators_depth)
open RET.Convergence.TheClosuresRadialExtentCrossesThroughTheMediator (F)
open RET.Convergence.TheCrossingRescalesTheFlowAndFixesOnlyItsEnd (rungDepth_lt_one)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (systole scaleAddress scaleAddress_pos)
open RET.Foundations.GroundedRoutes.Correspondences.UnisonScaleFlow (flowFactor)

/-! ## §1 — the base factor -/

/-- **F — the base factor reads the radial ruler.** -/
theorem base_factor_reads_the_ruler (s : ℝ) :
    flowFactor RET.Convergence.GL2ZMobiusOrbits.phi s = 1 - (scaleAddress s)⁻¹ := by
  have hφ : 0 < RET.Convergence.GL2ZMobiusOrbits.phi :=
    lt_trans one_pos RET.Foundations.GroundedRoutes.Correspondences.ScaleBridgeMultiViewZeta.phi_gt_one
  unfold flowFactor scaleAddress systole
  rw [Real.rpow_def_of_pos hφ, ← Real.exp_neg]
  congr 2
  show Real.log RET.Convergence.GL2ZMobiusOrbits.phi * -(2 * s) =
    -(2 * Real.log RET.Convergence.GL2ZMobiusOrbits.phi * s)
  ring

/-! ## §2 — where the ruler meets the mediator -/

/-- **F — the ruler reaches the mediator exactly at `(1 + rungDepth) / (2 · rungDepth)`.** -/
theorem the_ruler_meets_the_mediator (s : ℝ) :
    scaleAddress s = mediator ↔ s = (1 + rungDepth) / (2 * rungDepth) := by
  have hr := rungDepth_pos
  constructor
  · intro h
    have hd := congrArg depth h
    rw [the_depth_of_the_radial_ruler, the_mediators_depth] at hd
    field_simp
    linarith
  · intro h
    apply depth_injective (scaleAddress_pos _) mediator_pos
    rw [the_depth_of_the_radial_ruler, the_mediators_depth, h]
    field_simp

/-- **F — the base weight there is the mediator's inverse.** -/
theorem base_weight_at_the_mediator :
    flowFactor RET.Convergence.GL2ZMobiusOrbits.phi ((1 + rungDepth) / (2 * rungDepth)) =
      1 - mediator⁻¹ := by
  rw [base_factor_reads_the_ruler, (the_ruler_meets_the_mediator _).mpr rfl]

/-! ## §3 — the weld coordinate -/

/-- **F — the weld coordinate reads the crossed mediator.** -/
theorem the_weld_coordinate_reads_the_crossed_mediator :
    scaleAddress ((1 + rungDepth) / 2) = F mediator ∧
    flowFactor RET.Convergence.GL2ZMobiusOrbits.phi ((1 + rungDepth) / 2) = 1 - (F mediator)⁻¹ := by
  have h : scaleAddress ((1 + rungDepth) / 2) = F mediator := by
    unfold F; rw [the_mediators_depth]
  exact ⟨h, by rw [base_factor_reads_the_ruler, h]⟩

/-- **F — the two coordinates differ.** -/
theorem the_two_coordinates_differ : (1 + rungDepth) / 2 ≠ (1 + rungDepth) / (2 * rungDepth) := by
  have hr := rungDepth_pos
  have hr1 := rungDepth_lt_one
  intro h
  field_simp at h
  nlinarith

/-! ## §4 — capstone -/

/-- **F (capstone) — the base channel reads the radial ruler.**
(i) The base factor at `s` is `1 − (scaleAddress s)⁻¹`.
(ii) The ruler reaches the mediator exactly at `(1 + rungDepth) / (2 · rungDepth)`, where the base weight
is `mediator⁻¹`.
(iii) At `(1 + rungDepth) / 2` the ruler reads `F mediator` and the base factor is `1 − (F mediator)⁻¹`;
the two coordinates differ. -/
theorem the_base_channel_reads_the_radial_ruler :
    (∀ s : ℝ, flowFactor RET.Convergence.GL2ZMobiusOrbits.phi s = 1 - (scaleAddress s)⁻¹) ∧
    (∀ s : ℝ, scaleAddress s = mediator ↔ s = (1 + rungDepth) / (2 * rungDepth)) ∧
    flowFactor RET.Convergence.GL2ZMobiusOrbits.phi ((1 + rungDepth) / (2 * rungDepth)) =
      1 - mediator⁻¹ ∧
    (scaleAddress ((1 + rungDepth) / 2) = F mediator ∧
      flowFactor RET.Convergence.GL2ZMobiusOrbits.phi ((1 + rungDepth) / 2) = 1 - (F mediator)⁻¹) ∧
    (1 + rungDepth) / 2 ≠ (1 + rungDepth) / (2 * rungDepth) :=
  ⟨base_factor_reads_the_ruler, the_ruler_meets_the_mediator, base_weight_at_the_mediator,
   the_weld_coordinate_reads_the_crossed_mediator, the_two_coordinates_differ⟩

#print axioms base_factor_reads_the_ruler
#print axioms the_ruler_meets_the_mediator
#print axioms base_weight_at_the_mediator
#print axioms the_weld_coordinate_reads_the_crossed_mediator
#print axioms the_two_coordinates_differ
#print axioms the_base_channel_reads_the_radial_ruler

end RET.Convergence.TheBaseChannelReadsTheRadialRuler
