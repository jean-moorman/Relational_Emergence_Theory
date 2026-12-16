/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheNormalizationIsTheCrossingsFixedPoint — the magnitude map `A · e^{−c}` is the ruler pegged at depth
  zero with value `A`; it is the ruler read through itself exactly when `A = 1`, the ruler's value at its
  source end and the bare ambient's one cell; on depths the presentation change `F` contracts with
  constant `rungDepth < 1`, an instance of the contraction-uniqueness theorem whose fixed depth is `0`;
  its one positive fixed scale is that unit, and it carries every magnitude to the magnitude of the
  crossed systole exactly when `A = 1`, where the magnitude map coincides with the channel weight at
  scale one

**The rule these theorems characterize.** `A = 1` follows under the rule that the magnitude map reads the
ruler through itself — no peg value from outside the ruler — equivalently that it is equivariant under
the crossing (`the_ruler_read_through_itself_iff`, `the_crossing_rescales_a_magnitude_iff`, both
biconditionals). The rule itself is not derived here; it is the no-external-referent condition applied to
the magnitude map.

## §1 — the magnitude map is a pegged ruler

`physMagnitude A c = realize 0 A (−c / systole)` (`the_magnitude_map_is_a_pegged_ruler`,
`CalibrationPegInvariance.realize`): the peg sits at depth zero with value `A`, every other value the forced
offset. The ruler pegged at depth zero is the ruler itself exactly when the peg's value is the ruler's own
value there, `scaleAddress 0 = 1` (`the_ruler_read_through_itself_iff`); re-pegging the ruler at any depth
to its own value reproduces it (`CalibrationPegInvariance.reanchor_invariant`). That value is the bare
ambient's one cell, `card (Source → Sink) = 1` (`TheBareAmbientIsOneCell.nothing_is_one_cell`).

## §2 — the crossing fixes only the unit

On depths `F` multiplies by `rungDepth` (`depth_F`), so it contracts with constant `rungDepth < 1`
(`the_crossing_contracts_depth`). The map `d ↦ rungDepth · d` on depths meets the hypothesis of
`ScaleBridgeNormalizationForced.normalization_unique_of_selfconsistent`, and its fixed depth is `0`
(`the_depth_contraction_is_an_instance`). A positive scale is fixed by `F` exactly when it is `1`
(`the_crossing_fixes_only_the_unit`).

## §3 — the crossing on magnitudes

`F (A · e^{−c}) = A · e^{−rungDepth · c}` for every `c` exactly when `A = 1`
(`the_crossing_rescales_a_magnitude_iff`); then the function `c ↦ A · e^{−c}` equals `c ↦ eulerFactor c 1`
(`the_unit_magnitude_is_the_channel_weight`, an equality of two functions), the weight the crossing rescales
(`TheCrossingRescalesTheFlowAndFixesOnlyItsEnd.the_crossing_rescales_a_channel`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheCrossingRescalesTheFlowAndFixesOnlyItsEnd
import RET.Convergence.TheBareAmbientIsOneCell
import RET.Foundations.GroundedRoutes.Correspondences.ScaleBridgeMagnitudeMap
import RET.Foundations.GroundedRoutes.Correspondences.CalibrationPegInvariance
import RET.Foundations.GroundedRoutes.Correspondences.ScaleBridgeNormalizationForced

namespace RET.Convergence.TheNormalizationIsTheCrossingsFixedPoint

open RET.Convergence.TheClosuresRadialExtentCrossesThroughTheMediator (F F_eq_rpow depth_F)
open RET.Convergence.TheHalvingTowersReadTheHalfTurnAndTheRung (rungDepth rungDepth_pos)
open RET.Convergence.TheCrossingRescalesTheFlowAndFixesOnlyItsEnd (rungDepth_lt_one)
open RET.Convergence.EIsTheScaleOfUnitDepth (depth depth_one depth_injective)
open RET.Convergence.ScalingCascadePrimeConvergence (eulerFactor eulerFactor_eq_transfer)
open RET.Foundations.GroundedRoutes.Correspondences.ScaleBridgeMagnitudeMap
  (physMagnitude magnitude_ratio_eq_exp_diff)
open RET.Foundations.GroundedRoutes.Correspondences.CalibrationPegInvariance (realize addr_zero)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (scaleAddress systole systole_pos)
open RET.Philosophy.PriorityFromInitiality (Source Sink)

/-! ## §1 — the magnitude map is a pegged ruler -/

/-- **F — THE MAGNITUDE MAP IS A PEGGED RULER**: the ruler pegged at depth zero with value `A`, read at
`−c / systole`. -/
theorem the_magnitude_map_is_a_pegged_ruler (A c : ℝ) :
    physMagnitude A c = realize 0 A (-c / systole) := by
  unfold physMagnitude realize scaleAddress
  congr 1
  rw [sub_zero]
  congr 1
  field_simp [systole_pos.ne']

/-- **F — THE RULER PEGGED AT DEPTH ZERO IS THE RULER READ THROUGH ITSELF EXACTLY WHEN THE PEG'S VALUE IS
`1`**, the ruler's own value at depth zero and the bare ambient's one cell. -/
theorem the_ruler_read_through_itself_iff (A : ℝ) :
    ((∀ s, realize 0 A s = scaleAddress s) ↔ A = 1) ∧ scaleAddress 0 = 1 ∧
    (Fintype.card (Source.{0} → Sink.{0}) : ℝ) = scaleAddress 0 := by
  refine ⟨⟨fun h => ?_, fun h s => ?_⟩, addr_zero, ?_⟩
  · have h0 := h 0
    unfold realize at h0
    rw [sub_zero, addr_zero, mul_one] at h0
    exact h0
  · unfold realize; rw [h, one_mul, sub_zero]
  · rw [RET.Convergence.TheBareAmbientIsOneCell.nothing_is_one_cell, addr_zero, Nat.cast_one]

/-! ## §2 — the crossing fixes only the unit -/

/-- **F — on depths the crossing contracts with constant `rungDepth`.** -/
theorem the_crossing_contracts_depth {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |depth (F x) - depth (F y)| ≤ rungDepth * |depth x - depth y| := by
  rw [depth_F hx, depth_F hy, ← mul_sub, abs_mul, abs_of_pos rungDepth_pos]

/-- **F — THE DEPTH CONTRACTION IS AN INSTANCE.** `d ↦ rungDepth · d` meets the Lipschitz hypothesis with
`k = rungDepth < 1`, so its fixed depths coincide, and its fixed depth is `0`. -/
theorem the_depth_contraction_is_an_instance :
    (∀ d₁ d₂ : ℝ, d₁ = rungDepth * d₁ → d₂ = rungDepth * d₂ → d₁ = d₂) ∧
    (0 : ℝ) = rungDepth * 0 ∧ (∀ x : ℝ, 0 < x → depth (F x) = rungDepth * depth x) := by
  refine ⟨fun d₁ d₂ h1 h2 =>
    RET.Foundations.GroundedRoutes.Correspondences.ScaleBridgeNormalizationForced.normalization_unique_of_selfconsistent
      rungDepth_lt_one (fun x y => ?_) h1 h2, by ring, fun _ hx => depth_F hx⟩
  rw [← mul_sub, abs_mul, abs_of_pos rungDepth_pos]

/-- **F — THE CROSSING FIXES ONLY THE UNIT.** A positive scale is fixed by the presentation change `F`
exactly when it is `1`. -/
theorem the_crossing_fixes_only_the_unit {A : ℝ} (hA : 0 < A) : F A = A ↔ A = 1 := by
  constructor
  · intro h
    have hd := congrArg depth h
    rw [depth_F hA] at hd
    have h0 : depth A = 0 := by
      have : (rungDepth - 1) * depth A = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h1
      · exact absurd h1 (by linarith [rungDepth_lt_one])
      · exact h1
    exact depth_injective hA one_pos (h0.trans depth_one.symm)
  · rintro rfl
    rw [F_eq_rpow one_pos, Real.one_rpow]

/-! ## §3 — the crossing on magnitudes -/

/-- **F — THE CROSSING CARRIES A MAGNITUDE TO THE MAGNITUDE OF THE CROSSED SYSTOLE EXACTLY AT THE UNIT
NORMALIZATION.** For `A > 0`: `F (A · e^{−c}) = A · e^{−rungDepth · c}` for every `c` exactly when
`A = 1`. -/
theorem the_crossing_rescales_a_magnitude_iff {A : ℝ} (hA : 0 < A) :
    (∀ c : ℝ, F (physMagnitude A c) = physMagnitude A (rungDepth * c)) ↔ A = 1 := by
  constructor
  · intro h
    have h0 := h 0
    simp only [physMagnitude, neg_zero, mul_zero, Real.exp_zero, mul_one] at h0
    exact (the_crossing_fixes_only_the_unit hA).mp h0
  · rintro rfl c
    have hp : 0 < physMagnitude 1 c := by unfold physMagnitude; positivity
    rw [F_eq_rpow hp]
    simp only [physMagnitude, one_mul]
    rw [← Real.exp_mul]
    congr 1
    ring

/-- **F — at the unit normalization a magnitude is the channel weight at scale one.** -/
theorem the_unit_magnitude_is_the_channel_weight (c : ℝ) : physMagnitude 1 c = eulerFactor c 1 := by
  rw [eulerFactor_eq_transfer]
  simp [physMagnitude]

/-! ## §4 — capstone -/

/-- **F (capstone) — the normalization is the crossing's fixed point.**
(i) The magnitude map is the ruler pegged at depth zero with value `A`; it is the ruler read through
itself exactly when `A = 1 = scaleAddress 0`, the bare ambient's one cell.
(ii) On depths the crossing contracts with constant `rungDepth < 1`, and exactly one positive scale is
fixed by it, the unit.
(iii) The crossing carries every magnitude `A · e^{−c}` to the magnitude at `rungDepth · c` exactly when
`A = 1`; then each magnitude is the channel weight at scale one, and ratios are `e^{c₂ − c₁}`. -/
theorem the_normalization_is_the_crossings_fixed_point :
    (∀ A c : ℝ, physMagnitude A c = realize 0 A (-c / systole)) ∧
    (∀ A : ℝ, (∀ s, realize 0 A s = scaleAddress s) ↔ A = 1) ∧
    scaleAddress 0 = 1 ∧ (Fintype.card (Source.{0} → Sink.{0}) : ℝ) = scaleAddress 0 ∧
    (∀ x y : ℝ, 0 < x → 0 < y → |depth (F x) - depth (F y)| ≤ rungDepth * |depth x - depth y|) ∧
    rungDepth < 1 ∧
    (∃! A : ℝ, 0 < A ∧ F A = A) ∧
    (∀ A : ℝ, 0 < A → ((∀ c : ℝ, F (physMagnitude A c) = physMagnitude A (rungDepth * c)) ↔ A = 1)) ∧
    (∀ c : ℝ, physMagnitude 1 c = eulerFactor c 1) ∧
    (∀ c₁ c₂ : ℝ, physMagnitude 1 c₁ / physMagnitude 1 c₂ = Real.exp (c₂ - c₁)) :=
  ⟨the_magnitude_map_is_a_pegged_ruler, fun A => (the_ruler_read_through_itself_iff A).1,
   addr_zero, (the_ruler_read_through_itself_iff 1).2.2,
   fun _ _ hx hy => the_crossing_contracts_depth hx hy, rungDepth_lt_one,
   ⟨1, ⟨one_pos, (the_crossing_fixes_only_the_unit one_pos).mpr rfl⟩,
     fun A ⟨hA, h⟩ => (the_crossing_fixes_only_the_unit hA).mp h⟩,
   fun A hA => the_crossing_rescales_a_magnitude_iff hA, the_unit_magnitude_is_the_channel_weight,
   fun c₁ c₂ => magnitude_ratio_eq_exp_diff 1 c₁ c₂ one_ne_zero⟩

/-! ## Axiom footprint -/

#print axioms the_magnitude_map_is_a_pegged_ruler
#print axioms the_ruler_read_through_itself_iff
#print axioms the_crossing_contracts_depth
#print axioms the_depth_contraction_is_an_instance
#print axioms the_crossing_fixes_only_the_unit
#print axioms the_crossing_rescales_a_magnitude_iff
#print axioms the_unit_magnitude_is_the_channel_weight
#print axioms the_normalization_is_the_crossings_fixed_point

end RET.Convergence.TheNormalizationIsTheCrossingsFixedPoint
