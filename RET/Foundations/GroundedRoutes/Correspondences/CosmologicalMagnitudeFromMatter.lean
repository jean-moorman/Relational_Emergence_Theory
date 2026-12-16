/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# CosmologicalMagnitudeFromMatter — at one depth `s`, `lambdaCC s` is `12π` over the scale reading at
  `s`; the depth link `scaleAddress (−d) = scaleAddress (projectionDual s)` holds exactly when `d = s`

`lambdaCC d := 12π · scaleAddress (−d)` (`UnisonOneScaleFlow`). By the reciprocity of the projection dual
(`MacroMicroProjectionOffset.dual_is_reciprocal`, `scaleAddress s · scaleAddress (−s) = 1`), at every
depth `lambdaCC s = 12π / scaleAddress s` (`lambdaCC_eq_div_scaleAddress`), with no hypothesis. The
one-calibration assembly (`OneCalibrationScaleBridgeResidual.lambda_from_calibration`) read at `d = s`
gives the same value (`lambda_from_calibration_at_one_depth`). The depth link
`scaleAddress (−d) = scaleAddress (projectionDual s)` is equivalent to `d = s` (`depth_link_iff`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Foundations.GroundedRoutes.Correspondences.MacroMicroProjectionOffset
import Mathlib

namespace RET.Foundations.GroundedRoutes.Correspondences.CosmologicalMagnitudeFromMatter

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
open RET.Foundations.GroundedRoutes.Correspondences.UnisonOneScaleFlow
open RET.Foundations.GroundedRoutes.Correspondences.OneCalibrationScaleBridgeResidual
open RET.Foundations.GroundedRoutes.Correspondences.MacroMicroProjectionOffset

/-- **F — the depth link holds exactly when the two depths are equal.** -/
theorem depth_link_iff (s d : ℝ) :
    scaleAddress (-d) = scaleAddress (projectionDual s) ↔ d = s := by
  constructor
  · exact duality_forces_cosmo_depth s d
  · intro h; rw [h]; rfl

/-- **F — at one depth, `lambdaCC s` is `12π` over the scale reading** (reciprocity). -/
theorem lambdaCC_eq_div_scaleAddress (s : ℝ) :
    lambdaCC s = 12 * Real.pi / scaleAddress s := by
  have h := dual_is_reciprocal s
  unfold projectionDual at h
  have hpos : scaleAddress s ≠ 0 := (scaleAddress_pos s).ne'
  unfold lambdaCC
  rw [eq_div_iff hpos]
  calc 12 * Real.pi * scaleAddress (-s) * scaleAddress s
      = 12 * Real.pi * (scaleAddress s * scaleAddress (-s)) := by ring
    _ = 12 * Real.pi := by rw [h, mul_one]

/-- **F — the one-calibration assembly at `d = s` reads `12π · scaleAddress (−s)`.** -/
theorem lambda_from_calibration_at_one_depth (s : ℝ) :
    lambdaCC s = 12 * Real.pi * scaleAddress s * scaleAddress (crossOffsetCosmo s s) ∧
    12 * Real.pi * scaleAddress s * scaleAddress (crossOffsetCosmo s s) =
      12 * Real.pi * scaleAddress (-s) := by
  refine ⟨lambda_from_calibration s s, ?_⟩
  rw [crossOffsetCosmo_forced_by_duality s s ((depth_link_iff s s).mpr rfl), mul_assoc, ← group_law]
  congr 2; ring

/-- **F (capstone) — at one depth.** `lambdaCC s = 12π / scaleAddress s = 12π · scaleAddress (−s)`, and the
depth link is `d = s`. -/
theorem lambdaCC_at_one_depth (s : ℝ) :
    lambdaCC s = 12 * Real.pi / scaleAddress s ∧
    lambdaCC s = 12 * Real.pi * scaleAddress (-s) ∧
    (∀ d : ℝ, scaleAddress (-d) = scaleAddress (projectionDual s) ↔ d = s) :=
  ⟨lambdaCC_eq_div_scaleAddress s, rfl, fun d => depth_link_iff s d⟩

#print axioms depth_link_iff
#print axioms lambdaCC_eq_div_scaleAddress
#print axioms lambda_from_calibration_at_one_depth
#print axioms lambdaCC_at_one_depth

end RET.Foundations.GroundedRoutes.Correspondences.CosmologicalMagnitudeFromMatter
