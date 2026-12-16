/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RETProjectionArchitecture — the scale flow and its reciprocity, at one depth

`the_scale_flow_and_its_reciprocity` assembles shipped facts about the one scale flow:

1. `scaleAddress` is a one-parameter group (`group_law`) and `systole = 2 log φ`
   (`UniversalScaleAddressOneParameter`);
2. `projectionDual s = −s` is an involution, `scaleAddress s · scaleAddress (projectionDual s) = 1`, and its
   one fixed depth is `0` (`MacroMicroProjectionOffset`);
3. `mass` unfolds as the scale reading times `sectorScale k · amp²` (`matter_from_calibration`);
4. at one depth `lambdaCC s = 12π / scaleAddress s`
   (`CosmologicalMagnitudeFromMatter.lambdaCC_eq_div_scaleAddress`, reciprocity, no hypothesis);
5. the running flow fixes its fixed point (`RunningFlowFromCascade.fixedpoint_invariant`).

The depth link `scaleAddress (−d) = scaleAddress (projectionDual s)` holds exactly when `d = s`
(`CosmologicalMagnitudeFromMatter.depth_link_iff`); clause 4 is stated at one depth.
-/

import RET.Foundations.GroundedRoutes.Correspondences.CosmologicalMagnitudeFromMatter
import Mathlib

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.RETProjectionArchitecture

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
open RET.Foundations.GroundedRoutes.Correspondences.MatterSpectrumGenerativeFramework
open RET.Foundations.GroundedRoutes.Correspondences.UnisonOneScaleFlow
open RET.Foundations.GroundedRoutes.Correspondences.OneCalibrationScaleBridgeResidual
open RET.Foundations.GroundedRoutes.Correspondences.MacroMicroProjectionOffset
open RET.Foundations.GroundedRoutes.Correspondences.CosmologicalMagnitudeFromMatter

/-- **F — the scale flow and its reciprocity.** (1) `scaleAddress` is a one-parameter group with
`systole = 2 log φ`; (2) `projectionDual` is an involution, `scaleAddress x · scaleAddress (projectionDual x) = 1`,
and its one fixed depth is `0`; (3) `mass` unfolds as the scale reading times `sectorScale k · amp²`;
(4) at one depth `lambdaCC s = 12π / scaleAddress s`; (5) the running flow fixes its fixed point. -/
theorem the_scale_flow_and_its_reciprocity (s c t k r δ mNative : ℝ) (a : ℕ) :
    (∀ x y : ℝ, scaleAddress (x + y) = scaleAddress x * scaleAddress y) ∧
    systole = 2 * Real.log phi ∧
    (∀ x : ℝ, projectionDual (projectionDual x) = x) ∧
    (∀ x : ℝ, scaleAddress x * scaleAddress (projectionDual x) = 1) ∧
    (∀ x : ℝ, projectionDual x = x ↔ x = 0) ∧
    mass s k r δ a = scaleAddress s * (sectorScale k * amp r δ a ^ 2) ∧
    lambdaCC s = 12 * Real.pi / scaleAddress s ∧
    RunningFlowFromCascade.runFlow mNative mNative c t = mNative :=
  ⟨group_law, rfl, projectionDual_involutive, dual_is_reciprocal, self_dual_iff_unit,
   matter_from_calibration s k r δ a, lambdaCC_eq_div_scaleAddress s,
   RunningFlowFromCascade.fixedpoint_invariant mNative c t⟩

#print axioms the_scale_flow_and_its_reciprocity

end RET.Foundations.GroundedRoutes.Correspondences.RETProjectionArchitecture
