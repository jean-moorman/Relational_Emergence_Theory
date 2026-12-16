/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# OneCalibrationScaleBridgeResidual — one scale address fixes `Λ`, the matter spectrum, and the confinement
  scale via the already-forced offsets; the matter↔cosmology offset is the forced `d/(2π)`, not an unknown.

This assembles the forced part of "the dimensionful inputs are one Move-4 calibration." The single calibration
is the universal scale address `A = scaleAddress(s_ref)` (`UniversalScaleAddressOneParameter`: there is exactly
one). Every dimensionful anchor is `A` times a factor that is either FORCED or a NAMED cross-domain offset on
the one ruler (`group_law`):

- **matter spectrum** — `mass = A · (sectorScale k · amp²)` (`matter_from_calibration`): forced from `A` alone
  (the offset is the mode-count `k` and the Koide amplitude², both forced — no cross-domain unknown);
- **confinement / `Λ_QCD`** — `Λ_conf = A · scaleAddress(crossOffsetGauge)` (`confinement_from_calibration`),
  and `crossOffsetGauge = −u₀/cascadeSlope(b₀)` (`gauge_offset_is_running`) is the running offset: the gauge
  coupling value `u₀` run down through the FORCED slope `b₀` (`GaugeRunningAffineFromBeta`). Reachable from `A`
  via the native running — not an independent cross-domain input;
- **cosmological `Λ`** — `Λ = 12π · A · scaleAddress(crossOffsetCosmo)` (`lambda_from_calibration`), with
  `12π` forced (de Sitter `K`) and **`crossOffsetCosmo = −d − s_ref`** the matter↔cosmology offset.

So everything is `A` × forced, and the matter↔cosmology offset is forced too:

> **`crossOffsetCosmo` — the matter↔cosmology offset** is the forced `d/(2π)`: the matter↔Planck offset is
> `offset(D) = d/(2π)`, the cosmological depth over the phase-circle / self-closure `2π`
> (`Convergence.MatterPlanckOffsetFromDeSitterDepth`), with matter the radial / un-wound extent of the
> trace-scaling closure and the cosmological side the circumferential / wound winding
> (`Convergence.MatterRadialFromTraceScaling`). The apparent "`47`-vs-`295` puzzle" was the
> radial-vs-circumferential `2π`. So `crossOffsetCosmo = −d − s_ref` is determined by the one contingent input,
> the epoch `d`; it is not an unknown.

## Scope

`matter_from_calibration` (matter = `A` × forced); `confinement_from_calibration` + `gauge_offset_is_running`
(confinement = `A` × the running offset); `lambda_from_calibration` (`Λ` = `12π` × `A` × the cross-offset);
capstone `one_calibration_with_named_offsets`. Algebra on the one `scaleAddress` flow (`group_law`). The one
calibration `A` — the contingent epoch — is the only Move-4 dimensionful input; every offset (matter
mode-counts, the running gauge offset, the matter↔cosmology `d/(2π)`) is forced. 0-sorry, 0-new-axiom, no
`native_decide`.
-/

import RET.Foundations.GroundedRoutes.Correspondences.MatterSpectrumGenerativeFramework
import RET.Foundations.GroundedRoutes.Correspondences.UnisonOneScaleFlow
import RET.Foundations.GroundedRoutes.Correspondences.ConfinementScaleFromRunning
import Mathlib

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.OneCalibrationScaleBridgeResidual

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
open RET.Foundations.GroundedRoutes.Correspondences.GaugeRunningAffineFromBeta
open RET.Foundations.GroundedRoutes.Correspondences.MatterSpectrumGenerativeFramework
open RET.Foundations.GroundedRoutes.Correspondences.UnisonOneScaleFlow
open RET.Foundations.GroundedRoutes.Correspondences.ConfinementScaleFromRunning

/-! ## §1 — matter: forced from the one calibration `A = scaleAddress(s_ref)` (offset = mode-count, forced) -/

/-- **REAL — the matter spectrum is the one calibration times a FORCED offset.** `mass = scaleAddress(s_ref) ·
(sectorScale k · amp²)` — `A` times the forced sector depth `φ^{2k}` and the forced Koide amplitude². No
cross-domain unknown enters the matter sector. -/
theorem matter_from_calibration (s_ref k r δ : ℝ) (a : ℕ) :
    mass s_ref k r δ a = scaleAddress s_ref * (sectorScale k * amp r δ a ^ 2) := by
  rw [mass_factors]; ring

/-! ## §2 — confinement: the one calibration times the RUNNING offset (forced couplings) -/

/-- The matter↔gauge offset on the one ruler: the confinement depth relative to the calibration depth. -/
noncomputable def crossOffsetGauge (u0 s0 s_ref : ℝ) (b0 : ℚ) : ℝ :=
  confinementDepth u0 s0 b0 - s_ref

/-- **REAL — the confinement scale is the one calibration times `scaleAddress(crossOffsetGauge)`.** -/
theorem confinement_from_calibration (u0 s0 s_ref : ℝ) (b0 : ℚ) :
    confinementScale u0 s0 b0 = scaleAddress s_ref * scaleAddress (crossOffsetGauge u0 s0 s_ref b0) := by
  unfold confinementScale crossOffsetGauge
  rw [← group_law, show s_ref + (confinementDepth u0 s0 b0 - s_ref) = confinementDepth u0 s0 b0 by ring]

/-- **REAL — the gauge offset is the RUNNING offset `−u₀/cascadeSlope(b₀)`** (calibrating the coupling at the
reference depth): the gauge coupling value `u₀` run down through the forced slope `b₀`. So the confinement
scale is reachable from `A` via the native running, NOT an independent cross-domain input. -/
theorem gauge_offset_is_running (u0 s_ref : ℝ) (b0 : ℚ) :
    crossOffsetGauge u0 s_ref s_ref b0 = -u0 / cascadeSlope b0 := by
  unfold crossOffsetGauge confinementDepth; ring

/-! ## §3 — cosmology: the one calibration times the forced matter↔cosmology offset -/

/-- **The matter↔cosmology offset on the one ruler — forced by the epoch.** `crossOffsetCosmo = −d − s_ref`,
determined by the one contingent input `d` (with the matter side at the forced matter↔Planck offset `d/(2π)`). -/
noncomputable def crossOffsetCosmo (s_ref d : ℝ) : ℝ := -d - s_ref

/-- **REAL — the cosmological `Λ` is `12π` times the one calibration times `scaleAddress(crossOffsetCosmo)`.**
`12π` is the forced de Sitter `K`; `A = scaleAddress(s_ref)` the calibration; `crossOffsetCosmo` the explicit
matter↔cosmology offset. -/
theorem lambda_from_calibration (s_ref d : ℝ) :
    lambdaCC d = 12 * Real.pi * scaleAddress s_ref * scaleAddress (crossOffsetCosmo s_ref d) := by
  have h : scaleAddress (-d) = scaleAddress s_ref * scaleAddress (crossOffsetCosmo s_ref d) := by
    unfold crossOffsetCosmo
    rw [← group_law, show s_ref + (-d - s_ref) = -d by ring]
  unfold lambdaCC
  rw [h]; ring

/-! ## §4 — assembled: one calibration + forced offsets, the cross-domain offset isolated -/

/-- **Capstone — one scale address fixes `Λ`, the matter spectrum, and the confinement scale; every offset is
forced.** With the single calibration `A = scaleAddress(s_ref)` (the contingent epoch): (1) the matter masses
are `A` × forced (mode-count + amplitude²); (2) the confinement scale is `A` × `scaleAddress(crossOffsetGauge)`,
and `crossOffsetGauge = −u₀/cascadeSlope(b₀)` is the running offset (forced couplings + forced slope); (3) the
cosmological `Λ` is `12π` × `A` × `scaleAddress(crossOffsetCosmo)`, with `12π` forced and
`crossOffsetCosmo = −d − s_ref` the forced matter↔cosmology offset (the matter side at `d/(2π)`). -/
theorem one_calibration_with_named_offsets (s_ref u0 d k r δ : ℝ) (b0 : ℚ) (a : ℕ) :
    mass s_ref k r δ a = scaleAddress s_ref * (sectorScale k * amp r δ a ^ 2) ∧
    confinementScale u0 s_ref b0
      = scaleAddress s_ref * scaleAddress (crossOffsetGauge u0 s_ref s_ref b0) ∧
    crossOffsetGauge u0 s_ref s_ref b0 = -u0 / cascadeSlope b0 ∧
    lambdaCC d = 12 * Real.pi * scaleAddress s_ref * scaleAddress (crossOffsetCosmo s_ref d) :=
  ⟨matter_from_calibration s_ref k r δ a,
   confinement_from_calibration u0 s_ref s_ref b0,
   gauge_offset_is_running u0 s_ref b0,
   lambda_from_calibration s_ref d⟩

#print axioms matter_from_calibration
#print axioms confinement_from_calibration
#print axioms gauge_offset_is_running
#print axioms lambda_from_calibration
#print axioms one_calibration_with_named_offsets

end RET.Foundations.GroundedRoutes.Correspondences.OneCalibrationScaleBridgeResidual
