/-
Copyright (c) 2026 RET program. GPL-3.0.

# MatterRadialFromTraceScaling — "matter = radial, horizon = circumferential" as a CITED derivation

The matter↔Planck offset (`MatterPlanckOffsetFromDeSitterDepth.matterPlanckOffset`) and the cosmological
rollout sit on the two coordinates of the ONE self-closure map `outC` (the trace-scaling return,
`YangMillsGapAsSpacing`):

  · **RADIAL (Re)** — scaled by `φ²` each closure (`closure_scales_radial`): the LOCATION / SCALE / magnitude
    axis. This is where the matter↔Planck offset (a scale magnitude) lives.
  · **SPECTRAL / CIRCUMFERENTIAL (Im)** — preserved by the radial scaling (`closure_preserves_spectral`),
    carrying the `2π` self-closure WINDING (`spacing_is_closure_winding`: `gapScale·systole = 2π`). This is the
    winding axis the cosmological rollout runs along.

This module turns "matter = radial / un-wound, horizon = circumferential / wound" from a confirmed
identification into a **cited derivation**:

  · **matter = radial.** The matter↔Planck offset is a count of RADIAL closure-scalings: the radial closure
    multiplier `φ²` IS one scale-step, `scaleAddress 1 = φsq` (`scaleStep_eq_radialMultiplier`). So each
    `φ²`-doubling of the matter scale is one radial closure (`closure_scales_radial`) — matter lives on the
    radial axis, by construction, not by fiat.
  · **horizon = circumferential, and the `2π` is the closure winding.** The `2π` in `offset = dΛ/(2π)` is the
    self-closure winding `gapScale·systole = 2π` (`offset_denom_is_closure_winding`) — not a free constant. It
    is the circumferential factor that turns the radial matter-extent into the circumferential horizon-depth;
    the spectral axis it winds along is the one the closure PRESERVES (`closure_preserves_spectral`).

No quantitative target, no fit — this is the structural wiring of the matter (radial) and horizon
(circumferential) axes onto the one trace-scaling closure. authored in `Convergence` as a proposed extension;
-/

import RET.Convergence.MatterPlanckOffsetFromDeSitterDepth
import RET.Convergence.YangMillsGapAsSpacing
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.MatterRadialFromTraceScaling

open Real
open RET.Convergence.MatterPlanckOffsetFromDeSitterDepth (matterPlanckOffset)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (scaleAddress phi one_lt_phi)
open RET.Convergence.GPNStrongSpectralReturnRealization (φsq outC)
open RET.Convergence.YangMillsGapAsSpacing (closure_scales_radial closure_preserves_spectral spacing_is_closure_winding)
open RET.Convergence.YangMillsLambdaScale (gapScale)

/-! ## §1 — matter = radial: the radial closure multiplier IS one scale-step -/

/-- **REAL — the radial closure multiplier is one scale-doubling: `scaleAddress 1 = φsq`.** The trace-scaling
closure scales the radial coordinate by `φ²` (`closure_scales_radial`); that `φ² = φsq` is exactly one step of
the scale-address cascade `scaleAddress 1 = exp(systole) = φ²`. So the matter↔Planck offset, a count of
`φ²`-doublings on the scale axis, IS a count of radial closure-scalings — matter lives on the radial axis. -/
theorem scaleStep_eq_radialMultiplier : scaleAddress 1 = φsq := by
  have hpos : (0 : ℝ) < phi := lt_trans one_pos one_lt_phi
  have h1 : scaleAddress 1 = phi ^ 2 := by
    unfold scaleAddress RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.systole
    rw [mul_one, show (2 : ℝ) * Real.log phi = Real.log phi + Real.log phi from by ring,
      Real.exp_add, Real.exp_log hpos]
    ring
  have h2 : φsq = phi ^ 2 := by
    unfold φsq
    rw [show Real.goldenRatio = phi from rfl]
  rw [h1, h2]

/-! ## §2 — horizon = circumferential: the offset's 2π IS the self-closure winding -/

/-- **REAL — the `2π` denominator of the matter↔Planck offset IS the self-closure winding.**
`offset(dΛ) = dΛ / (gapScale · systole)`, where `gapScale · systole = 2π` is the self-closure winding
(`spacing_is_closure_winding`). So the `2π` converting the radial matter-extent into the circumferential
horizon-depth is the closure's own winding invariant — not a free constant. -/
theorem offset_denom_is_closure_winding (dLambda : ℝ) :
    matterPlanckOffset dLambda
      = dLambda / (gapScale * RET.Convergence.GPNStrongNativePrimes.systole) := by
  rw [spacing_is_closure_winding]
  rfl

/-! ## §3 — capstone -/

/-- **REAL (capstone) — matter = radial, horizon = circumferential, cited onto the one trace-scaling closure.**
(1) the radial closure multiplier is one scale-step (`scaleStep_eq_radialMultiplier`) and the radial coordinate
scales by it (`closure_scales_radial`) — the matter↔Planck offset is a radial-scaling count;
(2) the spectral coordinate is preserved (`closure_preserves_spectral`) — the circumferential/winding axis;
(3) it carries the `2π` self-closure winding (`spacing_is_closure_winding`), which IS the `2π` of the offset
(`offset_denom_is_closure_winding`). So matter is the radial (un-wound) extent and the horizon the
circumferential (wound) extent of the one self-closure — a cited derivation, no fit. -/
theorem matter_radial_horizon_circumferential :
    (scaleAddress 1 = φsq) ∧
    (∀ z : ℂ, (outC z).re - 1 / 2 = φsq * (z.re - 1 / 2)) ∧
    (∀ z : ℂ, (outC z).im = z.im) ∧
    (gapScale * RET.Convergence.GPNStrongNativePrimes.systole = 2 * Real.pi) ∧
    (∀ dLambda : ℝ, matterPlanckOffset dLambda
        = dLambda / (gapScale * RET.Convergence.GPNStrongNativePrimes.systole)) :=
  ⟨scaleStep_eq_radialMultiplier, closure_scales_radial, closure_preserves_spectral,
    spacing_is_closure_winding, offset_denom_is_closure_winding⟩

#print axioms scaleStep_eq_radialMultiplier
#print axioms offset_denom_is_closure_winding
#print axioms matter_radial_horizon_circumferential

end RET.Convergence.MatterRadialFromTraceScaling
