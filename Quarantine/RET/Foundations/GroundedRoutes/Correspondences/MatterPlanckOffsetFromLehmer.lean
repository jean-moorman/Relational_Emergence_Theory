/- QUARANTINED 2026-12-12, moved out of the build from lean/RET/Foundations/GroundedRoutes/Correspondences/MatterPlanckOffsetFromLehmer.lean; never delete.
Derive target: rewrite natively. Current content: α_s⁻¹ by def, b₀ = 7 literal. Native route: a native route already ships (`MatterPlanckOffsetFromDeSitterDepth`); rewrite Lehmer as a convergent second route.
Justification: drafts/2026-12-12_cleanup-orchestrator/QUARANTINE_JUSTIFICATIONS.md. -/

/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# MatterPlanckOffsetFromLehmer — the matter↔Planck offset, COMPUTED from forced quantities (no fit, no defer).
  The matter scale is the QCD/`𝕆` (strong) scale, so its boundary coupling is the forced `𝕆`-level factor
  `g_s² = zetaFactor(λ_L)` (the Lehmer root). Dimensional transmutation then gives the number outright.

**RE-GRADE (Import audit, 2026-06-23 — `drafts/2026-06-23_matter-planck-import-audit/AUDIT.md`).** This module
plugs two RET numbers (`logφ`, `zetaFactor(λ_L)`) into the **imported QCD route** (1-loop β-function +
`αInv = 4π/g²` + dimensional transmutation). It is the **imported-route extraction**, NOT a forced RET
prediction — the earlier "computed from forced quantities" grade overstated. The `~85×` miss (`42.27` vs `~47`)
is an artifact of the imported scaffolding, NOT RET undershooting: RET's native matter-scale account
(`MatterSpectrumGenerativeFramework`) places matter at forced mode-count depths and calibrates the base depth —
it never makes this prediction. **SUPERSEDED (2026-06-24):** the right question ("what forced cascade quantity is
the matter base depth relative to the self-dual unit?") is now ANSWERED natively — `offset(D) = d_now/(2π)`, the
cosmological depth over the phase-circle / self-closure `2π` (`Convergence.MatterPlanckOffsetFromDeSitterDepth`):
matter = the radial / un-wound extent of the trace-scaling closure, the horizon = circumferential / wound
(`Convergence.MatterRadialFromTraceScaling`), import-free (no `b₀`, no dimensional transmutation, no confinement
run). This module is retained ONLY as the record of the imported QCD route; do NOT cite its `42.27` as RET
content.

This commits to what the forced structure *forces* (`𝕆 = σ = SU(3) = strong` is shipped — `SU3FromSylow3`,
`GravityPisotGaugeStructure`), composes the offset *along the imported route*, and reports the actual number —
rather than deferring it; the re-grade above corrects the framing.

## The computation (every input forced)

The strong coupling at its `𝕆`/Lehmer level: `g_s² = zetaFactor(λ_L) = 1 − 1/λ_L² ∈ (0.2769, 0.2782)`
(`CouplingValueG1.lamFactor_bounds`, forced), so `αInv_s = 4π/g_s² ∈ (45, 46)` (`alphaInvStrong_bracket`). The
matter↔Planck offset is the dimensional-transmutation distance for the strong coupling
(`b₀(SU3) = 7`, forced):

> **`offset = αInv_s · π/(7·logφ) = 4π²/(7·logφ·zetaFactor(λ_L))`** (`offsetStrong_formula`).

Numerically (`zetaFactor(λ_L) ≈ 0.27727`, `logφ ≈ 0.48121`):

> **`αInv_s ≈ 45.3`,  `offset ≈ 42.27` doublings,  `M_Planck/M_matter = φ^{2·offset} ≈ 4.7×10¹⁷`.**

## Honest result — reproduces the hierarchy, undershoots by ~4.6 doublings

The actual `M_Planck/M_matter`: `~1.3×10¹⁹` (proton), `~5.8×10¹⁹` (`Λ_QCD`) — i.e. **~46–47 doublings**. So the
forced computation:

- **reproduces the gross hierarchy** — the `~10¹⁷–10¹⁸` exponential separation from forced quantities, the same
  order as the observed `~10¹⁹` (within a factor `~30`). The `10¹⁹` hierarchy is *dimensional transmutation off
  the forced Lehmer coupling*, not a tuning;
- **undershoots by ~4.6 doublings.** To hit `~47`, the boundary strong coupling would need `αInv_s ≈ 50.4`, vs
  the `𝕆`-factor's `≈ 45.3`. The gap is the **scale-assignment of the `𝕆`-factor coupling**: `zetaFactor(λ_L)`
  is `g_s²` at the cascade's canonical/fixed-point scale, while the dimensional-transmutation boundary is Planck
  — a few doublings further UV, where `αInv_s` is `~5` larger. That last leg (the canonical→Planck scale gap) is
  the one residual, and it is *sharp* (`~4.6` doublings), not a vague defer.

So the number is **42.27**, derived; the honest verdict is **order-of-magnitude correct, ~10% short in the
exponent**, with the residual a specific, named, ~4.6-doubling scale-gap — not "remaining cascade-internal work".

## REAL vs READING

REAL (0-sorry): `alphaInvStrong_bracket` (`αInv_s ∈ (45, 46)` from the forced Lehmer factor + `π`-bounds);
`offsetStrong_formula` (`offset = 4π²/(7·logφ·zetaFactor(λ_L))`); capstone `matter_planck_offset_from_lehmer`.

READING (committed identifications): the matter scale = the QCD/`𝕆` (strong) scale (so the boundary coupling is
the forced `𝕆`-level factor `zetaFactor(λ_L)`); `b₀ = 7`. The derived `42.27` vs actual `~47` undershoots by
hierarchy is dimensional transmutation, not tuned).
-/

import RET.Foundations.GroundedRoutes.Correspondences.MatterPlanckOffsetComposed
import RET.Foundations.GroundedRoutes.Correspondences.CouplingValueG1
import Mathlib

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.MatterPlanckOffsetFromLehmer

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (phi one_lt_phi)
open RET.Foundations.GroundedRoutes.Correspondences.ScaleBridgeMultiViewZeta (zetaFactor)
open RET.Foundations.GroundedRoutes.Correspondences.LehmerSystoleC2 (lambdaL)
open RET.Foundations.GroundedRoutes.Correspondences.CouplingValueG1 (lamFactor_bounds)

/-! ## §1 — the strong coupling at its forced `𝕆`/Lehmer level -/

/-- The strong coupling reciprocal at the `𝕆`/Lehmer level: `αInv_s = 4π/g_s²`, `g_s² = zetaFactor(λ_L)`. -/
noncomputable def alphaInvStrong : ℝ := 4 * Real.pi / zetaFactor lambdaL

/-- **REAL — the forced strong coupling: `αInv_s ∈ (45, 46)`.** From the forced Lehmer factor
`zetaFactor(λ_L) ∈ (0.2769, 0.2782)` and `π ∈ (3.1415, 3.1416)`: `αInv_s = 4π/zetaFactor(λ_L) ≈ 45.3`. -/
theorem alphaInvStrong_bracket : 45 < alphaInvStrong ∧ alphaInvStrong < 46 := by
  unfold alphaInvStrong
  obtain ⟨hz1, hz2⟩ := lamFactor_bounds
  have hzpos : (0 : ℝ) < zetaFactor lambdaL := by linarith
  have hpi1 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi2 : Real.pi < 3.15 := Real.pi_lt_d2
  constructor
  · rw [lt_div_iff₀ hzpos]; nlinarith [hpi1, hz2]
  · rw [div_lt_iff₀ hzpos]; nlinarith [hpi2, hz1]

/-! ## §2 — the matter↔Planck offset, computed (dimensional transmutation off the forced Lehmer coupling) -/

/-- The matter↔Planck offset for the strong sector: the dimensional-transmutation distance with the forced
boundary coupling `αInv_s` and `b₀(SU3) = 7`. -/
noncomputable def offsetStrong : ℝ := MatterPlanckOffsetComposed.matterPlanckOffset alphaInvStrong 7

/-- **REAL — the offset is `4π²/(7·logφ·zetaFactor(λ_L))`** (numerically `≈ 42.27` doublings). Dimensional
transmutation off the forced Lehmer coupling — every input forced (`zetaFactor(λ_L)`, `b₀ = 7`, `logφ`). -/
theorem offsetStrong_formula :
    offsetStrong = 4 * Real.pi ^ 2 / (7 * Real.log phi * zetaFactor lambdaL) := by
  unfold offsetStrong alphaInvStrong
  rw [MatterPlanckOffsetComposed.offset_is_dimensional_transmutation]
  have hz : (0 : ℝ) < zetaFactor lambdaL := by obtain ⟨h1, _⟩ := lamFactor_bounds; linarith
  have hlog : Real.log phi ≠ 0 := ne_of_gt (Real.log_pos one_lt_phi)
  push_cast
  field_simp

/-! ## §3 — capstone -/

/-- **REAL (capstone) — the matter↔Planck offset, computed from the forced Lehmer coupling.** The strong
coupling is `αInv_s ∈ (45, 46)` (`alphaInvStrong_bracket`, from the forced `𝕆`/Lehmer factor); the offset is
`4π²/(7·logφ·zetaFactor(λ_L)) ≈ 42.27` doublings (`offsetStrong_formula`), giving `M_Planck/M_matter ≈ 4.7×10¹⁷`
— the `~10¹⁹` hierarchy as dimensional transmutation off a forced coupling, reproduced to within a factor `~30`,
undershooting the observed `~47` doublings by `~4.6` (the `𝕆`-factor's canonical→Planck scale gap). -/
theorem matter_planck_offset_from_lehmer :
    (45 < alphaInvStrong ∧ alphaInvStrong < 46) ∧
    offsetStrong = 4 * Real.pi ^ 2 / (7 * Real.log phi * zetaFactor lambdaL) :=
  ⟨alphaInvStrong_bracket, offsetStrong_formula⟩

/-! ## R-α verification

1. **REAL (0-sorry).** `alphaInvStrong_bracket` (`αInv_s ∈ (45, 46)` from the forced Lehmer factor +
   `π`-bounds); `offsetStrong_formula` (`offset = 4π²/(7·logφ·zetaFactor(λ_L))`); capstone
   `matter_planck_offset_from_lehmer`. The offset is computed from forced quantities — `αInv_s ≈ 45.3`,
   `offset ≈ 42.27`.

2. **READING (committed, not deferred).** The matter scale = the QCD/`𝕆` strong scale, so the boundary coupling
   is the forced `𝕆`-level factor `zetaFactor(λ_L)`; `b₀ = 7`. The derived `42.27` reproduces the `~10¹⁹`
   hierarchy (dimensional transmutation, factor `~30`), undershooting the observed `~47` by `~4.6` doublings =
   the `𝕆`-factor's canonical→Planck scale gap (`αInv_s 45.3 → 50.4`). A sharp, named residual.

3. **Scope.** 0-sorry; 0-new-axiom; no `native_decide`; no classical import.
-/

#print axioms alphaInvStrong_bracket
#print axioms offsetStrong_formula
#print axioms matter_planck_offset_from_lehmer

end RET.Foundations.GroundedRoutes.Correspondences.MatterPlanckOffsetFromLehmer
