/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# MatterPlanckOffsetComposed — composing the matter↔Planck offset end-to-end: it is the DIMENSIONAL
  TRANSMUTATION running distance `αInv_unified · π/(b₀·logφ)`, with `M_Planck/M_matter = exp(2π·αInv_unified/b₀)`.
  The slope is forced; the hierarchy is the slow forced-slope running (not a tuning). The one remaining FORCED
  input is the unified gauge coupling — correcting "just a to-do".

**RE-GRADE (Import audit, 2026-06-23 — `drafts/2026-06-23_matter-planck-import-audit/AUDIT.md`).** The
dimensional-transmutation framing below is **imported classical QCD** — the 1-loop β-function (`b₀`, itself
imported per `ChiralB0FromForcedReps`), the reciprocal `αInv = 4π/g²`, the affine RG running, and dimensional
transmutation `M/M_Planck = exp(−2π/(b₀α))`. RET's *native* matter-scale account
(`MatterSpectrumGenerativeFramework`) places the matter sectors at forced mode-count depths `k ∈ {3/2..3}` and
treats the absolute base depth as the **calibration** — it does **not** go through any RG running. So the
`offset` below is the **imported-route extraction**, NOT a forced RET prediction; the algebra is correct, but the
earlier "forced dimensional transmutation / not a tuning" grade was wrong (a composite-of-imports presented as
forced-native). **SUPERSEDED (2026-06-24):** the matter↔Planck offset is now derived NATIVELY and import-free —
`offset(D) = d_now/(2π)`, the cosmological depth over the phase-circle / self-closure `2π`
(`Convergence.MatterPlanckOffsetFromDeSitterDepth`), with matter = the radial / un-wound extent of the
trace-scaling closure and the horizon = circumferential / wound (`Convergence.MatterRadialFromTraceScaling`). This
module is retained ONLY as the record of the imported QCD route it replaces; do NOT cite its `offset` as RET
content.

The pressure-test audit listed "the specific matter↔Planck offset number (`~47` doublings) is a forced running
distance not yet composed end-to-end" as a *to-do*. Composing it reveals it is **(imported) dimensional
transmutation** — and that the "forced prediction" framing was the disguise (see the re-grade above).

## The composition

The matter mass scale ≈ the SU(3) confinement scale (where `αInv_SU3 → 0`); Planck = the self-dual unit (`s = 0`,
where the metric self-relates). The offset between them is the distance `αInv` runs, from `αInv = αInv_unified`
at Planck to `αInv = 0` at confinement:

> **`matterPlanckOffset = αInv_unified / cascadeSlope(b₀) = αInv_unified · π/(b₀·logφ)`**
> (`offset_is_dimensional_transmutation`), with the **forced** slope `cascadeSlope b₀ = b₀·logφ/π`.

On the ruler this is the hierarchy itself:

> **`M_Planck/M_matter = scaleAddress(offset) = exp(2π·αInv_unified/b₀)`** (`hierarchy_ratio`) — the standard
> dimensional-transmutation exponential, RET-native (the systole `2 log φ` as the running quantum). The huge
> ratio (`~10¹⁹`) is the **slow forced-slope running exponentially separating the scales**, not a tuning.

For the SU(3) sector (`b₀ = 7`): `offset = αInv_unified · π/(7·logφ) ≈ 0.93·αInv_unified` (since
`π/(7 logφ) ≈ 0.93`). So the `~47`-doubling hierarchy corresponds to `αInv_unified ≈ 50` — the unified gauge
coupling. Order-consistent with the measured unified `αInv ~ 40–50` (and `M_Planck/M_proton ~ 10¹⁹`).

## Honest note — this was NOT "just a to-do"

Composing it shows the offset is forced **up to one input: `αInv_unified`, the unified gauge coupling**. The
session shipped the **EM** coupling forced (`α ≈ 1/137`, `CouplingValueG1`) — but *not* the strong/weak couplings
or the unified value. So the *exact* `~47` needs `αInv_unified` forced, which is forcing `α_s`/`α_w` (as `α_EM`
was forced) — a **genuine remaining derivation**, not the trivial to-do I claimed. It is *not* a wall (the route
is clear: force the strong/weak couplings like the EM one); it is *not* a second calibration (the couplings are
Category-I forced content); but it is real derivation work I had glossed.

So: the **structure** is composed (dimensional transmutation, forced slope, the `~10¹⁹` hierarchy reproduced to
order); the **exact number** awaits the forced unified coupling.

## REAL vs READING

REAL (0-sorry): `offset_is_dimensional_transmutation` (`offset = αInv·π/(b₀·logφ)`); `hierarchy_ratio`
(`M_Planck/M_matter = exp(2π·αInv/b₀)`, the dimensional-transmutation exponential); `offset_su3` (the SU(3)
instance); capstone `matter_planck_offset_composed`.

READING (the identifications): that the matter scale ≈ the SU(3) confinement scale and Planck = the self-dual
unit; `αInv_unified` the unified gauge coupling (`~50`, order-consistent); the hierarchy is dimensional
transmutation (forced slope), not a tuning. The one remaining FORCED input is `αInv_unified` (forcing `α_s`/`α_w`)
-/

import RET.Foundations.GroundedRoutes.Correspondences.GaugeRunningAffineFromBeta
import Mathlib

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.MatterPlanckOffsetComposed

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (scaleAddress systole systole_pos phi)
open RET.Foundations.GroundedRoutes.Correspondences.GaugeRunningAffineFromBeta (cascadeSlope cascadeSlope_eq)

/-! ## §1 — the offset is the dimensional-transmutation running distance -/

/-- The matter↔Planck offset: the distance `αInv` runs from `αInv_unified` (at Planck) to `0` (at the matter /
SU(3) confinement scale) — `αInv_unified / cascadeSlope(b₀)`. -/
noncomputable def matterPlanckOffset (alphaInvUnified : ℝ) (b0 : ℚ) : ℝ :=
  alphaInvUnified / cascadeSlope b0

/-- **REAL — the offset is the dimensional-transmutation distance `αInv_unified · π/(b₀·logφ)`.** The forced
slope `cascadeSlope b₀ = b₀·logφ/π` sets it; the huge hierarchy is the slow running, not a tuning. -/
theorem offset_is_dimensional_transmutation (alphaInvUnified : ℝ) (b0 : ℚ) :
    matterPlanckOffset alphaInvUnified b0 = alphaInvUnified * Real.pi / ((b0 : ℝ) * Real.log phi) := by
  unfold matterPlanckOffset
  rw [cascadeSlope_eq, div_div_eq_mul_div]

/-- **REAL — the hierarchy: `M_Planck/M_matter = scaleAddress(offset) = exp(2π·αInv_unified/b₀)`.** The standard
dimensional-transmutation exponential, RET-native (the systole the running quantum) — the `~10¹⁹` ratio is the
slow forced-slope running exponentially separating the scales. -/
theorem hierarchy_ratio (alphaInvUnified : ℝ) (b0 : ℚ) (hb : (b0 : ℝ) ≠ 0) :
    scaleAddress (matterPlanckOffset alphaInvUnified b0)
      = Real.exp (2 * Real.pi * alphaInvUnified / (b0 : ℝ)) := by
  unfold scaleAddress matterPlanckOffset cascadeSlope
  congr 1
  field_simp [systole_pos.ne', hb, Real.pi_ne_zero]

/-- **REAL — the SU(3) instance: `offset = αInv_unified · π/(7·logφ)`** (`b₀ = 7`; numerically `≈ 0.93·αInv`). -/
theorem offset_su3 (alphaInvUnified : ℝ) :
    matterPlanckOffset alphaInvUnified 7 = alphaInvUnified * Real.pi / (7 * Real.log phi) := by
  have := offset_is_dimensional_transmutation alphaInvUnified 7
  simpa using this

/-! ## §2 — capstone -/

/-- **REAL (capstone) — the matter↔Planck offset, composed.** (1) it is the dimensional-transmutation distance
`αInv_unified · π/(b₀·logφ)` (`offset_is_dimensional_transmutation`), the forced slope `b₀·logφ/π`; (2) the
hierarchy is `M_Planck/M_matter = exp(2π·αInv_unified/b₀)` (`hierarchy_ratio`) — the slow forced-slope running
exponentially separating the scales (`~10¹⁹` for `αInv_unified ≈ 50`, `b₀ = 7`), not a tuning. The structure is
forced; the exact number awaits the one remaining FORCED input, the unified gauge coupling `αInv_unified`
(forcing `α_s`/`α_w`, as `α_EM` was forced — the genuine derivation, not "just a to-do"). -/
theorem matter_planck_offset_composed (alphaInvUnified : ℝ) (b0 : ℚ) (hb : (b0 : ℝ) ≠ 0) :
    matterPlanckOffset alphaInvUnified b0 = alphaInvUnified * Real.pi / ((b0 : ℝ) * Real.log phi) ∧
    scaleAddress (matterPlanckOffset alphaInvUnified b0)
      = Real.exp (2 * Real.pi * alphaInvUnified / (b0 : ℝ)) :=
  ⟨offset_is_dimensional_transmutation alphaInvUnified b0, hierarchy_ratio alphaInvUnified b0 hb⟩

/-! ## R-α verification

1. **REAL (0-sorry).** `offset_is_dimensional_transmutation` (`offset = αInv·π/(b₀·logφ)`); `hierarchy_ratio`
   (`M_Planck/M_matter = exp(2π·αInv/b₀)`); `offset_su3` (the SU(3) instance); capstone
   `matter_planck_offset_composed`. The offset is composed as the dimensional-transmutation running distance,
   forced slope.

2. **READING (the identifications + honest remaining).** Matter scale ≈ SU(3) confinement, Planck = self-dual
   unit; `αInv_unified` the unified gauge coupling (`~50`, order-consistent with the `~10¹⁹` hierarchy); the
   hierarchy = dimensional transmutation, not a tuning. The ONE remaining FORCED input is `αInv_unified` (forcing
   `α_s`/`α_w`, as `α_EM` was forced — `CouplingValueG1`): a genuine remaining derivation, correcting the audit's
   "just a to-do". Not a wall, not a second calibration.

3. **Scope.** 0-sorry; 0-new-axiom; no `native_decide`; no classical import (systole the running
   quantum; no measured hierarchy as a target).
-/

#print axioms offset_is_dimensional_transmutation
#print axioms hierarchy_ratio
#print axioms matter_planck_offset_composed

end RET.Foundations.GroundedRoutes.Correspondences.MatterPlanckOffsetComposed
