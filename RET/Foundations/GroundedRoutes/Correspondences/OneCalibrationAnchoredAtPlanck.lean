/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# OneCalibrationAnchoredAtPlanck — the one Move-4 calibration has a physical identity: the Planck / self-dual-unit
  scale (`s = 0`, where gravity self-relates). Every magnitude is a forced offset from it. The pressure-test
  consolidation: A/B/C/E (cosmo / matter / gauge / Planck) collapse to one; the lone candidate second calibration
  is `Ω_DE` (named, open).

This consolidates the one-calibration pressure-test audit
(`drafts/2026-06-23_one-calibration-pressure-test/AUDIT.md`). The gravity arc this session **identified** the one
calibration — it is not merely "the depth `d_now`" but the **Planck / self-dual-unit / gravity-self-coupling
scale** (`s = 0`).

## The anchor is forced; its physical value is the one calibration

- **the anchor is the self-dual unit `s = 0`** — `scaleAddress 0 = 1`, the unique self-dual point where macro and
  micro coincide (`anchor_is_self_dual_unit`);
- **gravity fixes the anchor** — the metric self-relates (`a·a = a`) exactly there
  (`gravity_fixes_anchor` = `PlanckLocusFromMetricSelfRelation.metric_self_relates_iff_planck`): Planck = the
  gravity self-coupling locus = the anchor;
- **every magnitude is a forced offset from the anchor** — `scaleAddress Δ = scaleAddress 0 · scaleAddress Δ`
  (`every_scale_from_anchor`); a ratio of two scales is the offset `scaleAddress(s−t)` (`ratio_is_forced_offset`),
  forced when the offset is forced.

So the *dimensionless* structure (all ratios, all offsets) is forced; the **one** dimensionful input is the
anchor's physical value (equivalently the present `Λ` / the epoch — the same number, two faces, since
`d_now = log_φ √(12π/Λ)`).

## The pressure-test verdict (audit §3)

- **collapse to one:** the cosmological depth (A), the matter mass scale (B, a forced running distance from the
  anchor), the gauge boundary coupling (C, the forced `α`), and the Planck scale (E, the anchor itself) all
  reduce to the **one** anchor. The whitepaper's "`d_now` vs `M` — two calibrations?" tension is resolved: `M` is
  forced relative to the forced Planck anchor.
- **the one candidate second calibration (honest open):** `Ω_DE ≈ 0.685` enters `w₀` (`MetaThawingEoS`); whether
  it is `f(epoch)` or an independent input (the cosmic energy partition / the coincidence problem) is **not**
  resolved here. Stated as a candidate-open — not a wall, not swept under "all forced". This is the sharpest next
  derivation for the one-calibration claim.
- **pending (not an open):** the specific matter↔Planck offset number (`~47` doublings) is a forced running
  distance not yet composed end-to-end.

## REAL vs READING

REAL (0-sorry): `anchor_is_self_dual_unit` (`scaleAddress 0 = 1`, the self-dual point); `gravity_fixes_anchor`
(the metric self-relates at the anchor = Planck); `every_scale_from_anchor` (every scale = the anchor × a
forced offset); `ratio_is_forced_offset` (ratios = offsets); capstone `one_calibration_anchored_at_planck`.

READING (the consolidation): that the anchor IS the physical Planck scale (the one Move-4 calibration, its value
the shadow); that A/B/C/E collapse to it (B a forced running distance, C the forced `α`); that `Ω_DE` is the one
-/

import RET.Foundations.GroundedRoutes.Correspondences.PlanckLocusFromMetricSelfRelation
import Mathlib

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.OneCalibrationAnchoredAtPlanck

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (scaleAddress scaleAddress_strictMono ratio_is_offset)
open RET.Foundations.GroundedRoutes.Correspondences.GravityAsSelfRelationalMetric (metric)
open RET.Foundations.GroundedRoutes.Correspondences.MacroMicroProjectionOffset
  (projectionDual scaleAddress_zero self_dual_iff_unit)
open RET.Foundations.GroundedRoutes.Correspondences.PlanckLocusFromMetricSelfRelation (metric_self_relates_iff_planck)

/-! ## §1 — the anchor is the self-dual unit; gravity fixes it -/

/-- **REAL — the anchor is the self-dual unit `s = 0`.** `scaleAddress 0 = 1` (the unit), and `s = 0` is the
unique self-dual point (macro and micro coincide there). -/
theorem anchor_is_self_dual_unit :
    scaleAddress 0 = 1 ∧ (∀ s : ℝ, projectionDual s = s ↔ s = 0) :=
  ⟨scaleAddress_zero, self_dual_iff_unit⟩

/-- **REAL — gravity fixes the anchor.** The metric self-relates (`a·a = a`) exactly at `s = 0` — Planck = the
gravity self-coupling locus = the anchor where the one calibration sits. -/
theorem gravity_fixes_anchor (s : ℝ) : metric s * metric s = metric s ↔ s = 0 :=
  metric_self_relates_iff_planck s

/-! ## §2 — every magnitude is a forced offset from the anchor -/

/-- **REAL — every scale is the anchor times its offset.** `scaleAddress Δ = scaleAddress 0 · scaleAddress Δ`:
the anchor (`= 1`) is the reference; every other scale is a forced offset from it. -/
theorem every_scale_from_anchor (Δ : ℝ) : scaleAddress Δ = scaleAddress 0 * scaleAddress Δ := by
  rw [scaleAddress_zero, one_mul]

/-- **REAL — a ratio of two scales is the forced offset.** `scaleAddress s / scaleAddress t = scaleAddress(s−t)`:
the relation between any two magnitudes is the offset on the one ruler — forced when the offset is forced. -/
theorem ratio_is_forced_offset (s t : ℝ) : scaleAddress s / scaleAddress t = scaleAddress (s - t) :=
  ratio_is_offset s t

/-! ## §3 — capstone: the one calibration is the Planck / self-dual-unit anchor -/

/-- **REAL (capstone) — the one calibration is the Planck / self-dual-unit anchor.** (1) the anchor is the
self-dual unit `s = 0`, `scaleAddress 0 = 1` (`anchor_is_self_dual_unit`); (2) gravity fixes it — the metric
self-relates there (`gravity_fixes_anchor`); (3) every magnitude is a forced offset from the anchor
(`every_scale_from_anchor`), every ratio the offset (`ratio_is_forced_offset`). So the dimensionless structure is
forced; the one dimensionful input is the anchor's physical value (the present `Λ` / the epoch — the same
number). The cosmo / matter / gauge / Planck inputs collapse to this one; the lone candidate second calibration
is `Ω_DE` (named, open — the audit). -/
theorem one_calibration_anchored_at_planck :
    (scaleAddress 0 = 1 ∧ (∀ s : ℝ, projectionDual s = s ↔ s = 0)) ∧
    (∀ s : ℝ, metric s * metric s = metric s ↔ s = 0) ∧
    (∀ Δ : ℝ, scaleAddress Δ = scaleAddress 0 * scaleAddress Δ) ∧
    (∀ s t : ℝ, scaleAddress s / scaleAddress t = scaleAddress (s - t)) :=
  ⟨anchor_is_self_dual_unit, gravity_fixes_anchor, every_scale_from_anchor, ratio_is_forced_offset⟩

/-! ## R-α verification

1. **REAL (0-sorry).** `anchor_is_self_dual_unit` (the anchor `s = 0`, `scaleAddress 0 = 1`, the self-dual
   point); `gravity_fixes_anchor` (the metric self-relates at the anchor = Planck); `every_scale_from_anchor`
   (every scale = the anchor × a forced offset); `ratio_is_forced_offset` (ratios = offsets); capstone
   `one_calibration_anchored_at_planck`.

2. **READING (the consolidation / audit verdict).** That the anchor IS the physical Planck scale (the one Move-4
   calibration, its value the shadow); that the cosmo / matter / gauge / Planck inputs collapse to it (matter a
   forced running distance, gauge the forced `α`); that `Ω_DE` is the one candidate second calibration (open, the
   coincidence problem). Audit: `drafts/2026-06-23_one-calibration-pressure-test/AUDIT.md`.

3. **Scope.** 0-sorry; 0-new-axiom; no `native_decide`; no classical import (the anchor is the native
   self-dual unit; its physical value is the shadow).
-/

#print axioms anchor_is_self_dual_unit
#print axioms gravity_fixes_anchor
#print axioms one_calibration_anchored_at_planck

end RET.Foundations.GroundedRoutes.Correspondences.OneCalibrationAnchoredAtPlanck
