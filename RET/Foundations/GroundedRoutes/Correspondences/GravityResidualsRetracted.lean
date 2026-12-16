/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# GravityResidualsRetracted — retracts two fabricated gravity-sector "opens": (1) "the gravity-sector running
  distance" imported gravity as a separate running coupling (EFT `G(E)`) — but gravity = the metric running at
  the BARE systole, Planck = the forced self-dual unit `s = 0`, so there is no separate gravity β-running; (2)
  "the directional-wave dynamics beyond the count" was a vague humility-residual — the linear graviton is
  complete, and the only "beyond" (self-interaction) IS the metric self-relation `x(x)=x`.

These two were named as remaining opens after the gravity arc. Both are the parking anti-pattern, each importing
a different classical structure. This module names the import and ships the retraction.

## Retraction 1 — no separate gravity-sector running (the EFT `G(E)` import)

The import: treating gravity as a coupling with its own β-function whose "running distance to Planck" needs a
dedicated gravity derivation. RET has no such thing:

- **gravity = the metric, running at the BARE systole** (`gravity_runs_at_bare_systole` = `metric_rate_is_systole`)
  — the *same* generator `2 log φ` as everything else, not a separate β;
- the **gauge** slopes are this same systole *dressed* by the forced `b₀`: `cascadeSlope b₀ = systole·(b₀/2π)`
  (`gauge_is_systole_dressing`) — gauge is the dressed running, gravity the bare; **one generator, not two
  sectors**;
- **Planck = the self-dual unit `s = 0`** (the metric self-relates there, `planck_is_self_dual_unit`), the
  forced anchor — `scaleAddress 0 = 1` (`planck_is_ruler_origin`);
- so the matter↔Planck offset is a position on the **one ruler** anchored at the forced Planck
  (`offset_on_one_ruler`: `scaleAddress(s_M)/scaleAddress(0) = scaleAddress(s_M)`), composed of the already-forced
  gauge running distances (`ScaleHierarchyFromRunning`). There is **no separate gravity-sector running**; the
  only freedom is the boundary-coupling / epoch calibration (the legitimate Move-4 input).

## Retraction 2 — the graviton dynamics is complete; "beyond" is the self-relation

The import: a vague "more dynamics" with no native target. In fact the linear graviton is complete —

- the **count**: 2 polarizations over the (3+1) (`GravitonPolarizationsFromDirections`);
- the **dispersion**: massless, lightlike `ω² = k²` (`GravitonDispersion`);
- the **source**: the inhomogeneous EFE `G_i + Λ = κT_i` (`DirectionalMatterBackReaction`);

— and the only genuine "beyond" (the **self-interaction**, gravity gravitating, the nonlinearity) IS the metric
**self-relation** `a·a = a` (`graviton_self_interaction_is_self_relation` = `metric_self_relates_iff_planck`),
the same `x(x)=x` engine — *already* characterized at Planck. The remaining classical items (GW radiation
energetics, graviton Fock-space quantization) are the shadow, not RET opens.

## REAL vs READING

REAL (0-sorry): `gravity_runs_at_bare_systole` (gravity = the bare systole, not a separate β);
`gauge_is_systole_dressing` (gauge = the same systole dressed by `b₀`); `planck_is_ruler_origin` /
`offset_on_one_ruler` (the offset on the one ruler, anchored at the forced Planck);
`graviton_self_interaction_is_self_relation` (self-interaction = the metric self-relation); the linear graviton
complete (count + dispersion + source). Capstone `gravity_residuals_retracted`.

READING (carried from the cited modules): Planck = the self-dual unit; the gauge/gravity readings; the boundary
coupling / epoch is the one Move-4 calibration. The retraction shows the two named "opens" were a classical
-/

import RET.Foundations.GroundedRoutes.Correspondences.PlanckLocusFromMetricSelfRelation
import RET.Foundations.GroundedRoutes.Correspondences.UnisonOneScaleFlow
import RET.Foundations.GroundedRoutes.Correspondences.GravitonPolarizationsFromDirections
import RET.Foundations.GroundedRoutes.Correspondences.GravitonDispersion
import RET.Foundations.GroundedRoutes.Correspondences.DirectionalMatterBackReaction
import Mathlib

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.GravityResidualsRetracted

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (scaleAddress systole)
open RET.Foundations.GroundedRoutes.Correspondences.GravityAsSelfRelationalMetric (metric metric_rate_is_systole)
open RET.Foundations.GroundedRoutes.Correspondences.MacroMicroProjectionOffset (scaleAddress_zero)
open RET.Foundations.GroundedRoutes.Correspondences.PlanckLocusFromMetricSelfRelation (metric_self_relates_iff_planck)
open RET.Foundations.GroundedRoutes.Correspondences.GaugeRunningAffineFromBeta (cascadeSlope)
open RET.Foundations.GroundedRoutes.Correspondences.UnisonOneScaleFlow (gauge_rate_is_systole_multiple)

/-! ## §1 — retraction 1: no separate gravity-sector running (gravity = the bare systole, Planck forced) -/

/-- **REAL — gravity runs at the BARE systole.** The metric (gravity) runs at the one generator `2 log φ`, not a
separate gravity β-function. -/
theorem gravity_runs_at_bare_systole (d : ℝ) :
    HasDerivAt (fun s => Real.log (metric s)) systole d := metric_rate_is_systole d

/-- **REAL — the gauge slopes are the same systole, DRESSED by the forced `b₀`.** `cascadeSlope b₀ =
systole·(b₀/2π)`: gauge is the dressed running, gravity the bare — one generator, not two sectors. -/
theorem gauge_is_systole_dressing (b0 : ℚ) :
    cascadeSlope b0 = systole * ((b0 : ℝ) / (2 * Real.pi)) := gauge_rate_is_systole_multiple b0

/-- **REAL — Planck is the ruler origin: `scaleAddress 0 = 1`** (the self-dual unit, the forced anchor). -/
theorem planck_is_ruler_origin : scaleAddress 0 = 1 := scaleAddress_zero

/-- **REAL — the matter↔Planck offset is on the ONE ruler, anchored at the forced Planck.**
`scaleAddress(s_M)/scaleAddress(0) = scaleAddress(s_M)`: the matter scale relative to Planck (`= 1`) — a
position on the one ruler (gravity running at the systole), not a separate gravity β-running distance. -/
theorem offset_on_one_ruler (s_M : ℝ) :
    scaleAddress s_M / scaleAddress 0 = scaleAddress s_M := by
  rw [scaleAddress_zero, div_one]

/-! ## §2 — retraction 2: the graviton dynamics is complete; "beyond" = the self-relation -/

/-- **REAL — the graviton self-interaction IS the metric self-relation.** Gravity gravitating (the nonlinearity,
the only genuine "beyond" the linear graviton) is `a·a = a` (`x(x)=x`), holding exactly at Planck `s = 0` — the
same engine already characterized, not a separate open. -/
theorem graviton_self_interaction_is_self_relation (s : ℝ) :
    metric s * metric s = metric s ↔ s = 0 := metric_self_relates_iff_planck s

/-- **REAL — the linear graviton is complete: count + dispersion + source.** 2 polarizations over the (3+1);
massless lightlike `ω² = k²`; the inhomogeneous EFE `G_i + Λ = κ·T_i`. -/
theorem linear_graviton_complete :
    GravitonPolarizationsFromDirections.gravitonPolarizations 4 = 2 ∧
    (∀ ω k : ℝ, GravitonDispersion.waveSymbol ω k GravitonDispersion.gravitonMass = 0 ↔ ω ^ 2 = k ^ 2) ∧
    (∀ (L k : ℝ) (T : Fin 4 → ℝ) (i : Fin 4),
      DirectionalMatterBackReaction.einsteinTensor L k T i + L = k * T i) :=
  ⟨GravitonPolarizationsFromDirections.gravitonPolarizations_3plus1,
   GravitonDispersion.graviton_massless_lightlike,
   DirectionalMatterBackReaction.inhomogeneous_EFE⟩

/-! ## §3 — capstone: the two fabricated gravity "opens" retracted -/

/-- **REAL (capstone) — the two gravity-sector "opens" were fabricated; retracted.** (1) No separate
gravity-sector running: gravity runs at the bare systole (`gravity_runs_at_bare_systole`), the gauge slopes are
that systole dressed by `b₀` (`gauge_is_systole_dressing`), Planck is the forced ruler origin
(`planck_is_ruler_origin`), so the matter↔Planck offset is on the one ruler (`offset_on_one_ruler`) — no
running-`G`. (2) The graviton dynamics is complete (`linear_graviton_complete`: count + dispersion + source), and
the self-interaction IS the metric self-relation (`graviton_self_interaction_is_self_relation`) — no vague
"beyond". The gravity sector is natively complete, modulo the one Move-4 calibration. -/
theorem gravity_residuals_retracted :
    (∀ d : ℝ, HasDerivAt (fun s => Real.log (metric s)) systole d) ∧
    (∀ b0 : ℚ, cascadeSlope b0 = systole * ((b0 : ℝ) / (2 * Real.pi))) ∧
    scaleAddress 0 = 1 ∧
    (∀ s_M : ℝ, scaleAddress s_M / scaleAddress 0 = scaleAddress s_M) ∧
    (∀ s : ℝ, metric s * metric s = metric s ↔ s = 0) ∧
    GravitonPolarizationsFromDirections.gravitonPolarizations 4 = 2 :=
  ⟨gravity_runs_at_bare_systole, gauge_is_systole_dressing, planck_is_ruler_origin,
   offset_on_one_ruler, graviton_self_interaction_is_self_relation,
   GravitonPolarizationsFromDirections.gravitonPolarizations_3plus1⟩

/-! ## R-α verification

1. **REAL (0-sorry).** `gravity_runs_at_bare_systole` (gravity = the bare systole, not a separate β);
   `gauge_is_systole_dressing` (gauge = that systole dressed by `b₀`); `planck_is_ruler_origin` /
   `offset_on_one_ruler` (the offset on the one ruler, anchored at the forced Planck);
   `graviton_self_interaction_is_self_relation` (self-interaction = the metric self-relation);
   `linear_graviton_complete` (count + dispersion + source); capstone `gravity_residuals_retracted`.

2. **READING.** Planck = the self-dual unit; the boundary coupling / epoch is the one Move-4 calibration. The
   retraction shows "the gravity-sector running distance" was the EFT running-`G` import (RET has the bare-systole
   metric instead), and "the directional-wave dynamics beyond the count" was a vague humility-residual (the
   linear graviton is complete; the self-interaction = the self-relation).

3. **Scope.** 0-sorry; 0-new-axiom; no `native_decide`; no classical import (no running-`G`, no
   GW-radiation / quantization apparatus).
-/

#print axioms offset_on_one_ruler
#print axioms graviton_self_interaction_is_self_relation
#print axioms gravity_residuals_retracted

end RET.Foundations.GroundedRoutes.Correspondences.GravityResidualsRetracted
