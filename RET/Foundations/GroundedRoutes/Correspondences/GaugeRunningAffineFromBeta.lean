/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# GaugeRunningAffineFromBeta — wiring the cascade flow's gauge-coupling regime to the FORCED 1-loop
  β-coefficients `b₀ = (7, 19/6, −41/6)` through the systole map.

`RunningFlowFromCascade` derived "running" as the native cascade flow toward a fixed point — a HYPERBOLIC
contraction (`exp(−c·s)`), the shape for a quantity with an anomalous dimension (a mass). A gauge coupling is
the **marginal** regime instead: its fixed point is `g=0` (asymptotic freedom), and the running is NOT
exponential in `g`. The right variable is the **reciprocal** `u = αInv = 1/α = 4π/g²`, in which the marginal
flow is **AFFINE** — constant slope. This module derives that affine regime and connects its slope to the
already-forced `b₀` (`ChiralB0FromForcedReps`).

## The wiring (the affine slope IS the forced `b₀`, through the systole)

Classical 1-loop: `dαInv/d(ln μ) = b₀/(2π)` (constant — the affine slope). The systole map is the dictionary
between classical log-scale and cascade depth: a scale `μ` sits at depth `s = ln μ / systole`
(`UniversalScaleAddressOneParameter.surj_pos`), so `ln μ = systole·s` and
`d/d(ln μ) = (1/systole)·d/ds`. Hence in cascade depth the affine slope is

> **`cascadeSlope b₀ = b₀ · systole / (2π) = b₀ · (log φ) / π`** — and `cascadeSlope b₀ / systole = b₀/(2π)`,
> the standard 1-loop RG slope, with `b₀` the FORCED coefficient (`ChiralB0FromForcedReps`).

So `αInv(s) = αInv₀ + cascadeSlope(b₀)·s` runs affinely (`alphaInvFlow_affine`: constant derivative), and the
three gauge slopes are the forced numbers: `cascadeSlope(7)`, `cascadeSlope(19/6)`, `cascadeSlope(−41/6)` —
the SU(3) (asymptotically free, `b₀>0`), SU(2) (AF), and U(1)_Y (not AF, `b₀<0`) running, in cascade-depth
units. The rate `c` is no longer a free parameter: it is the forced `b₀` read through the systole.

## What is now derived vs the one genuine scheme/unit detail

DERIVED: the affine regime (the marginal coupling's `αInv` is linear in cascade depth); the slope =
`b₀·systole/(2π)`, with `b₀` forced (so the slope is forced); the systole map (cascade depth ↔ `ln μ`). The
1-loop β-coefficient is scheme-INDEPENDENT group theory (Casimirs + flavor count), forced here — NOT a scheme
detail.

THE ONE GENUINE SCHEME/UNIT DETAIL (legitimately the calibration): the integration constant `αInv₀` at a
reference depth (equivalently `Λ_QCD`, where the affine line crosses `αInv = 0`, i.e. `g→∞`) — one number,
dimensionful, the Move-4 calibration. Plus the ≥3-loop scheme-dependent coefficients. The *slope* (1-loop) is
forced; only the *offset* (Λ) is the unit.

## REAL vs READING

REAL (0-sorry): `cascadeSlope_eq` (`= b₀·logφ/π`); `alphaInvFlow_affine` (the flow is affine — constant
derivative = the slope); `classical_slope_from_cascade` (`cascadeSlope/systole = b₀/(2π)`, the 1-loop RG
slope); `su3_slope`/`su2_slope`/`u1_slope` (the three slopes from the FORCED `b₀ = 7, 19/6, −41/6`, via
`ChiralB0FromForcedReps`). Elementary `log`/`HasDerivAt` + the forced rationals.

READING (first-principles identifications): that `αInv = 1/g²` is the affine variable of the marginal
(gauge-coupling) cascade regime; that the classical 1-loop RG is the extraction; that the systole is the
cascade↔log-scale dictionary. The offset `Λ` is the one scheme/unit calibration (out of scope).
-/

import RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
import RET.Convergence.ChiralB0FromForcedReps
import Mathlib

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.GaugeRunningAffineFromBeta

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
open RET.Convergence.ChiralB0FromForcedReps

/-! ## §1 — the affine slope in cascade depth, set by the forced `b₀` through the systole -/

/-- The affine slope of `αInv = 1/g²` in cascade depth: the forced 1-loop coefficient `b₀` mapped through the
systole, `b₀·systole/(2π)`. -/
noncomputable def cascadeSlope (b0 : ℚ) : ℝ := (b0 : ℝ) * systole / (2 * Real.pi)

/-- **REAL — `cascadeSlope b₀ = b₀·(log φ)/π`** (since `systole = 2 log φ`). -/
theorem cascadeSlope_eq (b0 : ℚ) : cascadeSlope b0 = (b0 : ℝ) * Real.log phi / Real.pi := by
  unfold cascadeSlope systole; ring

/-! ## §2 — the affine coupling flow (αInv linear in cascade depth) -/

/-- The gauge coupling's reciprocal `αInv` along the cascade: affine, `αInv₀ + cascadeSlope(b₀)·s`. -/
noncomputable def alphaInvFlow (b0 : ℚ) (u0 s : ℝ) : ℝ := u0 + cascadeSlope b0 * s

/-- **REAL — the flow is AFFINE: constant slope `cascadeSlope b₀`.** `αInv` runs linearly in cascade depth
(the marginal-coupling regime), with derivative the forced slope everywhere. -/
theorem alphaInvFlow_affine (b0 : ℚ) (u0 s : ℝ) :
    HasDerivAt (alphaInvFlow b0 u0) (cascadeSlope b0) s := by
  have h1 : HasDerivAt (fun s : ℝ => cascadeSlope b0 * s) (cascadeSlope b0) s := by
    simpa using (hasDerivAt_id s).const_mul (cascadeSlope b0)
  have h2 : HasDerivAt (fun s : ℝ => u0 + cascadeSlope b0 * s) (0 + cascadeSlope b0) s :=
    (hasDerivAt_const s u0).add h1
  rw [zero_add] at h2
  exact h2

/-! ## §3 — the systole map: the classical slope is `b₀/(2π)` (the 1-loop RG slope) -/

/-- **REAL — through the systole map, the cascade slope IS the standard 1-loop RG slope `b₀/(2π)`.**
`cascadeSlope b₀ / systole = b₀/(2π)`: dividing by the systole (the cascade↔`ln μ` dictionary,
`ln μ = systole·s`) recovers `dαInv/d(ln μ) = b₀/(2π)`, with `b₀` the forced coefficient. -/
theorem classical_slope_from_cascade (b0 : ℚ) :
    cascadeSlope b0 / systole = (b0 : ℝ) / (2 * Real.pi) := by
  unfold cascadeSlope
  have hsys : systole ≠ 0 := systole_pos.ne'
  rw [div_div, mul_div_mul_right _ _ hsys]

/-! ## §4 — the three gauge slopes from the FORCED `b₀ = (7, 19/6, −41/6)` -/

/-- **REAL — the SU(3) running slope is forced: `cascadeSlope(b₀(SU(3))) = 7·(log φ)/π`** (asymptotically
free, `b₀ = 7 > 0`; `ChiralB0FromForcedReps.b0_SU3`). -/
theorem su3_slope : cascadeSlope b0SU3 = 7 * Real.log phi / Real.pi := by
  rw [cascadeSlope_eq, b0_SU3]; push_cast; ring

/-- **REAL — the SU(2) running slope is forced: `cascadeSlope(b₀(SU(2))) = (19/6)·(log φ)/π`** (AF, `19/6`). -/
theorem su2_slope : cascadeSlope b0SU2 = (19 / 6) * Real.log phi / Real.pi := by
  rw [cascadeSlope_eq, b0_SU2]; push_cast; ring

/-- **REAL — the U(1)_Y running slope is forced: `cascadeSlope(b₀(U(1))) = (−41/6)·(log φ)/π`** (NOT AF,
`−41/6 < 0`; the opposite running direction). -/
theorem u1_slope : cascadeSlope b0U1 = (-41 / 6) * Real.log phi / Real.pi := by
  rw [cascadeSlope_eq, b0_U1]; push_cast; ring

/-! ## §5 — assembled -/

/-- **REAL (capstone) — the gauge running's 1-loop slope is the forced `b₀`, wired through the systole.**
(1) `αInv = 1/g²` runs affinely along the cascade (`alphaInvFlow_affine`, the marginal-coupling regime);
(2) the cascade slope mapped through the systole is the standard 1-loop RG slope `b₀/(2π)`
(`classical_slope_from_cascade`); (3) the three gauge slopes are the FORCED numbers `b₀ = 7, 19/6, −41/6`
(`su3_slope`/`su2_slope`/`u1_slope`, from `ChiralB0FromForcedReps`). So the running rate is not free — it is
the forced β-coefficient through the systole; only the offset `Λ` (the integration constant) is the one
scheme/unit calibration. -/
theorem gauge_slope_is_forced_b0 :
    (∀ b0 : ℚ, ∀ u0 s : ℝ, HasDerivAt (alphaInvFlow b0 u0) (cascadeSlope b0) s) ∧
    (∀ b0 : ℚ, cascadeSlope b0 / systole = (b0 : ℝ) / (2 * Real.pi)) ∧
    cascadeSlope b0SU3 = 7 * Real.log phi / Real.pi ∧
    cascadeSlope b0SU2 = (19 / 6) * Real.log phi / Real.pi ∧
    cascadeSlope b0U1 = (-41 / 6) * Real.log phi / Real.pi :=
  ⟨alphaInvFlow_affine, classical_slope_from_cascade, su3_slope, su2_slope, u1_slope⟩

#print axioms cascadeSlope_eq
#print axioms alphaInvFlow_affine
#print axioms classical_slope_from_cascade
#print axioms su3_slope
#print axioms gauge_slope_is_forced_b0

end RET.Foundations.GroundedRoutes.Correspondences.GaugeRunningAffineFromBeta
