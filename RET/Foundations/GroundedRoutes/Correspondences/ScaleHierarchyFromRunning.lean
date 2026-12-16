/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# ScaleHierarchyFromRunning — the scale-bridge: an inter-scale offset is a FORCED running distance, not a
  fine-tuning. The "hierarchy problem" dissolves into `Δs = Δ(coupling)/slope` with the slope forced
  (`cascadeSlope b₀ = b₀·logφ/π`) — exactly as the CC problem dissolved into `Λ = K/N`.

**The reframe-first gate (on the scale-bridge).** The classical framing is the *hierarchy problem*: vastly
separated scales (the matter mass scale, the EW scale, Planck, the cosmological dof-count) as a fine-tuning
puzzle, "solved" by SUSY / extra dimensions / anthropics. RET refuses that import. By **Move 4**, every
dimensionless quantity is forced; an inter-scale *ratio* is dimensionless, hence forced — there is nothing to
tune. The mechanism is the **running** (the null/bridge coupling flow connects scales): the depth-offset between
two scales is the distance the coupling runs between them, `Δs = (u₁ − u₀)/cascadeSlope(b₀)`, and the slope is
the FORCED `b₀·(log φ)/π`. So a large scale ratio is a forced running distance over a forced slope — the
running, not a tuning.

## What is forced here (REAL)

- **The offset IS the running distance.** Running `αInv` from `u₀` to `u₁` takes exactly the depth-offset
  `scaleOffset u₀ u₁ b₀ = (u₁ − u₀)/cascadeSlope(b₀)` (`offset_runs_coupling`). The scale *ratio* between the two
  scales is `scaleAddress(scaleOffset) = exp(systole·Δu/slope)` — forced, given the boundary couplings.
- **The slope is forced.** `cascadeSlope b₀ = b₀·(log φ)/π` (`slope_forced`, the forced `b₀`).
- **The QCD/confinement hierarchy is the special case `u₁ = 0`.** `scaleOffset u₀ 0 b₀ = confinementDepth − s₀`
  (`confinement_is_running_offset`): the glueball/`Λ_QCD` scale below the reference is exactly the running
  distance to `αInv → 0` — already shipped (`ConfinementScaleFromRunning`), here recognized as one instance of
  the dissolved hierarchy.

So the hierarchy *problem* dissolves: there is no fine-tuning, only a forced running distance from one boundary
coupling. This is the same dissolution shape as `Λ = K/N` (the CC "problem") and `Q = (2+k)/6` (the Koide
"coincidence"): a classical puzzle reframed as forced RET structure.

## What remains (named precisely — a genuine open derivation, NOT a parked premise, NOT a wall)

The decomposition of the full matter-mass ↔ cosmological-dof-count bridge is:

> matter-mass ↔ Planck (the **gravity/`+1` sector** running distance — OPEN)
>   + Planck ↔ d_now (the **epoch** — the one legitimate Move-4 calibration, "where Something is now")

- The **gauge-sector** offsets (EW ↔ confinement ↔ unification) are forced running distances, given the
  boundary couplings (here + `ConfinementScaleFromRunning` + `GaugeUnificationFromForcedSlopes`).
- The **matter-mass ↔ Planck** offset is the running distance into the **gravity sector** (the `+1` /
  Pisot-anomaly sector, the program's least-developed). This is a *distinct derivation* — extend the running to
  the gravity coupling — not a restatement of the conclusion (so not Trap A) and not a wall (the route is the
  gravity running). It is forced in principle (dimensionless, Move 4); deriving it is open.
- The **d_now** offset is the present epoch — the one legitimate calibration a timeless Nothing cannot fix
  (Move 4), not a derivation gap.

So the scale-bridge = forced running distances (gauge sector, shipped) + the gravity-sector running (the one
open derivation) + the epoch calibration. No fine-tuning anywhere; the only underived dimensionless piece is the
gravity-sector running distance, stated natively with its route.

## REAL vs READING

REAL (0-sorry): `offset_runs_coupling` (the offset is the running distance taking `u₀→u₁`); `slope_forced`
(`cascadeSlope b₀ = b₀ logφ/π`); `scaleRatio_is_running_distance` (the ratio is `exp(systole·Δu/slope)`);
`confinement_is_running_offset` (the QCD hierarchy = the running offset, the `u₁=0` case); capstone
`scale_hierarchy_is_running_distance`.

READING (cited / named): that physical scale ratios ARE these running distances (the running = the bridge
coupling flow, `RunningFlowFromCascade` / `UnisonOneScaleFlow`); the boundary couplings are the Move-4
calibration; the matter-mass↔Planck offset's gravity-sector piece is the named OPEN derivation. No floor
extra-dimension hierarchy fix; the hierarchy "problem" is dissolved, not solved).
-/

import RET.Foundations.GroundedRoutes.Correspondences.ConfinementScaleFromRunning
import Mathlib

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.ScaleHierarchyFromRunning

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
open RET.Foundations.GroundedRoutes.Correspondences.GaugeRunningAffineFromBeta (cascadeSlope cascadeSlope_eq)
open RET.Foundations.GroundedRoutes.Correspondences.ConfinementScaleFromRunning (alphaInvAt confinementDepth)

/-! ## §1 — an inter-scale offset is the running distance `Δ(coupling)/slope` -/

/-- The depth-offset (running distance) between two scales whose forced-`b₀` coupling reads `u₀` and `u₁`:
`Δs = (u₁ − u₀)/cascadeSlope(b₀)`. -/
noncomputable def scaleOffset (u0 u1 : ℝ) (b0 : ℚ) : ℝ := (u1 - u0) / cascadeSlope b0

/-- **REAL — the offset IS the running distance.** Running `αInv` from `u₀` by `scaleOffset u₀ u₁ b₀` lands
exactly at `u₁`: the depth between two scales is the distance the coupling runs between them. -/
theorem offset_runs_coupling (u0 u1 s0 : ℝ) (b0 : ℚ) (hb : cascadeSlope b0 ≠ 0) :
    alphaInvAt u0 s0 b0 (s0 + scaleOffset u0 u1 b0) = u1 := by
  unfold alphaInvAt scaleOffset
  rw [show s0 + (u1 - u0) / cascadeSlope b0 - s0 = (u1 - u0) / cascadeSlope b0 by ring,
    mul_div_cancel₀ _ hb]
  ring

/-- **REAL — the running slope is forced: `cascadeSlope b₀ = b₀·(log φ)/π`** (the forced `b₀`, the systole). -/
theorem slope_forced (b0 : ℚ) : cascadeSlope b0 = (b0 : ℝ) * Real.log phi / Real.pi := cascadeSlope_eq b0

/-- **REAL — the scale RATIO is the running distance, forced given the boundary couplings.**
`scaleAddress(scaleOffset) = exp(systole·(u₁−u₀)/cascadeSlope b₀)` — a forced function of `(u₀, u₁, b₀)`; a
large ratio is a forced running distance, not a tuned input. -/
theorem scaleRatio_is_running_distance (u0 u1 : ℝ) (b0 : ℚ) :
    scaleAddress (scaleOffset u0 u1 b0) = Real.exp (systole * ((u1 - u0) / cascadeSlope b0)) := rfl

/-! ## §2 — the QCD/confinement hierarchy is the special case `u₁ = 0` -/

/-- **REAL — the confinement hierarchy is the running offset to `αInv = 0`.** `scaleOffset u₀ 0 b₀ =
confinementDepth − s₀`: the glueball/`Λ_QCD` scale below the reference is exactly the running distance to the
Landau pole — the shipped `ConfinementScaleFromRunning`, recognized as one instance of the dissolved hierarchy. -/
theorem confinement_is_running_offset (u0 s0 : ℝ) (b0 : ℚ) :
    scaleOffset u0 0 b0 = confinementDepth u0 s0 b0 - s0 := by
  unfold scaleOffset confinementDepth; ring

/-! ## §3 — capstone: the scale hierarchy is a forced running distance (the problem dissolves) -/

/-- **REAL (capstone) — the scale hierarchy is a FORCED running distance, not a fine-tuning.** (1) the offset
between two scales is the running distance `(u₁−u₀)/cascadeSlope b₀` (`offset_runs_coupling`); (2) the slope is
forced `b₀·logφ/π` (`slope_forced`); (3) the scale ratio is `exp(systole·Δu/slope)`, forced given the boundary
couplings; (4) the QCD/confinement hierarchy is the special case `u₁ = 0` (`confinement_is_running_offset`). So
a large scale ratio is a forced running distance over a forced slope from one boundary coupling — the hierarchy
*problem* dissolves (like `Λ = K/N`), no fine-tuning. The remaining underived piece is the matter-mass↔Planck
gravity-sector running (open); `d_now` is the epoch calibration. -/
theorem scale_hierarchy_is_running_distance (u0 u1 s0 : ℝ) (b0 : ℚ) (hb : cascadeSlope b0 ≠ 0) :
    alphaInvAt u0 s0 b0 (s0 + scaleOffset u0 u1 b0) = u1 ∧
    cascadeSlope b0 = (b0 : ℝ) * Real.log phi / Real.pi ∧
    scaleAddress (scaleOffset u0 u1 b0) = Real.exp (systole * ((u1 - u0) / cascadeSlope b0)) ∧
    scaleOffset u0 0 b0 = confinementDepth u0 s0 b0 - s0 :=
  ⟨offset_runs_coupling u0 u1 s0 b0 hb, slope_forced b0,
   scaleRatio_is_running_distance u0 u1 b0, confinement_is_running_offset u0 s0 b0⟩

/-! ## R-α verification

1. **REAL (0-sorry).** `offset_runs_coupling` (the offset is the running distance `u₀→u₁`); `slope_forced`
   (`cascadeSlope b₀ = b₀ logφ/π`); `scaleRatio_is_running_distance` (the ratio = `exp(systole·Δu/slope)`);
   `confinement_is_running_offset` (the QCD hierarchy = the `u₁=0` running offset); capstone
   `scale_hierarchy_is_running_distance`. The inter-scale offset is a forced running distance.

2. **READING (cited / named open).** That physical scale ratios ARE these running distances (the running = the
   null/bridge coupling flow); the boundary couplings are the one Move-4 calibration; the matter-mass↔Planck
   offset's gravity-sector (`+1`) running is the named OPEN derivation (route: extend the running to the gravity
   coupling); `d_now` is the epoch calibration. The hierarchy *problem* is dissolved, not solved — no
   fine-tuning, no SUSY/extra-dimension import.

3. **Scope.** 0-sorry; 0-new-axiom; no `native_decide`; no classical import.
-/

#print axioms offset_runs_coupling
#print axioms confinement_is_running_offset
#print axioms scale_hierarchy_is_running_distance

end RET.Foundations.GroundedRoutes.Correspondences.ScaleHierarchyFromRunning
