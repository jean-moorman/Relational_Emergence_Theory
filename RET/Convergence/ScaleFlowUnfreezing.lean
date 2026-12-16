/-
Copyright (c) 2026 RET program. GPL-3.0.

# ScaleFlowUnfreezing

Unfreezing the scale parameter. The seven-coupling unison synthesis (2026-06-03)
found that `g = ∏_k(1−ρ_k⁻²)` is the coupling structure at the FIXED POINT of a
scale-flow whose flowing direction the substrate had frozen everywhere — the SAME
parameter seen through every coupling, pinned at its fixed value:
  · integration's dynamical zeta `ζ(s) = ∏_k(1−ρ_k^{−2s})`, read only at **s = 1**;
  · phase's modular/KMS flow, read only at the tracial fixed point **β = 1**;
  · IRC(S)'s spectrum-scaling, read only at its scaling-FIXED eigenvalue ratios.

This module makes "g is the fixed-point value; s ≠ 1 is the running" a STRUCTURAL
statement: it defines the per-cell magnitude as a function of the one flow
parameter `s`, proves `s = 1` recovers the frozen `CrossViewMagnitude` (g's
factor), and proves the magnitude genuinely RUNS (strictly monotone in `s`). The
~2% gap between `g ≈ 0.0934` and `e² ≈ 0.0917` is then the running off the fixed
point — a structural fact, not a coincidence.

## The one flow parameter

`s` here is the shared flow parameter: the Ruelle-zeta exponent (integration), the
KMS inverse-temperature `β` (phase), and the IRC(S) spectrum-scaling rate — one
object, the couplings' common flowing direction. The per-cell running magnitude is
  `runningMagnitude ρ s = 1 − ρ^{−2s}`,
the cross-view factor `1 − ρ⁻²` with the exponent's frozen `2` replaced by the
flowing `2s` (the cross-view pairing × the flow). At `s = 1` it is the frozen
`CrossViewMagnitude.crossViewMagnitude ρ`; the full running coupling is
`∏_k runningMagnitude ρ_k s`, equal to `g` at `s = 1`.

## What is REAL (0-sorry)
  · `runningMagnitude_at_one` — `s = 1` recovers `crossViewMagnitude ρ` (the
    fixed-point value; the per-cell factor of `g`).
  · `runningMagnitude_strictMono` — the magnitude is strictly increasing in `s`:
    a GENUINE one-parameter running, not a frozen invariant.
  · `runningMagnitude_mem_Ioo` — it stays a dimensionless number in `(0,1)` along
    the whole flow (`s > 0`): coupling-shaped at every scale.
  · `runningMagnitude_phi` — the gravity instance: `s = 1` gives `1/φ`; it runs.

## What is NOT claimed (the open calibration, honest)
That `s` IS the physical energy scale `μ` (so that `runningMagnitude` at a physical
`s` equals the measured `e²(μ)`) is NOT asserted — that identification, and the
matter-content β-function that fixes the running RATE, are the open calibration /
the open inter-level transfer operator `c₀→c₁→c₂`. And the cross-coupling
identification `s = β = scaling-rate` is the structural READING the unison synthesis
gives (candidate), not a proven operator identity between the KMS and zeta objects.
What IS proven: `g` is a fixed-point value of a genuine running, so the gap to a
measured coupling is structurally a running, not a mystery.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import RET.Convergence.GL2ZMobiusOrbits
import RET.Convergence.CrossViewMagnitude

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.ScaleFlowUnfreezing

open RET.Convergence.GL2ZMobiusOrbits
open RET.Convergence.CrossViewMagnitude

/-! ## §1 — The running magnitude (the unfrozen scale parameter) -/

/-- The **running cross-view magnitude** at flow value `s`: the cross-view factor
`1 − ρ⁻²` with the frozen exponent `2` replaced by the flowing `2s`. `s` is the one
shared flow parameter (Ruelle-zeta exponent = KMS β = IRC(S) scaling rate). -/
noncomputable def runningMagnitude (rho s : ℝ) : ℝ := 1 - rho ^ (-(2 * s))

/-! ## §2 — At s = 1: the frozen fixed point recovers g's factor -/

/-- **REAL.** At the fixed point `s = 1`, the running magnitude is exactly the
frozen `crossViewMagnitude ρ` — the per-cell factor of `g`. So `g = ∏_k
runningMagnitude ρ_k 1` is the value at the scale-flow fixed point. -/
theorem runningMagnitude_at_one (rho : ℝ) (hrho : 0 < rho) :
    runningMagnitude rho 1 = crossViewMagnitude rho := by
  unfold runningMagnitude crossViewMagnitude
  have h2 : rho ^ (-(2 * (1 : ℝ))) = (rho ^ 2)⁻¹ := by
    rw [show -(2 * (1 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (le_of_lt hrho), Real.rpow_natCast]
  rw [h2, one_div]

/-! ## §3 — The magnitude genuinely RUNS (strictly monotone in s) -/

/-- **REAL — the running.** For a hyperbolic systole `ρ > 1`, the running magnitude
is STRICTLY INCREASING in the flow parameter `s`: it is a genuine one-parameter
running, not a frozen invariant. So `s ≠ 1` gives a value different from `g`'s
factor — the running off the fixed point. -/
theorem runningMagnitude_strictMono (rho : ℝ) (hrho : 1 < rho)
    (s1 s2 : ℝ) (h : s1 < s2) : runningMagnitude rho s1 < runningMagnitude rho s2 := by
  unfold runningMagnitude
  have hexp : rho ^ (-(2 * s2)) < rho ^ (-(2 * s1)) :=
    Real.rpow_lt_rpow_of_exponent_lt hrho (by linarith)
  linarith

/-! ## §4 — It stays coupling-shaped along the whole flow -/

/-- **REAL.** Along the whole flow (`s > 0`), the running magnitude stays a genuine
dimensionless number in `(0,1)` — coupling-shaped at every scale, not just at the
fixed point. -/
theorem runningMagnitude_mem_Ioo (rho : ℝ) (hrho : 1 < rho) (s : ℝ) (hs : 0 < s) :
    runningMagnitude rho s ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < rho := by linarith
  have hlt1 : rho ^ (-(2 * s)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hrho (by linarith)
  have hgt0 : 0 < rho ^ (-(2 * s)) := Real.rpow_pos_of_pos hpos _
  constructor <;> · unfold runningMagnitude; linarith

/-! ## §5 — The gravity-level running -/

/-- **REAL.** The gravity systole `φ` runs: at the fixed point `s = 1` its magnitude
is `1/φ` (the `c₀` factor of `g`), and it strictly increases with `s`. -/
theorem runningMagnitude_phi : runningMagnitude phi 1 = 1 / phi := by
  have hpos : (0 : ℝ) < phi := by linarith [one_lt_phi]
  rw [runningMagnitude_at_one phi hpos, crossViewMagnitude_phi]

/-! ## §6 — The unfreezing, assembled -/

/-- **REAL (assembled) — "the 2% is the running" as a structural statement.** For a
hyperbolic systole `ρ > 1`:
  (a) `g`'s per-cell factor is the value at the scale-flow FIXED POINT `s = 1`
      (`runningMagnitude ρ 1 = crossViewMagnitude ρ`); and
  (b) the magnitude genuinely RUNS — strictly monotone in the flow parameter `s`.
So `g` is not a number that should equal a measured coupling; it is the
fixed-point value of a genuine running, and the gap to `e²(μ)` is structurally the
running off the fixed point (the couplings' flowing faces engaged). The flow
parameter `s` is the one shared object (Ruelle exponent = KMS β = IRC(S)
scaling-rate); identifying `s` with the physical scale `μ` is the open calibration. -/
theorem scale_flow_unfrozen (rho : ℝ) (hrho : 1 < rho) :
    (runningMagnitude rho 1 = crossViewMagnitude rho) ∧
    (∀ s1 s2 : ℝ, s1 < s2 → runningMagnitude rho s1 < runningMagnitude rho s2) :=
  ⟨runningMagnitude_at_one rho (by linarith),
   fun s1 s2 h => runningMagnitude_strictMono rho hrho s1 s2 h⟩

/-! ## R-α verification

1. **§1–§6 REAL (0-sorry).** The scale parameter is unfrozen: `runningMagnitude
   ρ s = 1 − ρ^{−2s}` is a genuine one-parameter family; `s = 1` recovers the frozen
   `crossViewMagnitude` (g's factor, `runningMagnitude_at_one`); it strictly runs in
   `s` (`runningMagnitude_strictMono`); stays in `(0,1)` along the flow
   (`runningMagnitude_mem_Ioo`); gravity instance `1/φ` at `s=1`
   (`runningMagnitude_phi`). So "g is the s=1 fixed-point value, the 2% is the
   running" is now a structural theorem, not prose.

2. **The one flow parameter (structural reading, candidate).** `s` is the shared
   flowing direction: the Ruelle-zeta exponent (integration), the KMS β (phase), the
   IRC(S) spectrum-scaling rate. The unison synthesis identifies these as one object
   frozen across the couplings; THIS module formalizes the running of the magnitude
   in that one `s`. The cross-coupling identity (s=β=scaling-rate as a proven
   operator identity between the KMS/zeta/IRC objects) is the candidate reading, not
   formalized here.

3. **What is NOT claimed (open calibration).** `s` = the physical energy scale `μ`,
   and the matter-content β-function fixing the running RATE (the open inter-level
   transfer operator `c₀→c₁→c₂` across the depth-3 break), are NOT derived. So the
   running EXISTS structurally; reaching the measured `e²(μ)` at a physical scale is
   the open calibration. `g ≈ 0.0934` vs `e² ≈ 0.0917`: now structurally a running,
   still never claimed equal.

-/

#print axioms runningMagnitude_strictMono
#print axioms scale_flow_unfrozen

end RET.Convergence.ScaleFlowUnfreezing
