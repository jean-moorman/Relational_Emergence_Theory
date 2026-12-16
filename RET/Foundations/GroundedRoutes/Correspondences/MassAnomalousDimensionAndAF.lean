/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# MassAnomalousDimensionAndAF — the mass anomalous-dimension twin of `b₀`, and asymptotic freedom as the
  sign of the forced gauge slope.

`GaugeRunningAffineFromBeta` wired the gauge coupling's running (the marginal regime, `αInv` affine) to the
forced 1-loop `b₀ = (7, 19/6, −41/6)`. This module supplies the two companions the native running unlocks:

1. **The mass anomalous-dimension twin.** The mass running (the hyperbolic regime, `RunningFlowFromCascade.runFlow`)
   has rate the anomalous dimension `γ_m`, whose 1-loop coefficient is `γ₀ = 6 C_F`. Here `C_F = (N²−1)/(2N)`
   is the SU(N) fundamental quadratic Casimir; for the forced color `N = 3` (SU(3) = the octonion/Sylow-3
   level, the same `N` behind `C₂ = 3` in `ChiralB0FromForcedReps`), `C_F = 4/3` and `γ₀ = 6·(4/3) = 8`. As
   with `b₀`, the GROUP THEORY is forced (the Casimir) and the universal 1-loop factor (`6`, like `b₀`'s
   `11/3, 2/3`) is the standard loop structure — `γ₀` is scheme-independent, not a unit.

2. **Asymptotic freedom = the sign of the forced slope.** `cascadeSlope b₀ = b₀·(log φ)/π` has the sign of
   `b₀` (since `(log φ)/π > 0`). So `0 < cascadeSlope b₀ ⟺ 0 < b₀` (`af_iff_b0_pos`): SU(3) (`b₀ = 7 > 0`) and
   SU(2) (`19/6 > 0`) are asymptotically free (`αInv` grows with depth ⟹ coupling weakens in the UV); U(1)_Y
   (`b₀ = −41/6 < 0`) is NOT (`u1_not_asymptotically_free`). AF is no longer an imported QCD fact — it is the
   sign of the forced 1-loop coefficient.

## The two running regimes, both forced through the systole

- **gauge (marginal):** `αInv = 1/g²` affine, slope `= b₀·(log φ)/π` — `GaugeRunningAffineFromBeta`.
- **mass (hyperbolic):** `m` flows via `runFlow m* m₀ (massCascadeRate γ₀ α) s` — a contraction toward the
  fixed-point reading, with rate `massCascadeRate γ₀ α = γ₀·(α/4π)·systole`, coefficient `γ₀ = 8` forced.

## REAL vs READING

REAL (0-sorry): `CF_eq` (`C_F = 4/3` from `N = 3`); `gamma0_eq` (`γ₀ = 6 C_F = 8`); `massCascadeRate_forced`
(the rate's coefficient is the forced `8`); `mass_runs_in_runFlow` (the mass is the `runFlow` hyperbolic
regime at this rate); `af_iff_b0_pos`; `su3_asymptotically_free`, `su2_asymptotically_free`,
`u1_not_asymptotically_free` (from the forced `b₀`).

READING (cited, consistent with `ChiralB0FromForcedReps`): that `N = 3` is the forced color (SU(3) =
octonion/Sylow-3); that the universal 1-loop factor `6` (and the `α/4π` normalization) is the standard loop
structure (the group theory `C_F` is forced); that the mass running is the `runFlow` hyperbolic regime. The
coupling `α` is the dynamical/scale input; the offset (`Λ`) remains the one scheme/unit calibration. No floor
-/

import RET.Foundations.GroundedRoutes.Correspondences.GaugeRunningAffineFromBeta
import RET.Foundations.GroundedRoutes.Correspondences.RunningFlowFromCascade
import Mathlib

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.MassAnomalousDimensionAndAF

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
open RET.Foundations.GroundedRoutes.Correspondences.GaugeRunningAffineFromBeta
open RET.Convergence.ChiralB0FromForcedReps

/-! ## §1 — the fundamental color Casimir `C_F = 4/3`, forced from `N = 3` -/

/-- The forced color count: SU(3) (the octonion / Sylow-3 level), the same `N` behind `C₂ = 3`. -/
def Ncolor : ℚ := 3

/-- The SU(N) fundamental quadratic Casimir `C_F = (N²−1)/(2N)`. -/
def CF : ℚ := (Ncolor ^ 2 - 1) / (2 * Ncolor)

/-- **REAL — `C_F = 4/3`** (the SU(3) fundamental Casimir, from the forced `N = 3`). -/
theorem CF_eq : CF = 4 / 3 := by unfold CF Ncolor; norm_num

/-! ## §2 — the mass anomalous-dimension coefficient `γ₀ = 6 C_F = 8` (the twin of `b₀`) -/

/-- The 1-loop mass anomalous-dimension coefficient `γ₀ = 6 C_F` (the `6` the universal loop factor, as
`b₀` uses `11/3, 2/3`). -/
def gamma0 : ℚ := 6 * CF

/-- **REAL — `γ₀ = 8`** (forced: `6·(4/3)`). The mass-sector twin of `b₀`, scheme-independent group theory. -/
theorem gamma0_eq : gamma0 = 8 := by unfold gamma0; rw [CF_eq]; norm_num

/-! ## §3 — the mass running rate through the systole, wired to `runFlow` -/

/-- The mass running rate in cascade depth: `γ₀·(α/4π)·systole` (the anomalous dimension `γ_m = γ₀·α/4π`
times the systole map). The coefficient `γ₀` is forced; the coupling `α` is the dynamical input. -/
noncomputable def massCascadeRate (g0 : ℚ) (alpha : ℝ) : ℝ :=
  (g0 : ℝ) * alpha / (4 * Real.pi) * systole

/-- **REAL — the mass rate's coefficient is the forced `γ₀ = 8`.** `massCascadeRate γ₀ α = 8·(α/4π)·systole`. -/
theorem massCascadeRate_forced (alpha : ℝ) :
    massCascadeRate gamma0 alpha = 8 * alpha / (4 * Real.pi) * systole := by
  unfold massCascadeRate; rw [gamma0_eq]; push_cast; ring

/-- **REAL — the mass runs in the `runFlow` (hyperbolic) regime at the forced rate.** The mass is the
fixed-point reading `m*` plus a displacement contracting at `massCascadeRate γ₀ α` — the mass-sector
counterpart of the gauge affine flow, with the rate's coefficient `γ₀` forced. -/
theorem mass_runs_in_runFlow (mstar m0 alpha s : ℝ) :
    RunningFlowFromCascade.runFlow mstar m0 (massCascadeRate gamma0 alpha) s
      = mstar + (m0 - mstar) * Real.exp (-(massCascadeRate gamma0 alpha * s)) :=
  rfl

/-! ## §4 — asymptotic freedom = the sign of the forced gauge slope -/

/-- **REAL — asymptotic freedom ⟺ the forced `b₀ > 0`.** `cascadeSlope b₀ = b₀·(log φ)/π` has the sign of
`b₀`, so the coupling weakens in the UV (`αInv` grows with depth) exactly when `b₀ > 0`. -/
theorem af_iff_b0_pos (b0 : ℚ) : 0 < cascadeSlope b0 ↔ 0 < b0 := by
  rw [cascadeSlope_eq, mul_div_assoc]
  have hd : (0 : ℝ) < Real.log phi / Real.pi := by
    have h1 := Real.log_pos one_lt_phi; have h2 := Real.pi_pos; positivity
  rw [mul_pos_iff_of_pos_right hd]
  exact Rat.cast_pos

/-- **REAL — SU(3) is asymptotically free** (`b₀ = 7 > 0`, `ChiralB0FromForcedReps.b0_SU3`). -/
theorem su3_asymptotically_free : 0 < cascadeSlope b0SU3 := by
  rw [af_iff_b0_pos, b0_SU3]; norm_num

/-- **REAL — SU(2)_L is asymptotically free** (`b₀ = 19/6 > 0`). -/
theorem su2_asymptotically_free : 0 < cascadeSlope b0SU2 := by
  rw [af_iff_b0_pos, b0_SU2]; norm_num

/-- **REAL — U(1)_Y is NOT asymptotically free** (`b₀ = −41/6 < 0`; the coupling grows in the UV). -/
theorem u1_not_asymptotically_free : cascadeSlope b0U1 < 0 := by
  rw [cascadeSlope_eq, b0_U1, mul_div_assoc]
  have hd : (0 : ℝ) < Real.log phi / Real.pi := by
    have h1 := Real.log_pos one_lt_phi; have h2 := Real.pi_pos; positivity
  apply mul_neg_of_neg_of_pos _ hd
  norm_num

/-! ## §5 — assembled -/

/-- **REAL (capstone) — the mass twin and asymptotic freedom, both from forced group theory.** (1) the mass
anomalous-dimension coefficient `γ₀ = 6 C_F = 8` is forced (`C_F = 4/3` from `N = 3`), the twin of `b₀`, and
the mass runs in the `runFlow` hyperbolic regime at this forced rate; (2) asymptotic freedom is the sign of
the forced gauge slope — SU(3) and SU(2) free (`b₀ > 0`), U(1)_Y not (`b₀ < 0`). The running rates are forced
group theory in both regimes; only the offset `Λ` is the calibration. -/
theorem mass_twin_and_af :
    (CF = 4 / 3 ∧ gamma0 = 8) ∧
    (∀ alpha : ℝ, massCascadeRate gamma0 alpha = 8 * alpha / (4 * Real.pi) * systole) ∧
    (∀ b0 : ℚ, 0 < cascadeSlope b0 ↔ 0 < b0) ∧
    (0 < cascadeSlope b0SU3 ∧ 0 < cascadeSlope b0SU2 ∧ cascadeSlope b0U1 < 0) :=
  ⟨⟨CF_eq, gamma0_eq⟩, massCascadeRate_forced, af_iff_b0_pos,
   ⟨su3_asymptotically_free, su2_asymptotically_free, u1_not_asymptotically_free⟩⟩

#print axioms CF_eq
#print axioms gamma0_eq
#print axioms massCascadeRate_forced
#print axioms af_iff_b0_pos
#print axioms su3_asymptotically_free
#print axioms mass_twin_and_af

end RET.Foundations.GroundedRoutes.Correspondences.MassAnomalousDimensionAndAF
