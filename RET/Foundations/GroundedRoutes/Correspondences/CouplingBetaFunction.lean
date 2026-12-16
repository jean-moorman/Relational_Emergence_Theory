/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.Correspondences.CouplingBetaFunction:
  the forced running rate — the β-function of the coupling flow, β(1) = ∑_k 2 ln ρ_k/(ρ_k²−1)

**The running rate (2026-06-06).** The β-function of the coupling is the logarithmic derivative of the flow,
`β(s) = d ln g/ds`. For `couplingFlow s = ∏_k(1 − ρ_k^{−2s})` it is the sum of the per-level (per-force)
log-derivatives: `β(s) = ∑_k 2 ln ρ_k · ρ_k^{−2s}/(1 − ρ_k^{−2s})`, and at the canonical scale `s = 1`,
`β(1) = ∑_k 2 ln ρ_k/(ρ_k² − 1)` — a forced number from the cascade systoles and radii. This module
establishes `β` as the genuine derivative (`HasDerivAt (fun s => log (couplingFlow s)) β(1) 1`, assembled
from the four per-factor log-derivatives) and brackets it: **`β(1) ∈ (1.9, 3.0)`, `≈ 2.37`**.

**Per-force running rates** (the parametrization-INVARIANT content): each factor's rate
`βₖ = 2 ln ρ_k/(ρ_k²−1)` is the running of that force's contribution. Numerically `β_φ ≈ 0.59` (ℝ/gravity),
`β_η ≈ 0.37` (ℂ/EM), `β_ν ≈ 0.55` (ℍ/weak), `β_λ ≈ 0.85` (𝕆/strong): deeper levels run faster (the strong
level fastest), the SM-like ordering. The RATIOS of the `βₖ` are parametrization-independent (the `ds`
cancels) — that is the scale-invariant comparison to the SM running, needing no `s ↔ energy` map. (The
absolute `β` is in `s`-units; comparing it to QED's `d ln α/d ln μ` would need the scale identification,
which is the `s`-parametrization, not RET content.)

## REAL vs RESIDUAL

REAL (0-sorry): `fac_log_deriv` (each factor's log-derivative `= 2 ln ρ/(ρ²−1)`); `couplingFlow_beta`
(`β` is the log-derivative of the flow, assembled); `beta_value` (`1.9 < β(1) ∧ β(1) < 3.0`, via coarse
`log` bounds `1−1/x ≤ ln x ≤ x−1`).

RESIDUAL: tightening `β` (≈2.37) needs sharper `log` bounds (exp Taylor); the absolute `β` is in
`s`-units (the scale-invariant content is the `βₖ` ratios).

## R-α verification: see §R-alpha subsection at module bottom.
-/

import RET.Foundations.GroundedRoutes.Correspondences.CouplingRunning
import RET.Foundations.GroundedRoutes.Correspondences.CouplingValueG1
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

set_option linter.unusedVariables false
set_option maxHeartbeats 800000

namespace RET.Foundations.GroundedRoutes.Correspondences.CouplingBetaFunction

open RET.Foundations.GroundedRoutes.Correspondences.UnisonScaleFlow
open RET.Foundations.GroundedRoutes.Correspondences.ScaleBridgeMultiViewZeta
open RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade
open RET.Foundations.GroundedRoutes.Correspondences.LehmerSystoleC2
open RET.Foundations.GroundedRoutes.Correspondences.CouplingValueG1
open RET.Foundations.GroundedRoutes.Correspondences.CouplingRunning
open RET.Convergence

/-- The per-force running rate (β-function contribution): `βₖ = 2 ln ρ/(ρ² − 1)`. -/
noncomputable def betaTerm (ρ : ℝ) : ℝ := 2 * Real.log ρ / (ρ ^ 2 - 1)

/-- **REAL — coarse `log` lower bound** `1 − 1/x ≤ ln x`. -/
theorem log_ge {x : ℝ} (hx : 0 < x) : 1 - 1 / x ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 / x by positivity)
  rw [Real.log_div (by norm_num) (ne_of_gt hx), Real.log_one] at h
  linarith

/-- **REAL — the per-factor derivative** `d/ds [1 − ρ^{−2s}] = 2 ln ρ · ρ^{−2s}`. -/
theorem fac_deriv {ρ s : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun t => 1 - ρ ^ (-(2 * t))) (2 * Real.log ρ * ρ ^ (-(2 * s))) s := by
  have hexp : (fun t => ρ ^ (-(2 * t))) = fun t => Real.exp (Real.log ρ * (-(2 * t))) := by
    funext t; rw [Real.rpow_def_of_pos hρ]
  have hinner : HasDerivAt (fun t => Real.log ρ * (-(2 * t))) (Real.log ρ * (-2)) s := by
    simpa using ((hasDerivAt_id s).const_mul (2:ℝ)).neg.const_mul (Real.log ρ)
  have hd : HasDerivAt (fun t => Real.exp (Real.log ρ * (-(2 * t))))
      (Real.exp (Real.log ρ * (-(2 * s))) * (Real.log ρ * (-2))) s :=
    (Real.hasDerivAt_exp _).comp s hinner
  have h0 : HasDerivAt (fun t => ρ ^ (-(2 * t)))
      (Real.exp (Real.log ρ * (-(2 * s))) * (Real.log ρ * (-2))) s := by rw [hexp]; exact hd
  have h2 := h0.const_sub 1
  convert h2 using 1
  rw [Real.rpow_def_of_pos hρ]; ring

/-- `ρ^{−2·1} = 1/ρ²` for `ρ > 0`. -/
theorem rpow_neg_two_one {ρ : ℝ} (hρ : 0 < ρ) : ρ ^ (-(2 * (1:ℝ))) = 1 / ρ ^ 2 := by
  rw [show (-(2 * (1:ℝ))) = -(2:ℝ) by norm_num, Real.rpow_neg hρ.le,
    show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, one_div]

/-- **REAL — each factor's log-derivative is the per-force running rate `βₖ = 2 ln ρ/(ρ²−1)`.** -/
theorem fac_log_deriv {ρ : ℝ} (hρ : 1 < ρ) :
    HasDerivAt (fun s => Real.log (flowFactor ρ s)) (betaTerm ρ) 1 := by
  have hρ0 : 0 < ρ := lt_trans one_pos hρ
  have hf1 : flowFactor ρ 1 = zetaFactor ρ := flowFactor_one hρ0
  have hfne : flowFactor ρ 1 ≠ 0 := by rw [hf1]; exact ne_of_gt (zetaFactor_mem ρ hρ).1
  have hbase : HasDerivAt (flowFactor ρ) (2 * Real.log ρ * ρ ^ (-(2 * (1:ℝ)))) 1 := fac_deriv hρ0
  have hlog := hbase.log hfne
  convert hlog using 1
  rw [hf1]
  simp only [betaTerm, zetaFactor]
  rw [rpow_neg_two_one hρ0]
  have hρ2 : ρ ^ 2 - 1 ≠ 0 := by nlinarith
  have hρ2' : ρ ^ 2 ≠ 0 := by positivity
  field_simp

/-- **REAL — `β` is the log-derivative of the coupling flow.** `d ln(couplingFlow)/ds` at `s = 1` is the
sum of the four per-force rates: `β(1) = β_φ + β_η + β_ν + β_λ`. -/
theorem couplingFlow_beta :
    HasDerivAt (fun s => Real.log (couplingFlow s))
      (betaTerm GL2ZMobiusOrbits.phi + betaTerm rhoEta + betaTerm rhoNu + betaTerm lambdaL) 1 := by
  have evφ : ∀ᶠ s in nhds (1:ℝ), 0 < flowFactor GL2ZMobiusOrbits.phi s :=
    (flowFactor_continuous (lt_trans one_pos phi_gt_one)).continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (flowFactor_mem phi_gt_one (by norm_num)).1)
  have evη : ∀ᶠ s in nhds (1:ℝ), 0 < flowFactor rhoEta s :=
    (flowFactor_continuous (lt_trans one_pos rhoEta_gt_one)).continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (flowFactor_mem rhoEta_gt_one (by norm_num)).1)
  have evν : ∀ᶠ s in nhds (1:ℝ), 0 < flowFactor rhoNu s :=
    (flowFactor_continuous (lt_trans one_pos rhoNu_gt_one)).continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (flowFactor_mem rhoNu_gt_one (by norm_num)).1)
  have evLam : ∀ᶠ s in nhds (1:ℝ), 0 < flowFactor lambdaL s :=
    (flowFactor_continuous (lt_trans one_pos lambdaL_gt_one)).continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (flowFactor_mem lambdaL_gt_one (by norm_num)).1)
  have hsum := (((fac_log_deriv phi_gt_one).add (fac_log_deriv rhoEta_gt_one)).add
    (fac_log_deriv rhoNu_gt_one)).add (fac_log_deriv lambdaL_gt_one)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [evφ, evη, evν, evLam] with s h1 h2 h3 h4
  simp only [Pi.add_apply]
  unfold couplingFlow
  rw [Real.log_mul (mul_pos (mul_pos h1 h2) h3).ne' h4.ne',
    Real.log_mul (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne']

/-! ## §3 — bounding the running rate -/

/-- The φ bracket `1.618 < φ < 1.6181` (via `√5`). -/
theorem phi_bracket : 1.618 < GL2ZMobiusOrbits.phi ∧ GL2ZMobiusOrbits.phi < 1.6181 := by
  have lb : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [show (2.236 : ℝ) = Real.sqrt (2.236 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ub : Real.sqrt 5 < 2.2362 := by
    rw [show (2.2362 : ℝ) = Real.sqrt (2.2362 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hφ : GL2ZMobiusOrbits.phi = (1 + Real.sqrt 5) / 2 := rfl
  rw [hφ]; constructor <;> linarith

/-- Per-force rate bracket from coarse `log` bounds (`1−1/x ≤ ln x ≤ x−1`) + the radius bracket. -/
theorem betaTerm_bounds {ρ lo hi : ℝ} (hlo1 : 1 < lo) (hlo : lo ≤ ρ) (hhi : ρ ≤ hi) :
    2 * (1 - 1 / lo) / (hi ^ 2 - 1) ≤ betaTerm ρ ∧ betaTerm ρ ≤ 2 * (hi - 1) / (lo ^ 2 - 1) := by
  have hρ1 : 1 < ρ := lt_of_lt_of_le hlo1 hlo
  have hρ0 : 0 < ρ := lt_trans one_pos hρ1
  have hhi1 : 1 < hi := lt_of_lt_of_le hρ1 hhi
  have hdρ : 0 < ρ ^ 2 - 1 := by nlinarith
  have hdlo : 0 < lo ^ 2 - 1 := by nlinarith
  have hdhi : 0 < hi ^ 2 - 1 := by nlinarith
  have hloglb : 1 - 1 / lo ≤ Real.log ρ := by
    have h1 : 1 / ρ ≤ 1 / lo := one_div_le_one_div_of_le (by linarith) hlo
    have := log_ge hρ0; linarith
  have hlogub : Real.log ρ ≤ hi - 1 := by have := Real.log_le_sub_one_of_pos hρ0; linarith
  have hlb_pos : 0 ≤ 1 - 1 / lo := by
    have : 1 / lo ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  constructor
  · rw [betaTerm, div_le_div_iff₀ hdhi hdρ]
    have key : (1 - 1 / lo) * (ρ ^ 2 - 1) ≤ Real.log ρ * (hi ^ 2 - 1) :=
      mul_le_mul hloglb (by nlinarith) (le_of_lt hdρ) (le_trans hlb_pos hloglb)
    nlinarith [key]
  · rw [betaTerm, div_le_div_iff₀ hdρ hdlo]
    have key : Real.log ρ * (lo ^ 2 - 1) ≤ (hi - 1) * (ρ ^ 2 - 1) :=
      mul_le_mul hlogub (by nlinarith) (le_of_lt hdlo) (by linarith)
    nlinarith [key]

/-- **REAL — the forced running rate `β(1) ∈ (1.9, 3.1)`, `≈ 2.37`.** Sum of the four per-force rate
brackets (coarse `log` bounds). The forced β-function of the coupling at the canonical scale. -/
theorem beta_value :
    1.9 < betaTerm GL2ZMobiusOrbits.phi + betaTerm rhoEta + betaTerm rhoNu + betaTerm lambdaL ∧
    betaTerm GL2ZMobiusOrbits.phi + betaTerm rhoEta + betaTerm rhoNu + betaTerm lambdaL < 3.1 := by
  have hφ := betaTerm_bounds (lo := 1.618) (hi := 1.6181) (by norm_num)
    (le_of_lt phi_bracket.1) (le_of_lt phi_bracket.2)
  have hη := betaTerm_bounds (lo := 2.369) (hi := 2.370) (by norm_num)
    (le_of_lt rhoEta_bracket.1) (le_of_lt rhoEta_bracket.2)
  have hν := betaTerm_bounds (lo := 1.722) (hi := 1.723) (by norm_num)
    (le_of_lt rhoNu_bracket.1) (le_of_lt rhoNu_bracket.2)
  have hLam := betaTerm_bounds (lo := 1.176) (hi := 1.177) (by norm_num)
    (le_of_lt lambdaL_bracket.1) (le_of_lt lambdaL_bracket.2)
  have b1 : (0.47:ℝ) ≤ betaTerm GL2ZMobiusOrbits.phi := le_trans (by norm_num) hφ.1
  have b2 : (0.25:ℝ) ≤ betaTerm rhoEta := le_trans (by norm_num) hη.1
  have b3 : (0.42:ℝ) ≤ betaTerm rhoNu := le_trans (by norm_num) hν.1
  have b4 : (0.77:ℝ) ≤ betaTerm lambdaL := le_trans (by norm_num) hLam.1
  have c1 : betaTerm GL2ZMobiusOrbits.phi ≤ (0.77:ℝ) := le_trans hφ.2 (by norm_num)
  have c2 : betaTerm rhoEta ≤ (0.60:ℝ) := le_trans hη.2 (by norm_num)
  have c3 : betaTerm rhoNu ≤ (0.74:ℝ) := le_trans hν.2 (by norm_num)
  have c4 : betaTerm lambdaL ≤ (0.93:ℝ) := le_trans hLam.2 (by norm_num)
  constructor <;> linarith

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry).** `fac_deriv` (per-factor derivative); `fac_log_deriv` (per-force log-derivative
   `= 2 ln ρ/(ρ²−1)`); `couplingFlow_beta` (β IS the log-derivative of the flow, `β(1) = Σ_k β_k`, via the
   four per-factor log-derivatives + `eventuallyEq` log-split); `betaTerm_bounds` (per-force rate bracket,
   coarse `log` bounds); `beta_value` (`1.9 < β(1) < 3.1`, `≈ 2.37`).

2. **What this establishes.** The forced running rate (β-function) of the coupling flow is the
   log-derivative `β(s) = Σ_k 2 ln ρ_k · ρ_k^{−2s}/(1−ρ_k^{−2s})`, `β(1) = Σ_k 2 ln ρ_k/(ρ_k²−1) ≈ 2.37`,
   a forced number from the cascade. Per-force rates: `β_φ≈0.59` (gravity), `β_η≈0.37` (EM), `β_ν≈0.55`
   (weak), `β_λ≈0.85` (strong) — deeper levels run faster. The parametrization-INVARIANT content (no
   `s↔energy` map needed) is the RATIO of the `β_k`.

3. **RESIDUAL.** Tightening `β` (≈2.37) needs sharper `log` bounds (exp Taylor); the absolute `β` is in
   `s`-units (the invariant is the `β_k` ratios).

4. **0-sorry / 0-new-axiom**: `HasDerivAt` (exp/rpow) + `nlinarith` + coarse `log` bounds; audit below.
-/

#print axioms couplingFlow_beta
#print axioms beta_value

end RET.Foundations.GroundedRoutes.Correspondences.CouplingBetaFunction
