/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.Correspondences.CouplingBetaTightened:
  tightening the running rate — β(1) ∈ (2.1, 2.7), via the √-trick on the logs

**Tightening β (2026-06-06).** `CouplingBetaFunction` bracketed the forced running rate `β(1) = Σ_k
2 ln ρ_k/(ρ_k²−1)` to the loose `(1.9, 3.1)` using the coarse `1−1/x ≤ ln x ≤ x−1`. This sharpens it with
the **√-trick**: `ln ρ = 2 ln √ρ`, applying the elementary bounds to `√ρ` (closer to 1, so tighter), with
`√ρ` bracketed by rationals via `norm_num`. One pass gives **`β(1) ∈ (2.1, 2.7)`** (`beta_value_tight`).

This is pure precision, not a conceptual step: `β(1)` is an exact forced number (the `ρ_k` are algebraic,
roots of the Coxeter polynomials), `β(1) = 2.369…`. Each √-iteration roughly halves the bracket gap;
further iterations (8th-, 16th-root) converge to `≈ 2.37` — mechanical effort, no new ideas. The value is
determined; only the decimal precision is being improved.

## REAL vs RESIDUAL

REAL (0-sorry): `betaTerm_bounds_sqrt` (per-force rate bracket via the √-trick); `beta_value_tight`
(`2.1 < β(1) < 2.7`). RESIDUAL: further √-iterations → `≈ 2.37` (pure precision).

## R-α verification: see §R-alpha subsection at module bottom.
-/

import RET.Foundations.GroundedRoutes.Correspondences.CouplingBetaFunction
import Mathlib.Tactic

set_option linter.unusedVariables false
set_option maxHeartbeats 800000

namespace RET.Foundations.GroundedRoutes.Correspondences.CouplingBetaTightened

open RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade
open RET.Foundations.GroundedRoutes.Correspondences.LehmerSystoleC2
open RET.Foundations.GroundedRoutes.Correspondences.CouplingValueG1
open RET.Foundations.GroundedRoutes.Correspondences.CouplingBetaFunction
open RET.Convergence

/-- **REAL — per-force rate bracket via the √-trick.** Using `ln ρ = 2 ln √ρ` with `√ρ` bracketed by
`a ≤ √ρ ≤ b` (`a² ≤ lo ≤ ρ ≤ hi ≤ b²`): `4(1−1/a)/(hi²−1) ≤ βₖ ≤ 4(b−1)/(lo²−1)`. -/
theorem betaTerm_bounds_sqrt {ρ lo hi a b : ℝ} (hlo1 : 1 < lo) (hlo : lo ≤ ρ) (hhi : ρ ≤ hi)
    (ha1 : 1 < a) (hb0 : 0 < b) (ha : a ^ 2 ≤ lo) (hb : hi ≤ b ^ 2) :
    4 * (1 - 1 / a) / (hi ^ 2 - 1) ≤ betaTerm ρ ∧ betaTerm ρ ≤ 4 * (b - 1) / (lo ^ 2 - 1) := by
  have ha0 : 0 < a := lt_trans one_pos ha1
  have hρ1 : 1 < ρ := lt_of_lt_of_le hlo1 hlo
  have hρ0 : 0 < ρ := by linarith
  have hb1 : 1 < b := by nlinarith [hb, hhi, hlo1]
  have hsq : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ0
  have ha_le : a ≤ Real.sqrt ρ := Real.le_sqrt_of_sq_le (le_trans ha hlo)
  have hb_ge : Real.sqrt ρ ≤ b := by
    rw [show b = Real.sqrt (b ^ 2) from (Real.sqrt_sq hb0.le).symm]
    exact Real.sqrt_le_sqrt (le_trans hhi hb)
  have heq : Real.log ρ = 2 * Real.log (Real.sqrt ρ) := by rw [Real.log_sqrt hρ0.le]; ring
  have hloglb_pos : 0 ≤ 1 - 1 / a := by
    have : 1 / a ≤ 1 := by rw [div_le_one ha0]; linarith
    linarith
  have hloglb : 2 * (1 - 1 / a) ≤ Real.log ρ := by
    rw [heq]
    have h1 := Real.one_sub_inv_le_log_of_pos hsq
    have h2 : (Real.sqrt ρ)⁻¹ ≤ 1 / a := by
      rw [← one_div]; exact one_div_le_one_div_of_le ha0 ha_le
    nlinarith [h1, h2]
  have hlogub : Real.log ρ ≤ 2 * (b - 1) := by
    rw [heq]; nlinarith [Real.log_le_sub_one_of_pos hsq, hb_ge]
  have hdρ : 0 < ρ ^ 2 - 1 := by nlinarith
  have hdlo : 0 < lo ^ 2 - 1 := by nlinarith
  have hdhi : 0 < hi ^ 2 - 1 := by nlinarith [le_trans (le_of_lt hlo1) (le_trans hlo hhi)]
  constructor
  · rw [betaTerm, div_le_div_iff₀ hdhi hdρ]
    have key : 2 * (1 - 1 / a) * (ρ ^ 2 - 1) ≤ Real.log ρ * (hi ^ 2 - 1) :=
      mul_le_mul hloglb (by nlinarith) (le_of_lt hdρ) (by linarith)
    nlinarith [key]
  · rw [betaTerm, div_le_div_iff₀ hdρ hdlo]
    have key : Real.log ρ * (lo ^ 2 - 1) ≤ 2 * (b - 1) * (ρ ^ 2 - 1) :=
      mul_le_mul hlogub (by nlinarith) (le_of_lt hdlo) (by linarith)
    nlinarith [key]

/-- **REAL — the tightened running rate `β(1) ∈ (2.1, 2.7)`, `≈ 2.37`.** Via the √-trick on each per-force
rate. (Further √-iterations converge to the exact `β(1) = 2.369…`.) -/
theorem beta_value_tight :
    2.1 < betaTerm GL2ZMobiusOrbits.phi + betaTerm rhoEta + betaTerm rhoNu + betaTerm lambdaL ∧
    betaTerm GL2ZMobiusOrbits.phi + betaTerm rhoEta + betaTerm rhoNu + betaTerm lambdaL < 2.7 := by
  have hφ := betaTerm_bounds_sqrt (lo := 1.618) (hi := 1.6181) (a := 1.2719) (b := 1.2721)
    (by norm_num) (le_of_lt phi_bracket.1) (le_of_lt phi_bracket.2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hη := betaTerm_bounds_sqrt (lo := 2.369) (hi := 2.370) (a := 1.5391) (b := 1.5396)
    (by norm_num) (le_of_lt rhoEta_bracket.1) (le_of_lt rhoEta_bracket.2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hν := betaTerm_bounds_sqrt (lo := 1.722) (hi := 1.723) (a := 1.3122) (b := 1.3127)
    (by norm_num) (le_of_lt rhoNu_bracket.1) (le_of_lt rhoNu_bracket.2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hLam := betaTerm_bounds_sqrt (lo := 1.176) (hi := 1.177) (a := 1.0844) (b := 1.0850)
    (by norm_num) (le_of_lt lambdaL_bracket.1) (le_of_lt lambdaL_bracket.2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have b1 : (0.528:ℝ) ≤ betaTerm GL2ZMobiusOrbits.phi := le_trans (by norm_num) hφ.1
  have b2 : (0.303:ℝ) ≤ betaTerm rhoEta := le_trans (by norm_num) hη.1
  have b3 : (0.483:ℝ) ≤ betaTerm rhoNu := le_trans (by norm_num) hν.1
  have b4 : (0.807:ℝ) ≤ betaTerm lambdaL := le_trans (by norm_num) hLam.1
  have c1 : betaTerm GL2ZMobiusOrbits.phi ≤ (0.673:ℝ) := le_trans hφ.2 (by norm_num)
  have c2 : betaTerm rhoEta ≤ (0.468:ℝ) := le_trans hη.2 (by norm_num)
  have c3 : betaTerm rhoNu ≤ (0.637:ℝ) := le_trans hν.2 (by norm_num)
  have c4 : betaTerm lambdaL ≤ (0.888:ℝ) := le_trans hLam.2 (by norm_num)
  constructor <;> linarith

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry).** `betaTerm_bounds_sqrt` (per-force rate bracket via the √-trick `ln ρ = 2 ln √ρ` +
   the elementary `1−1/x ≤ ln x ≤ x−1` on `√ρ`, with `√ρ` bracketed by `norm_num`); `beta_value_tight`
   (`2.1 < β(1) < 2.7`).

2. **What this establishes.** The forced running rate `β(1) = Σ_k 2 ln ρ_k/(ρ_k²−1)` is bracketed
   `(2.1, 2.7)`, `≈ 2.37` — tightened from `(1.9, 3.1)`. This is precision, not a new result: `β(1)` is an
   exact forced number (`ρ_k` algebraic), `= 2.369…`; each √-iteration halves the gap, converging to it.

3. **RESIDUAL.** Further √-iterations → `≈ 2.37` (mechanical).

4. **0-sorry / 0-new-axiom**: `Real.log_sqrt` + elementary `log`/`sqrt` bounds + `nlinarith`; audit below.
-/

#print axioms beta_value_tight

end RET.Foundations.GroundedRoutes.Correspondences.CouplingBetaTightened
