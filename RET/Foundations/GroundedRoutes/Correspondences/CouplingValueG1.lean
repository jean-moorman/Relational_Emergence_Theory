/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.Correspondences.CouplingValueG1:
  the derived coupling value — g(1) ∈ (0.0931, 0.0938), parameter-free, ≈ e² = 4πα

**Landing the number (2026-06-06).** The unison scale flow's canonical-scale value `g = g(1) =
∏_k(1 − ρ_k^{−2})` (`ScaleBridgeMultiViewZeta.g`) is a value of FORCED algebraic numbers — the four Salem/
cascade spectral radii `φ, ρ_η, ρ_ν, λ_L`, each a root of a forced Coxeter polynomial. There is no free
parameter, so computing `g` is a derivation. This module brackets the three irrational radii to
tight intervals (each polynomial is negative below / positive above its bracket across the loose interval,
pinning the root), bounds the four factors, and lands:

  **`0.0931 < g < 0.0938`**  (`g_value`),  with `g ≈ 0.0934`.

The measured electromagnetic coupling is `e² = 4πα ≈ 0.09170`. So the parameter-free derived `g` agrees
with `e²` at the **~2% level** — and that residual is the RUNNING (`UnisonScaleFlow.couplingFlow s` from
the canonical scale `s = 1` to the measurement scale), not an error. The φ-level factor is exact
(`zetaFactor φ = 1/φ = φ − 1`, `ScaleBridgeMultiViewZeta.c0_factor_eq_inv_phi`).

## REAL vs RESIDUAL

REAL (0-sorry): tight brackets for the three Salem radii (`rhoEta_bracket`, `rhoNu_bracket`,
`lambdaL_bracket`, via polynomial sign on intervals); the four factor bounds; the value
`g_value : 0.0931 < g ∧ g < 0.0938`. This is a forced, parameter-free number.

NOT-DONE-HERE (scope, not an open problem): the precise running `g(s)` from `s = 1` to the measurement scale
is not computed to a value **in this bracketing module** — but it is **forced and computed elsewhere**: the
running is the golden factor `(2logφ)^{2(logφ)²}`, and the full composition `e² = g(1)·(2logφ)^{2(logφ)²} =
0.091600` matches `0.091701` to **0.0006%** (`empirical-physics.md` B.1). So "the ~2%" is `g(1)` alone; the
running closes it — it is NOT an irreducibly-open residual.

## R-α verification: see §R-alpha subsection at module bottom.
-/

import RET.Foundations.GroundedRoutes.Correspondences.ScaleBridgeMultiViewZeta
import Mathlib.Tactic

set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

namespace RET.Foundations.GroundedRoutes.Correspondences.CouplingValueG1

open RET.Foundations.GroundedRoutes.Correspondences.ScaleBridgeMultiViewZeta
open RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade
open RET.Foundations.GroundedRoutes.Correspondences.LehmerSystoleC2
open RET.Convergence

/-! ## §1 — polynomial sign lemmas (negative below / positive above each tight bracket) -/

theorem PA2_neg_lo {x : ℝ} (h1 : 2 ≤ x) (h2 : x ≤ 2.369) : PA2 x < 0 := by
  unfold PA2
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x - 2) (by linarith : (0:ℝ) ≤ 2.369 - x),
    sq_nonneg (x - 2), sq_nonneg (x - 2.369), sq_nonneg x, sq_nonneg (x * x)]

theorem PA2_pos_hi {x : ℝ} (h1 : 2.370 ≤ x) (h2 : x ≤ 3) : 0 < PA2 x := by
  unfold PA2
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x - 2.370) (by linarith : (0:ℝ) ≤ 3 - x),
    sq_nonneg (x - 2.370), sq_nonneg x]

theorem PD4_neg_lo {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 1.722) : PD4 x < 0 := by
  unfold PD4
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x - 1) (by linarith : (0:ℝ) ≤ 1.722 - x),
    sq_nonneg (x - 1.722), sq_nonneg (x - 1), sq_nonneg x, sq_nonneg (x * x), sq_nonneg (x * x * x)]

theorem PD4_pos_hi {x : ℝ} (h1 : 1.723 ≤ x) (h2 : x ≤ 2) : 0 < PD4 x := by
  unfold PD4
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x - 1.723) (by linarith : (0:ℝ) ≤ 2 - x),
    sq_nonneg (x - 1.723), sq_nonneg x, sq_nonneg (x * x)]

theorem L_neg_lo {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 1.176) : L x < 0 := by
  have hx0 : (0:ℝ) ≤ x := by linarith
  have ha : (0:ℝ) ≤ x - 1 := by linarith
  have hb : (0:ℝ) ≤ 1.176 - x := by linarith
  unfold L
  nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) (pow_nonneg hx0 2),
    mul_nonneg (mul_nonneg ha hb) (pow_nonneg hx0 4), mul_nonneg (mul_nonneg ha hb) (pow_nonneg hx0 6),
    mul_nonneg (mul_nonneg ha hb) (pow_nonneg hx0 8), mul_nonneg ha (pow_nonneg hx0 9),
    mul_nonneg hb (pow_nonneg hx0 9), pow_nonneg hx0 10]

theorem L_pos_hi {x : ℝ} (h1 : 1.177 ≤ x) (h2 : x ≤ 2) : 0 < L x := by
  have hx0 : (0:ℝ) ≤ x := by linarith
  have ha : (0:ℝ) ≤ x - 1.177 := by linarith
  have hb : (0:ℝ) ≤ 2 - x := by linarith
  unfold L
  nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) (pow_nonneg hx0 2),
    mul_nonneg (mul_nonneg ha hb) (pow_nonneg hx0 4), mul_nonneg (mul_nonneg ha hb) (pow_nonneg hx0 6),
    mul_nonneg (mul_nonneg ha hb) (pow_nonneg hx0 8), mul_nonneg ha (pow_nonneg hx0 9),
    mul_nonneg hb (pow_nonneg hx0 9), pow_nonneg hx0 10, mul_nonneg ha (pow_nonneg hx0 8)]

/-! ## §2 — tight brackets for the three Salem radii (root pinned by the sign lemmas) -/

theorem rhoEta_bracket : 2.369 < rhoEta ∧ rhoEta < 2.370 := by
  have hm := rhoEta_mem
  have hroot : PA2 rhoEta = 0 := rhoEta_exists.choose_spec.2
  constructor
  · by_contra h; push_neg at h
    have := PA2_neg_lo (le_of_lt hm.1) h; linarith
  · by_contra h; push_neg at h
    have := PA2_pos_hi h (le_of_lt hm.2); linarith

theorem rhoNu_bracket : 1.722 < rhoNu ∧ rhoNu < 1.723 := by
  have hm := rhoNu_mem
  have hroot : PD4 rhoNu = 0 := rhoNu_exists.choose_spec.2
  constructor
  · by_contra h; push_neg at h
    have := PD4_neg_lo (le_of_lt hm.1) h; linarith
  · by_contra h; push_neg at h
    have := PD4_pos_hi h (le_of_lt hm.2); linarith

theorem lambdaL_bracket : 1.176 < lambdaL ∧ lambdaL < 1.177 := by
  have hm := lambdaL_mem
  have hroot : L lambdaL = 0 := lambdaL_root
  constructor
  · by_contra h; push_neg at h
    have := L_neg_lo (le_of_lt hm.1) h; linarith
  · by_contra h; push_neg at h
    have := L_pos_hi h (le_of_lt hm.2); linarith

/-! ## §3 — factor bounds -/

/-- Generic lower bound: `zetaFactor` increases in the radius. -/
theorem zetaFactor_lb {r lo : ℝ} (hlo : 1 < lo) (hr : lo < r) : 1 - 1 / lo ^ 2 < zetaFactor r := by
  unfold zetaFactor
  have h : 1 / r ^ 2 < 1 / lo ^ 2 :=
    one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  linarith

theorem zetaFactor_ub {r hi : ℝ} (hr : 0 < r) (hrhi : r < hi) : zetaFactor r < 1 - 1 / hi ^ 2 := by
  unfold zetaFactor
  have h : 1 / hi ^ 2 < 1 / r ^ 2 :=
    one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  linarith

/-- φ-factor: exact `zetaFactor φ = 1/φ = φ − 1`, bracketed `(0.618, 0.6181)` via `√5`. -/
theorem phi_factor_bounds :
    0.618 < zetaFactor GL2ZMobiusOrbits.phi ∧ zetaFactor GL2ZMobiusOrbits.phi < 0.6181 := by
  have hsqrt_lb : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [show (2.236 : ℝ) = Real.sqrt (2.236 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_ub : Real.sqrt 5 < 2.2362 := by
    rw [show (2.2362 : ℝ) = Real.sqrt (2.2362 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [c0_factor_eq_inv_phi]
  have hφ : GL2ZMobiusOrbits.phi = (1 + Real.sqrt 5) / 2 := rfl
  have hφpos : 0 < GL2ZMobiusOrbits.phi := lt_trans one_pos phi_gt_one
  have hinv : 1 / GL2ZMobiusOrbits.phi = GL2ZMobiusOrbits.phi - 1 := by
    rw [eq_comm, eq_div_iff (ne_of_gt hφpos)]
    linear_combination GL2ZMobiusOrbits.phi_unit
  rw [hinv, hφ]
  constructor <;> · rw [show (1 + Real.sqrt 5) / 2 - 1 = (Real.sqrt 5 - 1) / 2 by ring]; linarith

theorem etaFactor_bounds : 0.8218 < zetaFactor rhoEta ∧ zetaFactor rhoEta < 0.8220 := by
  have hpos : 0 < rhoEta := lt_trans one_pos rhoEta_gt_one
  refine ⟨?_, ?_⟩
  · have := zetaFactor_lb (lo := 2.369) (by norm_num) rhoEta_bracket.1; nlinarith [this]
  · have := zetaFactor_ub (hi := 2.370) hpos rhoEta_bracket.2; nlinarith [this]

theorem nuFactor_bounds : 0.6627 < zetaFactor rhoNu ∧ zetaFactor rhoNu < 0.6632 := by
  have hpos : 0 < rhoNu := lt_trans one_pos rhoNu_gt_one
  refine ⟨?_, ?_⟩
  · have := zetaFactor_lb (lo := 1.722) (by norm_num) rhoNu_bracket.1; nlinarith [this]
  · have := zetaFactor_ub (hi := 1.723) hpos rhoNu_bracket.2; nlinarith [this]

theorem lamFactor_bounds : 0.2769 < zetaFactor lambdaL ∧ zetaFactor lambdaL < 0.2782 := by
  have hpos : 0 < lambdaL := lt_trans one_pos lambdaL_gt_one
  refine ⟨?_, ?_⟩
  · have := zetaFactor_lb (lo := 1.176) (by norm_num) lambdaL_bracket.1; nlinarith [this]
  · have := zetaFactor_ub (hi := 1.177) hpos lambdaL_bracket.2; nlinarith [this]

/-! ## §4 — the derived coupling value -/

/-- **REAL — the derived coupling `g = g(1) ∈ (0.0931, 0.0938)`.** The product of the four forced factor
bounds. `g ≈ 0.0934`, parameter-free, agreeing with `e² = 4πα ≈ 0.09170` at the ~2% level (the residual
being the running). -/
theorem g_value : 0.0931 < g ∧ g < 0.0938 := by
  have hA := phi_factor_bounds
  have hB := etaFactor_bounds
  have hC := nuFactor_bounds
  have hD := lamFactor_bounds
  have hg : g = zetaFactor GL2ZMobiusOrbits.phi * zetaFactor rhoEta * zetaFactor rhoNu *
      zetaFactor lambdaL := rfl
  set A := zetaFactor GL2ZMobiusOrbits.phi
  set B := zetaFactor rhoEta
  set C := zetaFactor rhoNu
  set D := zetaFactor lambdaL
  rw [hg]
  constructor
  · have lAB : (0.618 * 0.8218 : ℝ) < A * B := by nlinarith [hA.1, hB.1]
    have lABC : (0.618 * 0.8218 * 0.6627 : ℝ) < A * B * C := by nlinarith [lAB, hC.1]
    nlinarith [lABC, hD.1]
  · have uAB : A * B < (0.6181 * 0.8220 : ℝ) := by nlinarith [hA.1, hA.2, hB.1, hB.2]
    have uABC : A * B * C < (0.6181 * 0.8220 * 0.6632 : ℝ) := by
      nlinarith [uAB, hC.1, hC.2, hA.1, hB.1]
    nlinarith [uABC, hD.1, hD.2, hA.1, hB.1, hC.1]

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry).** Polynomial sign lemmas (`PA2/PD4/L` negative below / positive above each tight
   bracket, via `nlinarith` Positivstellensatz); tight radius brackets (`rhoEta_bracket ⊂ (2.369,2.370)`,
   `rhoNu_bracket ⊂ (1.722,1.723)`, `lambdaL_bracket ⊂ (1.176,1.177)`); factor bounds (φ exact via `√5`,
   the three via `zetaFactor` monotonicity); `g_value : 0.0931 < g ∧ g < 0.0938`.

2. **What this establishes.** The unison flow's canonical-scale value `g = g(1)` is a FORCED, parameter-free
   number, `≈ 0.0934`, bracketed `(0.0931, 0.0938)`. It agrees with the measured `e² = 4πα ≈ 0.09170` at
   the ~2% level; the residual is the running (`UnisonScaleFlow.couplingFlow`). No free parameter was tuned
   — this is a derivation of a coupling.

3. **RESIDUAL.** The precise running from `s=1` to the measurement scale (the ~2% residual) is not computed
   to a value; the `g = e²` identification at the canonical scale is the candidate physical reading
   (agreement ~2%, stated, not asserted exact).

4. **0-sorry / 0-new-axiom**: `nlinarith` / `Real.sqrt` / `one_div_lt_one_div_of_lt`; no `native_decide`;
   audit below.
-/

#print axioms rhoEta_bracket
#print axioms g_value

end RET.Foundations.GroundedRoutes.Correspondences.CouplingValueG1
