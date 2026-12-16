/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheWeldFlowIsBracketed — the weld scale `(1 + rungDepth) / 2` lies strictly between `31/32` and `63/64`;
  at those scales each channel weight is `ρ⁻² · ρ^{1/16}` and `ρ⁻² · ρ^{1/32}`, bounded through rational
  roots; with the shipped radius brackets this gives `0.0863 < weldFlow < 0.0904`

## §1 — the weld scale between two dyadic scales

`31/32 < (1 + rungDepth) / 2 < 63/64` (`weld_scale_between`, from
`TheHalvingTowersAreProductsAndPinTheDigits.rungDepth_digits`), so
`couplingFlow (31/32) < weldFlow < couplingFlow (63/64)` (`weldFlow_between`, from
`CouplingRunning.couplingFlow_strictMonoOn`).

## §2 — a channel's factor at the two dyadic scales

For a radius `r` in `(lo, hi)` with `1 < lo`: if `hi ≤ c ^ 16` then `1 − c / lo² ≤ flowFactor r (31/32)`
(`flowFactor_lower`), and if `d ^ 32 ≤ lo` then `flowFactor r (63/64) ≤ 1 − d / hi²`
(`flowFactor_upper`). The roots `r^{1/16}`, `r^{1/32}` are bounded by the rational certificates.

## §3 — the bracket

With `φ ∈ (1.618, 1.6181)`, `ρ_η ∈ (2.369, 2.370)`, `ρ_ν ∈ (1.722, 1.723)`, `λ_L ∈ (1.176, 1.177)`
(`CouplingValueG1`), the four factors at `31/32` are at least `0.6063, 0.8119, 0.6510, 0.2694` and at `63/64`
at most `0.6124, 0.8172, 0.6575, 0.2746`, so `0.0863 < weldFlow < 0.0904` (`the_weld_flow_is_bracketed`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheTwoPresentationsExchangeAtTheirMediator
import RET.Foundations.GroundedRoutes.Correspondences.CouplingValueG1

namespace RET.Convergence.TheWeldFlowIsBracketed

open RET.Convergence.TheTwoPresentationsExchangeAtTheirMediator (weldFlow)
open RET.Convergence.TheHalvingTowersReadTheHalfTurnAndTheRung (rungDepth)
open RET.Foundations.GroundedRoutes.Correspondences.UnisonScaleFlow (flowFactor couplingFlow flowFactor_mem)
open RET.Foundations.GroundedRoutes.Correspondences.CouplingRunning (couplingFlow_strictMonoOn)
open RET.Foundations.GroundedRoutes.Correspondences.CouplingValueG1
  (rhoEta_bracket rhoNu_bracket lambdaL_bracket)
open RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade (rhoEta rhoNu)
open RET.Foundations.GroundedRoutes.Correspondences.LehmerSystoleC2 (lambdaL)

/-! ## §1 — the weld scale between two dyadic scales -/

theorem weld_scale_between : (31 / 32 : ℝ) < (1 + rungDepth) / 2 ∧ (1 + rungDepth) / 2 < 63 / 64 := by
  obtain ⟨h1, h2⟩ := RET.Convergence.TheHalvingTowersAreProductsAndPinTheDigits.rungDepth_digits
  constructor <;> linarith

/-- **F — the weld flow lies between the flow at `31/32` and at `63/64`.** -/
theorem weldFlow_between : couplingFlow (31 / 32) < weldFlow ∧ weldFlow < couplingFlow (63 / 64) := by
  obtain ⟨h1, h2⟩ := weld_scale_between
  have hw : (0 : ℝ) < (1 + rungDepth) / 2 := by linarith
  exact ⟨couplingFlow_strictMonoOn (by norm_num : (0 : ℝ) < 31 / 32) hw h1,
    couplingFlow_strictMonoOn hw (by norm_num : (0 : ℝ) < 63 / 64) h2⟩

/-! ## §2 — a channel's factor at the two dyadic scales -/

theorem rpow_neg_two {r : ℝ} (hr : 0 < r) : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
  rw [Real.rpow_neg hr.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **F — a lower bound of a channel's factor at `31/32`.** -/
theorem flowFactor_lower {r lo hi c : ℝ} (hlo : 1 < lo) (hrlo : lo < r) (hrhi : r < hi) (hc : 0 < c)
    (hcert : hi ≤ c ^ 16) : 1 - c / lo ^ 2 ≤ flowFactor r (31 / 32) := by
  have hr : 0 < r := by linarith
  have hroot : r ^ (1 / 16 : ℝ) ≤ c := by
    calc r ^ (1 / 16 : ℝ) ≤ (c ^ 16) ^ (1 / 16 : ℝ) :=
          Real.rpow_le_rpow hr.le (by linarith) (by norm_num)
      _ = c := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  have hA : (r ^ 2)⁻¹ ≤ (lo ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (by nlinarith)
  have hB : 0 ≤ r ^ (1 / 16 : ℝ) := (Real.rpow_pos_of_pos hr _).le
  unfold flowFactor
  rw [show -(2 * (31 / 32 : ℝ)) = (-2) + 1 / 16 by norm_num, Real.rpow_add hr, rpow_neg_two hr]
  have hprod : (r ^ 2)⁻¹ * r ^ (1 / 16 : ℝ) ≤ (lo ^ 2)⁻¹ * c :=
    mul_le_mul hA hroot hB (by positivity)
  rw [show c / lo ^ 2 = (lo ^ 2)⁻¹ * c by ring]
  linarith

/-- **F — an upper bound of a channel's factor at `63/64`.** -/
theorem flowFactor_upper {r lo hi d : ℝ} (hlo : 1 < lo) (hrlo : lo < r) (hrhi : r < hi) (hd : 0 < d)
    (hcert : d ^ 32 ≤ lo) : flowFactor r (63 / 64) ≤ 1 - d / hi ^ 2 := by
  have hr : 0 < r := by linarith
  have hroot : d ≤ r ^ (1 / 32 : ℝ) := by
    calc d = (d ^ 32) ^ (1 / 32 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]; norm_num
      _ ≤ r ^ (1 / 32 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hA : (hi ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (by nlinarith)
  unfold flowFactor
  rw [show -(2 * (63 / 64 : ℝ)) = (-2) + 1 / 32 by norm_num, Real.rpow_add hr, rpow_neg_two hr]
  have hprod : (hi ^ 2)⁻¹ * d ≤ (r ^ 2)⁻¹ * r ^ (1 / 32 : ℝ) :=
    mul_le_mul hA hroot hd.le (by positivity)
  rw [show d / hi ^ 2 = (hi ^ 2)⁻¹ * d by ring]
  linarith

/-! ## §3 — the bracket -/

theorem phi_bracket :
    1.618 < RET.Convergence.GL2ZMobiusOrbits.phi ∧ RET.Convergence.GL2ZMobiusOrbits.phi < 1.6181 := by
  have hsqrt_lb : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [show (2.236 : ℝ) = Real.sqrt (2.236 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_ub : Real.sqrt 5 < 2.2362 := by
    rw [show (2.2362 : ℝ) = Real.sqrt (2.2362 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hφ : RET.Convergence.GL2ZMobiusOrbits.phi = (1 + Real.sqrt 5) / 2 := rfl
  rw [hφ]; constructor <;> linarith

/-- **F — THE WELD FLOW IS BRACKETED**: `0.0863 < weldFlow < 0.0904`. -/
theorem the_weld_flow_is_bracketed : (0.0863 : ℝ) < weldFlow ∧ weldFlow < 0.0904 := by
  obtain ⟨hlow, hupp⟩ := weldFlow_between
  obtain ⟨p1, p2⟩ := phi_bracket
  obtain ⟨e1, e2⟩ := rhoEta_bracket
  obtain ⟨n1, n2⟩ := rhoNu_bracket
  obtain ⟨l1, l2⟩ := lambdaL_bracket
  -- lower factors at 31/32
  have a1 := flowFactor_lower (by norm_num) p1 p2 (by norm_num : (0 : ℝ) < 1.0306) (by norm_num)
  have a2 := flowFactor_lower (by norm_num) e1 e2 (by norm_num : (0 : ℝ) < 1.0555) (by norm_num)
  have a3 := flowFactor_lower (by norm_num) n1 n2 (by norm_num : (0 : ℝ) < 1.0346) (by norm_num)
  have a4 := flowFactor_lower (by norm_num) l1 l2 (by norm_num : (0 : ℝ) < 1.0103) (by norm_num)
  have b1 : (0.6063 : ℝ) ≤ flowFactor RET.Convergence.GL2ZMobiusOrbits.phi (31 / 32) := by
    refine le_trans ?_ a1; norm_num
  have b2 : (0.8119 : ℝ) ≤ flowFactor rhoEta (31 / 32) := by refine le_trans ?_ a2; norm_num
  have b3 : (0.6510 : ℝ) ≤ flowFactor rhoNu (31 / 32) := by refine le_trans ?_ a3; norm_num
  have b4 : (0.2694 : ℝ) ≤ flowFactor lambdaL (31 / 32) := by refine le_trans ?_ a4; norm_num
  -- upper factors at 63/64
  have c1 := flowFactor_upper (by norm_num) p1 p2 (by norm_num : (0 : ℝ) < 1.0151) (by norm_num)
  have c2 := flowFactor_upper (by norm_num) e1 e2 (by norm_num : (0 : ℝ) < 1.0273) (by norm_num)
  have c3 := flowFactor_upper (by norm_num) n1 n2 (by norm_num : (0 : ℝ) < 1.0171) (by norm_num)
  have c4 := flowFactor_upper (by norm_num) l1 l2 (by norm_num : (0 : ℝ) < 1.0050) (by norm_num)
  have d1 : flowFactor RET.Convergence.GL2ZMobiusOrbits.phi (63 / 64) ≤ 0.6124 := by
    refine le_trans c1 ?_; norm_num
  have d2 : flowFactor rhoEta (63 / 64) ≤ 0.8172 := by refine le_trans c2 ?_; norm_num
  have d3 : flowFactor rhoNu (63 / 64) ≤ 0.6575 := by refine le_trans c3 ?_; norm_num
  have d4 : flowFactor lambdaL (63 / 64) ≤ 0.2746 := by refine le_trans c4 ?_; norm_num
  -- positivity of the upper factors
  have q1 := (flowFactor_mem RET.Foundations.GroundedRoutes.Correspondences.ScaleBridgeMultiViewZeta.phi_gt_one (by norm_num : (0:ℝ) < 63/64)).1
  have q2 := (flowFactor_mem RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade.rhoEta_gt_one
    (by norm_num : (0:ℝ) < 63/64)).1
  have q3 := (flowFactor_mem RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade.rhoNu_gt_one
    (by norm_num : (0:ℝ) < 63/64)).1
  have q4 := (flowFactor_mem RET.Foundations.GroundedRoutes.Correspondences.LehmerSystoleC2.lambdaL_gt_one
    (by norm_num : (0:ℝ) < 63/64)).1
  have hL : (0.0863 : ℝ) < couplingFlow (31 / 32) := by
    unfold couplingFlow
    have h12 : (0.6063 * 0.8119 : ℝ) ≤ flowFactor RET.Convergence.GL2ZMobiusOrbits.phi (31 / 32) *
        flowFactor rhoEta (31 / 32) := mul_le_mul b1 b2 (by norm_num) (by linarith)
    have h123 : (0.6063 * 0.8119 * 0.6510 : ℝ) ≤ flowFactor RET.Convergence.GL2ZMobiusOrbits.phi (31 / 32) *
        flowFactor rhoEta (31 / 32) * flowFactor rhoNu (31 / 32) :=
      mul_le_mul h12 b3 (by norm_num) (by nlinarith)
    have h1234 := mul_le_mul h123 b4 (by norm_num) (by nlinarith)
    have : (0.0863 : ℝ) < 0.6063 * 0.8119 * 0.6510 * 0.2694 := by norm_num
    linarith
  have hU : couplingFlow (63 / 64) < 0.0904 := by
    unfold couplingFlow
    have h12 : flowFactor RET.Convergence.GL2ZMobiusOrbits.phi (63 / 64) * flowFactor rhoEta (63 / 64) ≤
        0.6124 * 0.8172 := mul_le_mul d1 d2 q2.le (by norm_num)
    have h123 : flowFactor RET.Convergence.GL2ZMobiusOrbits.phi (63 / 64) * flowFactor rhoEta (63 / 64) *
        flowFactor rhoNu (63 / 64) ≤ 0.6124 * 0.8172 * 0.6575 := mul_le_mul h12 d3 q3.le (by norm_num)
    have h1234 := mul_le_mul h123 d4 q4.le (by norm_num)
    have : (0.6124 * 0.8172 * 0.6575 * 0.2746 : ℝ) < 0.0904 := by norm_num
    linarith
  exact ⟨hL.trans hlow, hupp.trans hU⟩

#print axioms flowFactor_lower
#print axioms flowFactor_upper
#print axioms the_weld_flow_is_bracketed

end RET.Convergence.TheWeldFlowIsBracketed
