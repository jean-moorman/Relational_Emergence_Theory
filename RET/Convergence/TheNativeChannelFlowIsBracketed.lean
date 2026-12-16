/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheNativeChannelFlowIsBracketed — the channel flow `∏ (1 − R_k^{−s})` over the radii of the four
  over-extended reflection products — `φ²` (the base, `w1`), `ρ_η` (the Eisenstein slice, `wE`), `ρ_ν`
  (the Hurwitz units, `wD`), `λ_L` (`coxE10`) — is the shipped base factor times the other three shipped
  factors at half scale; it lies in `(0.0224442, 0.0224443)` at `s = 1` and in `(0.0204, 0.0216)` at the
  weld `s = (1 + rungDepth)/2`

## §1 — the flow

`nativeFlow s := chan φ² s · chan ρ_η s · chan ρ_ν s · chan λ_L s` with
`TheUniformChannelFlowIsBracketed.chan R s = 1 − R^{−s}`.
`nativeFlow s = flowFactor φ s · flowFactor ρ_η (s/2) · flowFactor ρ_ν (s/2) · flowFactor λ_L (s/2)`
(`nativeFlow_eq`). The four radii are the spectral radii of the four reflection products: `φ²` of `w1`
(`TheGaussianLevelsCoxeterElementTurnsByTwoPlusRootThree.w1_eigen`, `w1_spectral_bound`), `ρ_η` of `wE`
(`TheAspectsSliceIsTheEisensteinLattice.wE_eigen`, `wE_spectral_bound`), and `ρ_ν`, `λ_L` roots of the
polynomials annihilating `wD` and `coxE10` (`TheHurwitzUnitsAreTheAffineDFourRoots.wD_poly`,
`TheOverExtensionPolynomialsAreTheirDiagramsCoxeterPolynomials.coxE10_poly`).

## §2 — the brackets

`0.0224442 < nativeFlow 1 < 0.0224443` (`nativeFlow_one`), from the nine-place radius brackets of
`SalemRadiiToNinePlaces`; `0.0204 < nativeFlow ((1 + rungDepth)/2) < 0.0216` (`nativeFlow_weld`), from
`31/32 < (1 + rungDepth)/2 < 63/64` and rational root certificates.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheUniformChannelFlowIsBracketed

namespace RET.Convergence.TheNativeChannelFlowIsBracketed

open RET.Convergence.TheGaussianLevelsCoxeterElementTurnsByTwoPlusRootThree (goldenSq)
open RET.Convergence.TheUniformChannelFlowIsBracketed
  (chan chan_goldenSq chan_eq_flowFactor_half chan_one chan_lower chan_upper chan_strictMono)
open RET.Convergence.TheWeldFlowIsBracketed (weld_scale_between flowFactor_lower flowFactor_upper phi_bracket)
open RET.Convergence.TheHalvingTowersReadTheHalfTurnAndTheRung (rungDepth)
open RET.Foundations.GroundedRoutes.Correspondences.UnisonScaleFlow
  (flowFactor flowFactor_one flowFactor_strictMono)
open RET.Foundations.GroundedRoutes.Correspondences.ScaleBridgeMultiViewZeta (zetaFactor phi_gt_one)
open RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade
  (rhoEta rhoEta_gt_one rhoNu rhoNu_gt_one)
open RET.Foundations.GroundedRoutes.Correspondences.LehmerSystoleC2 (lambdaL lambdaL_gt_one)
open RET.Foundations.GroundedRoutes.Correspondences.CouplingValueG1
  (rhoEta_bracket rhoNu_bracket lambdaL_bracket)
open RET.Foundations.GroundedRoutes.Correspondences.SalemRadiiToNinePlaces
  (phi_factor_tight rhoEta_tight rhoNu_tight lambdaL_tight)

local notation "φ" => RET.Convergence.GL2ZMobiusOrbits.phi

/-! ## §1 — the flow -/

/-- The channel flow over the radii `(φ², ρ_η, ρ_ν, λ_L)`. -/
noncomputable def nativeFlow (s : ℝ) : ℝ :=
  chan goldenSq s * chan rhoEta s * chan rhoNu s * chan lambdaL s

/-- **F — the flow is the shipped base factor times the other three shipped factors at half scale.** -/
theorem nativeFlow_eq (s : ℝ) :
    nativeFlow s = flowFactor φ s * flowFactor rhoEta (s / 2) * flowFactor rhoNu (s / 2) *
      flowFactor lambdaL (s / 2) := by
  unfold nativeFlow
  rw [chan_goldenSq, chan_eq_flowFactor_half, chan_eq_flowFactor_half, chan_eq_flowFactor_half]

/-! ## §2 — the brackets -/

/-- **F — `0.0224442 < nativeFlow 1 < 0.0224443`.** -/
theorem nativeFlow_one : (0.0224442 : ℝ) < nativeFlow 1 ∧ nativeFlow 1 < 0.0224443 := by
  have hφ : 0 < φ := lt_trans one_pos phi_gt_one
  have hη : 0 < rhoEta := lt_trans one_pos rhoEta_gt_one
  have hν : 0 < rhoNu := lt_trans one_pos rhoNu_gt_one
  have hL : 0 < lambdaL := lt_trans one_pos lambdaL_gt_one
  have hbase : chan goldenSq 1 = zetaFactor φ := by rw [chan_goldenSq, flowFactor_one hφ]
  unfold nativeFlow
  rw [hbase, chan_one, chan_one, chan_one]
  obtain ⟨a1, a2⟩ := phi_factor_tight
  obtain ⟨e1, e2⟩ := rhoEta_tight
  obtain ⟨n1, n2⟩ := rhoNu_tight
  obtain ⟨l1, l2⟩ := lambdaL_tight
  have hB1 : (0.5779175595 : ℝ) < 1 - 1 / rhoEta := by
    have : 1 / rhoEta < 1 / 2.369205407 := one_div_lt_one_div_of_lt (by norm_num) e1
    have : (1 / 2.369205407 : ℝ) < 1 - 0.5779175595 := by norm_num
    linarith
  have hB2 : 1 - 1 / rhoEta < (0.5779175598 : ℝ) := by
    have : 1 / 2.369205408 < 1 / rhoEta := one_div_lt_one_div_of_lt hη e2
    have : (1 - 0.5779175598 : ℝ) < 1 / 2.369205408 := by norm_num
    linarith
  have hC1 : (0.4193081677 : ℝ) < 1 - 1 / rhoNu := by
    have : 1 / rhoNu < 1 / 1.722083805 := one_div_lt_one_div_of_lt (by norm_num) n1
    have : (1 / 1.722083805 : ℝ) < 1 - 0.4193081677 := by norm_num
    linarith
  have hC2 : 1 - 1 / rhoNu < (0.4193081681 : ℝ) := by
    have : 1 / 1.722083806 < 1 / rhoNu := one_div_lt_one_div_of_lt hν n2
    have : (1 - 0.4193081681 : ℝ) < 1 / 1.722083806 := by norm_num
    linarith
  have hD1 : (0.1498628688 : ℝ) < 1 - 1 / lambdaL := by
    have : 1 / lambdaL < 1 / 1.176280818 := one_div_lt_one_div_of_lt (by norm_num) l1
    have : (1 / 1.176280818 : ℝ) < 1 - 0.1498628688 := by norm_num
    linarith
  have hD2 : 1 - 1 / lambdaL < (0.1498628697 : ℝ) := by
    have : 1 / 1.176280819 < 1 / lambdaL := one_div_lt_one_div_of_lt hL l2
    have : (1 - 0.1498628697 : ℝ) < 1 / 1.176280819 := by norm_num
    linarith
  set A := zetaFactor φ
  set B := 1 - 1 / rhoEta
  set C := 1 - 1 / rhoNu
  set D := 1 - 1 / lambdaL
  constructor
  · have h1 : (0.6180339885 * 0.5779175595 : ℝ) < A * B := by nlinarith
    have h2 : (0.6180339885 * 0.5779175595 * 0.4193081677 : ℝ) < A * B * C := by nlinarith
    have h3 : (0.6180339885 * 0.5779175595 * 0.4193081677 * 0.1498628688 : ℝ) < A * B * C * D := by
      nlinarith
    linarith [show (0.0224442 : ℝ) < 0.6180339885 * 0.5779175595 * 0.4193081677 * 0.1498628688 by
      norm_num]
  · have h1 : A * B < (0.618033989 * 0.5779175598 : ℝ) := by nlinarith
    have h2 : A * B * C < (0.618033989 * 0.5779175598 * 0.4193081681 : ℝ) := by nlinarith
    have h3 : A * B * C * D < (0.618033989 * 0.5779175598 * 0.4193081681 * 0.1498628697 : ℝ) := by
      nlinarith
    linarith [show (0.618033989 * 0.5779175598 * 0.4193081681 * 0.1498628697 : ℝ) < 0.0224443 by
      norm_num]

/-- **F — `0.0204 < nativeFlow ((1 + rungDepth)/2) < 0.0216`.** -/
theorem nativeFlow_weld :
    (0.0204 : ℝ) < nativeFlow ((1 + rungDepth) / 2) ∧ nativeFlow ((1 + rungDepth) / 2) < 0.0216 := by
  obtain ⟨w1, w2⟩ := weld_scale_between
  set s := (1 + rungDepth) / 2
  obtain ⟨p1, p2⟩ := phi_bracket
  obtain ⟨e1, e2⟩ := rhoEta_bracket
  obtain ⟨n1, n2⟩ := rhoNu_bracket
  obtain ⟨l1, l2⟩ := lambdaL_bracket
  have a1 := flowFactor_lower (by norm_num) p1 p2 (by norm_num : (0 : ℝ) < 1.0306) (by norm_num)
  have a2 := chan_lower (by norm_num) e1 e2 (by norm_num : (0 : ℝ) < 1.02734) (by norm_num)
  have a3 := chan_lower (by norm_num) n1 n2 (by norm_num : (0 : ℝ) < 1.01715) (by norm_num)
  have a4 := chan_lower (by norm_num) l1 l2 (by norm_num : (0 : ℝ) < 1.00511) (by norm_num)
  have c1 := flowFactor_upper (by norm_num) p1 p2 (by norm_num : (0 : ℝ) < 1.0151) (by norm_num)
  have c2 := chan_upper (by norm_num) e1 e2 (by norm_num : (0 : ℝ) < 1.01356) (by norm_num)
  have c3 := chan_upper (by norm_num) n1 n2 (by norm_num : (0 : ℝ) < 1.00852) (by norm_num)
  have c4 := chan_upper (by norm_num) l1 l2 (by norm_num : (0 : ℝ) < 1.00253) (by norm_num)
  have m1 := flowFactor_strictMono phi_gt_one
  have m2 := chan_strictMono rhoEta_gt_one
  have m3 := chan_strictMono rhoNu_gt_one
  have m4 := chan_strictMono lambdaL_gt_one
  have b1 : (0.6063 : ℝ) < flowFactor φ s := lt_of_le_of_lt (le_trans (by norm_num) a1) (m1 w1)
  have b2 : (0.5663 : ℝ) < chan rhoEta s := lt_of_le_of_lt (le_trans (by norm_num) a2) (m2 w1)
  have b3 : (0.4093 : ℝ) < chan rhoNu s := lt_of_le_of_lt (le_trans (by norm_num) a3) (m3 w1)
  have b4 : (0.1453 : ℝ) < chan lambdaL s := lt_of_le_of_lt (le_trans (by norm_num) a4) (m4 w1)
  have d1 : flowFactor φ s < 0.6124 := lt_of_lt_of_le (m1 w2) (le_trans c1 (by norm_num))
  have d2 : chan rhoEta s < 0.5724 := lt_of_lt_of_le (m2 w2) (le_trans c2 (by norm_num))
  have d3 : chan rhoNu s < 0.4147 := lt_of_lt_of_le (m3 w2) (le_trans c3 (by norm_num))
  have d4 : chan lambdaL s < 0.1483 := lt_of_lt_of_le (m4 w2) (le_trans c4 (by norm_num))
  unfold nativeFlow
  rw [chan_goldenSq]
  set A := flowFactor φ s
  set B := chan rhoEta s
  set C := chan rhoNu s
  set D := chan lambdaL s
  constructor
  · have h1 : (0.6063 * 0.5663 : ℝ) < A * B := by nlinarith
    have h2 : (0.6063 * 0.5663 * 0.4093 : ℝ) < A * B * C := by nlinarith
    have h3 : (0.6063 * 0.5663 * 0.4093 * 0.1453 : ℝ) < A * B * C * D := by nlinarith
    linarith [show (0.0204 : ℝ) < 0.6063 * 0.5663 * 0.4093 * 0.1453 by norm_num]
  · have h1 : A * B < (0.6124 * 0.5724 : ℝ) := by nlinarith
    have h2 : A * B * C < (0.6124 * 0.5724 * 0.4147 : ℝ) := by nlinarith
    have h3 : A * B * C * D < (0.6124 * 0.5724 * 0.4147 * 0.1483 : ℝ) := by nlinarith
    linarith [show (0.6124 * 0.5724 * 0.4147 * 0.1483 : ℝ) < 0.0216 by norm_num]

/-! ## §3 — capstone -/

/-- **F (capstone) — the channel flow over the four over-extension radii is bracketed.**
(i) It is the shipped base factor times the other three shipped factors at half scale.
(ii) `nativeFlow 1 ∈ (0.0224442, 0.0224443)`; at the weld `(1 + rungDepth)/2` it lies in
`(0.0204, 0.0216)`. -/
theorem the_native_channel_flow_is_bracketed :
    (∀ s : ℝ, nativeFlow s = flowFactor φ s * flowFactor rhoEta (s / 2) * flowFactor rhoNu (s / 2) *
      flowFactor lambdaL (s / 2)) ∧
    ((0.0224442 : ℝ) < nativeFlow 1 ∧ nativeFlow 1 < 0.0224443) ∧
    ((0.0204 : ℝ) < nativeFlow ((1 + rungDepth) / 2) ∧ nativeFlow ((1 + rungDepth) / 2) < 0.0216) :=
  ⟨nativeFlow_eq, nativeFlow_one, nativeFlow_weld⟩

#print axioms nativeFlow_eq
#print axioms nativeFlow_one
#print axioms nativeFlow_weld
#print axioms the_native_channel_flow_is_bracketed

end RET.Convergence.TheNativeChannelFlowIsBracketed
