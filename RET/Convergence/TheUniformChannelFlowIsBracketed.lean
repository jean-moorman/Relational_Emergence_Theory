/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheUniformChannelFlowIsBracketed — the base level's over-extension radius is `φ²`, whose log is the
  systole, so a channel length `κ · log R` applied to every level's radius and giving the systole at the
  base has `κ = 1`; the shipped flow factor `1 − r^{−2s}` at a level of radius `r` is the uniform channel
  `1 − r^{−s}` only at the base, where `r = φ` and `φ² = R`; with the Gaussian radius `2 + √3` at the
  complex level, the flow with the shipped exponents lies in `(0.1054226, 0.1054227)` at `s = 1` and in
  `(0.0980, 0.1023)` at the weld, and the uniform channel flow lies in `(0.0284302, 0.0284303)` at `s = 1`
  and in `(0.0259, 0.0274)` at the weld

## §1 — the length rule

`systole = log ((3 + √5)/2)` (`systole_eq_log_goldenSq`), the log of the base level's over-extension
radius (`TheGaussianLevelsCoxeterElementTurnsByTwoPlusRootThree.w1_eigen`, `w1_spectral_bound`). If
`κ · log ((3 + √5)/2) = systole` then `κ = 1` (`the_length_coefficient_is_one`). The minimal power of
the base element with determinant `1` is its square, whose radius `((3 + √5)/2)²` has log `2 · systole`
(`closing_square_length`). Products of an even number of reflections have determinant `1` at every power
(`even_levels_close_at_once`: `coxA2`, `coxD4`, `coxE10`); the base and Gaussian elements have
determinant `(−1)^k` at power `k` (`odd_levels_close_at_two`).

## §2 — the two flows

`chan R s := 1 − R^{−s}`. `chan R s = flowFactor R (s/2)` (`chan_eq_flowFactor_half`), and at the base
`chan ((3 + √5)/2) s = flowFactor φ s` (`chan_goldenSq`). `gaussFlow` is the shipped `couplingFlow` with
`ρ_η` replaced by `2 + √3`; `uniformFlow s := ∏ chan R_k s` over `R = ((3 + √5)/2, 2 + √3, ρ_ν, λ_L)`,
which is `flowFactor φ s · ∏_{k ≥ 1} flowFactor R_k (s/2)` (`uniformFlow_eq`).

## §3 — the brackets

`0.1054226 < gaussFlow 1 < 0.1054227` (`gaussFlow_one`), `0.0284302 < uniformFlow 1 < 0.0284303`
(`uniformFlow_one`), `0.0980 < gaussFlow ((1 + rungDepth)/2) < 0.1023` (`gaussFlow_weld`),
`0.0259 < uniformFlow ((1 + rungDepth)/2) < 0.0274` (`uniformFlow_weld`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheOverExtensionPolynomialsAreTheirDiagramsCoxeterPolynomials
import RET.Convergence.TheWeldFlowIsBracketed
import RET.Foundations.GroundedRoutes.Correspondences.SalemRadiiToNinePlaces

namespace RET.Convergence.TheUniformChannelFlowIsBracketed

open Matrix
open RET.Convergence.TheGaussianLevelsCoxeterElementTurnsByTwoPlusRootThree
  (goldenSq w1 w2 w1_det w2_det)
open RET.Convergence.TheOverExtensionPolynomialsAreTheirDiagramsCoxeterPolynomials
  (coxA2 coxD4 coxE10 coxA2_det coxD4_det coxE10_det)
open RET.Convergence.TheWeldFlowIsBracketed (weld_scale_between flowFactor_lower flowFactor_upper phi_bracket)
open RET.Convergence.TheHalvingTowersReadTheHalfTurnAndTheRung (rungDepth)
open RET.Foundations.GroundedRoutes.Correspondences.UnisonScaleFlow
  (flowFactor flowFactor_one flowFactor_strictMono flowFactor_mem)
open RET.Foundations.GroundedRoutes.Correspondences.ScaleBridgeMultiViewZeta (zetaFactor phi_gt_one)
open RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade
  (rhoNu rhoNu_gt_one)
open RET.Foundations.GroundedRoutes.Correspondences.LehmerSystoleC2 (lambdaL lambdaL_gt_one)
open RET.Foundations.GroundedRoutes.Correspondences.CouplingValueG1 (rhoNu_bracket lambdaL_bracket)
open RET.Foundations.GroundedRoutes.Correspondences.SalemRadiiToNinePlaces
  (phi_factor_tight nuFactor_tight lamFactor_tight rhoNu_tight lambdaL_tight phi_nine)

local notation "φ" => RET.Convergence.GL2ZMobiusOrbits.phi

/-! ## §1 — the length rule -/

theorem sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem goldenSq_eq_phi_sq : goldenSq = φ ^ 2 := by
  have hφ : φ = (1 + Real.sqrt 5) / 2 := rfl
  unfold goldenSq; rw [hφ]; nlinarith [sqrt5_sq]

theorem goldenSq_gt_one : 1 < goldenSq := by
  unfold goldenSq; have := Real.sqrt_nonneg 5; linarith

/-- **F — the systole is the log of the base level's over-extension radius.** -/
theorem systole_eq_log_goldenSq :
    RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.systole =
      Real.log goldenSq := by
  unfold RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.systole
  rw [goldenSq_eq_phi_sq, Real.log_pow]
  push_cast; rfl

/-- **F — a length `κ · log R` giving the systole at the base has `κ = 1`.** -/
theorem the_length_coefficient_is_one (κ : ℝ)
    (h : κ * Real.log goldenSq =
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.systole) :
    κ = 1 := by
  rw [systole_eq_log_goldenSq] at h
  have hpos : 0 < Real.log goldenSq := Real.log_pos goldenSq_gt_one
  have : (κ - 1) * Real.log goldenSq = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · linarith
  · linarith

/-- **F — the base element's determinant-one square has radius `goldenSq²`, of log `2 · systole`.** -/
theorem closing_square_length :
    Real.log (goldenSq ^ 2) =
      2 * RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.systole := by
  rw [Real.log_pow, systole_eq_log_goldenSq]; push_cast; ring

/-- **F — the even-rank products have determinant `1` at every power.** -/
theorem even_levels_close_at_once (k : ℕ) :
    (coxA2 ^ k).det = 1 ∧ (coxD4 ^ k).det = 1 ∧ (coxE10 ^ k).det = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [det_pow] <;> simp [coxA2_det, coxD4_det, coxE10_det]

/-- **F — the base and Gaussian products have determinant `(−1)^k` at power `k`, so `1` first at
`k = 2`.** -/
theorem odd_levels_close_at_two (k : ℕ) :
    (w1 ^ k).det = (-1) ^ k ∧ (w2 ^ k).det = (-1) ^ k ∧ (w1 ^ 1).det ≠ 1 ∧ (w2 ^ 1).det ≠ 1 := by
  refine ⟨by rw [det_pow, w1_det], by rw [det_pow, w2_det], ?_, ?_⟩
  · rw [pow_one, w1_det]; decide
  · rw [pow_one, w2_det]; decide

/-! ## §2 — the two flows -/

/-- The **uniform channel**: `1 − R^{−s}`. -/
noncomputable def chan (R s : ℝ) : ℝ := 1 - R ^ (-s)

theorem chan_eq_flowFactor_half (R s : ℝ) : chan R s = flowFactor R (s / 2) := by
  unfold chan flowFactor; ring_nf

/-- **F — at the base the uniform channel is the shipped factor.** -/
theorem chan_goldenSq (s : ℝ) : chan goldenSq s = flowFactor φ s := by
  have hφ : 0 ≤ φ := (lt_trans one_pos phi_gt_one).le
  unfold chan flowFactor
  rw [goldenSq_eq_phi_sq, ← Real.rpow_natCast, ← Real.rpow_mul hφ]
  push_cast; ring_nf

/-- The Gaussian radius `2 + √3`. -/
noncomputable def gaussRadius : ℝ := 2 + Real.sqrt 3

theorem gaussRadius_gt_one : 1 < gaussRadius := by
  unfold gaussRadius; have := Real.sqrt_nonneg 3; linarith

/-- The shipped flow with `ρ_η` replaced by `2 + √3`. -/
noncomputable def gaussFlow (s : ℝ) : ℝ :=
  flowFactor φ s * flowFactor gaussRadius s * flowFactor rhoNu s * flowFactor lambdaL s

/-- The **uniform channel flow** over the radii `(goldenSq, 2 + √3, ρ_ν, λ_L)`. -/
noncomputable def uniformFlow (s : ℝ) : ℝ :=
  chan goldenSq s * chan gaussRadius s * chan rhoNu s * chan lambdaL s

/-- **F — the uniform channel flow is the shipped base factor times the other factors at half scale.** -/
theorem uniformFlow_eq (s : ℝ) :
    uniformFlow s = flowFactor φ s * flowFactor gaussRadius (s / 2) * flowFactor rhoNu (s / 2) *
      flowFactor lambdaL (s / 2) := by
  unfold uniformFlow
  rw [chan_goldenSq, chan_eq_flowFactor_half, chan_eq_flowFactor_half, chan_eq_flowFactor_half]

/-! ## §3 — the brackets -/

theorem sqrt3_bracket : (1.7320508 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.7320509 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem gaussRadius_bracket : (3.7320508 : ℝ) < gaussRadius ∧ gaussRadius < 3.7320509 := by
  obtain ⟨h1, h2⟩ := sqrt3_bracket
  unfold gaussRadius; constructor <;> linarith

/-- `zetaFactor (2 + √3) = 4√3 − 6`. -/
theorem zetaFactor_gaussRadius : zetaFactor gaussRadius = 4 * Real.sqrt 3 - 6 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 2 + Real.sqrt 3 := by have := Real.sqrt_nonneg 3; linarith
  unfold zetaFactor gaussRadius
  field_simp
  nlinarith [h3]

/-- **F — `0.1054226 < gaussFlow 1 < 0.1054227`.** -/
theorem gaussFlow_one : (0.1054226 : ℝ) < gaussFlow 1 ∧ gaussFlow 1 < 0.1054227 := by
  have hφ : 0 < φ := lt_trans one_pos phi_gt_one
  have hG : 0 < gaussRadius := lt_trans one_pos gaussRadius_gt_one
  have hν : 0 < rhoNu := lt_trans one_pos rhoNu_gt_one
  have hL : 0 < lambdaL := lt_trans one_pos lambdaL_gt_one
  unfold gaussFlow
  rw [flowFactor_one hφ, flowFactor_one hG, flowFactor_one hν, flowFactor_one hL,
    zetaFactor_gaussRadius]
  obtain ⟨a1, a2⟩ := phi_factor_tight
  obtain ⟨s1, s2⟩ := sqrt3_bracket
  obtain ⟨c1, c2⟩ := nuFactor_tight
  obtain ⟨d1, d2⟩ := lamFactor_tight
  set A := zetaFactor φ
  set C := zetaFactor rhoNu
  set D := zetaFactor lambdaL
  have hB1 : (0.9282032 : ℝ) < 4 * Real.sqrt 3 - 6 := by linarith
  have hB2 : 4 * Real.sqrt 3 - 6 < (0.9282036 : ℝ) := by linarith
  set B := 4 * Real.sqrt 3 - 6
  constructor
  · have h1 : (0.6180339885 * 0.9282032 : ℝ) < A * B := by nlinarith
    have h2 : (0.6180339885 * 0.9282032 * 0.66279699596 : ℝ) < A * B * C := by nlinarith
    have h3 : (0.6180339885 * 0.9282032 * 0.66279699596 * 0.27726685829 : ℝ) < A * B * C * D := by
      nlinarith
    linarith [show (0.1054226 : ℝ) < 0.6180339885 * 0.9282032 * 0.66279699596 * 0.27726685829 by
      norm_num]
  · have h1 : A * B < (0.618033989 * 0.9282036 : ℝ) := by nlinarith
    have h2 : A * B * C < (0.618033989 * 0.9282036 * 0.66279699636 : ℝ) := by nlinarith
    have h3 : A * B * C * D < (0.618033989 * 0.9282036 * 0.66279699636 * 0.27726685953 : ℝ) := by
      nlinarith
    linarith [show (0.618033989 * 0.9282036 * 0.66279699636 * 0.27726685953 : ℝ) < 0.1054227 by
      norm_num]

theorem chan_one (R : ℝ) : chan R 1 = 1 - 1 / R := by
  unfold chan; rw [Real.rpow_neg_one, one_div]

/-- **F — `0.0284302 < uniformFlow 1 < 0.0284303`.** -/
theorem uniformFlow_one : (0.0284302 : ℝ) < uniformFlow 1 ∧ uniformFlow 1 < 0.0284303 := by
  have hφ : 0 < φ := lt_trans one_pos phi_gt_one
  have hν : 0 < rhoNu := lt_trans one_pos rhoNu_gt_one
  have hL : 0 < lambdaL := lt_trans one_pos lambdaL_gt_one
  have hG : 0 < gaussRadius := lt_trans one_pos gaussRadius_gt_one
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hgauss : chan gaussRadius 1 = Real.sqrt 3 - 1 := by
    rw [chan_one]; unfold gaussRadius
    have hpos : 0 < 2 + Real.sqrt 3 := by have := Real.sqrt_nonneg 3; linarith
    field_simp; nlinarith [h3]
  have hbase : chan goldenSq 1 = zetaFactor φ := by
    rw [chan_goldenSq, flowFactor_one hφ]
  unfold uniformFlow
  rw [hbase, hgauss, chan_one, chan_one]
  obtain ⟨a1, a2⟩ := phi_factor_tight
  obtain ⟨s1, s2⟩ := sqrt3_bracket
  obtain ⟨n1, n2⟩ := rhoNu_tight
  obtain ⟨l1, l2⟩ := lambdaL_tight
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
  set C := 1 - 1 / rhoNu
  set D := 1 - 1 / lambdaL
  have hB1 : (0.7320508 : ℝ) < Real.sqrt 3 - 1 := by linarith
  have hB2 : Real.sqrt 3 - 1 < (0.7320509 : ℝ) := by linarith
  set B := Real.sqrt 3 - 1
  constructor
  · have h1 : (0.6180339885 * 0.7320508 : ℝ) < A * B := by nlinarith
    have h2 : (0.6180339885 * 0.7320508 * 0.4193081677 : ℝ) < A * B * C := by nlinarith
    have h3' : (0.6180339885 * 0.7320508 * 0.4193081677 * 0.1498628688 : ℝ) < A * B * C * D := by
      nlinarith
    linarith [show (0.0284302 : ℝ) < 0.6180339885 * 0.7320508 * 0.4193081677 * 0.1498628688 by
      norm_num]
  · have h1 : A * B < (0.618033989 * 0.7320509 : ℝ) := by nlinarith
    have h2 : A * B * C < (0.618033989 * 0.7320509 * 0.4193081681 : ℝ) := by nlinarith
    have h3' : A * B * C * D < (0.618033989 * 0.7320509 * 0.4193081681 * 0.1498628697 : ℝ) := by
      nlinarith
    linarith [show (0.618033989 * 0.7320509 * 0.4193081681 * 0.1498628697 : ℝ) < 0.0284303 by
      norm_num]

/-! ### the weld -/

/-- **F — a lower bound of a uniform channel at `31/32`.** -/
theorem chan_lower {r lo hi c : ℝ} (hlo : 1 < lo) (hrlo : lo < r) (hrhi : r < hi) (hc : 0 < c)
    (hcert : hi ≤ c ^ 32) : 1 - c / lo ≤ chan r (31 / 32) := by
  have hr : 0 < r := by linarith
  have hroot : r ^ (1 / 32 : ℝ) ≤ c := by
    calc r ^ (1 / 32 : ℝ) ≤ (c ^ 32) ^ (1 / 32 : ℝ) :=
          Real.rpow_le_rpow hr.le (by linarith) (by norm_num)
      _ = c := by rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  have hA : r⁻¹ ≤ lo⁻¹ := inv_anti₀ (by linarith) hrlo.le
  have hB : 0 ≤ r ^ (1 / 32 : ℝ) := (Real.rpow_pos_of_pos hr _).le
  unfold chan
  rw [show -(31 / 32 : ℝ) = (-1) + 1 / 32 by norm_num, Real.rpow_add hr, Real.rpow_neg_one]
  have hprod : r⁻¹ * r ^ (1 / 32 : ℝ) ≤ lo⁻¹ * c := mul_le_mul hA hroot hB (by positivity)
  rw [show c / lo = lo⁻¹ * c by ring]
  linarith

/-- **F — an upper bound of a uniform channel at `63/64`.** -/
theorem chan_upper {r lo hi d : ℝ} (hlo : 1 < lo) (hrlo : lo < r) (hrhi : r < hi) (hd : 0 < d)
    (hcert : d ^ 64 ≤ lo) : chan r (63 / 64) ≤ 1 - d / hi := by
  have hr : 0 < r := by linarith
  have hroot : d ≤ r ^ (1 / 64 : ℝ) := by
    calc d = (d ^ 64) ^ (1 / 64 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]; norm_num
      _ ≤ r ^ (1 / 64 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hA : hi⁻¹ ≤ r⁻¹ := inv_anti₀ hr hrhi.le
  unfold chan
  rw [show -(63 / 64 : ℝ) = (-1) + 1 / 64 by norm_num, Real.rpow_add hr, Real.rpow_neg_one]
  have hprod : hi⁻¹ * d ≤ r⁻¹ * r ^ (1 / 64 : ℝ) := mul_le_mul hA hroot hd.le (by positivity)
  rw [show d / hi = hi⁻¹ * d by ring]
  linarith

theorem chan_strictMono {R : ℝ} (hR : 1 < R) : StrictMono (chan R) := by
  intro a b hab
  rw [chan_eq_flowFactor_half, chan_eq_flowFactor_half]
  exact flowFactor_strictMono hR (by linarith)

theorem chan_pos {R s : ℝ} (hR : 1 < R) (hs : 0 < s) : 0 < chan R s := by
  rw [chan_eq_flowFactor_half]; exact (flowFactor_mem hR (by linarith)).1

/-- **F — `0.0980 < gaussFlow ((1 + rungDepth)/2) < 0.1023`.** -/
theorem gaussFlow_weld :
    (0.0980 : ℝ) < gaussFlow ((1 + rungDepth) / 2) ∧ gaussFlow ((1 + rungDepth) / 2) < 0.1023 := by
  obtain ⟨w1, w2⟩ := weld_scale_between
  set s := (1 + rungDepth) / 2
  have hs : 0 < s := by linarith
  obtain ⟨p1, p2⟩ := phi_bracket
  obtain ⟨g1, g2⟩ := gaussRadius_bracket
  obtain ⟨n1, n2⟩ := rhoNu_bracket
  obtain ⟨l1, l2⟩ := lambdaL_bracket
  have a1 := flowFactor_lower (by norm_num) p1 p2 (by norm_num : (0 : ℝ) < 1.0306) (by norm_num)
  have a2 := flowFactor_lower (by norm_num) g1 g2 (by norm_num : (0 : ℝ) < 1.0858) (by norm_num)
  have a3 := flowFactor_lower (by norm_num) n1 n2 (by norm_num : (0 : ℝ) < 1.0346) (by norm_num)
  have a4 := flowFactor_lower (by norm_num) l1 l2 (by norm_num : (0 : ℝ) < 1.0103) (by norm_num)
  have c1 := flowFactor_upper (by norm_num) p1 p2 (by norm_num : (0 : ℝ) < 1.0151) (by norm_num)
  have c2 := flowFactor_upper (by norm_num) g1 g2 (by norm_num : (0 : ℝ) < 1.04201) (by norm_num)
  have c3 := flowFactor_upper (by norm_num) n1 n2 (by norm_num : (0 : ℝ) < 1.0171) (by norm_num)
  have c4 := flowFactor_upper (by norm_num) l1 l2 (by norm_num : (0 : ℝ) < 1.0050) (by norm_num)
  have m1 := flowFactor_strictMono phi_gt_one
  have m2 := flowFactor_strictMono gaussRadius_gt_one
  have m3 := flowFactor_strictMono rhoNu_gt_one
  have m4 := flowFactor_strictMono lambdaL_gt_one
  have b1 : (0.6063 : ℝ) < flowFactor φ s := lt_of_le_of_lt (le_trans (by norm_num) a1) (m1 w1)
  have b2 : (0.9220 : ℝ) < flowFactor gaussRadius s := lt_of_le_of_lt (le_trans (by norm_num) a2) (m2 w1)
  have b3 : (0.6510 : ℝ) < flowFactor rhoNu s := lt_of_le_of_lt (le_trans (by norm_num) a3) (m3 w1)
  have b4 : (0.2694 : ℝ) < flowFactor lambdaL s := lt_of_le_of_lt (le_trans (by norm_num) a4) (m4 w1)
  have d1 : flowFactor φ s < 0.6124 := lt_of_lt_of_le (m1 w2) (le_trans c1 (by norm_num))
  have d2 : flowFactor gaussRadius s < 0.9252 := lt_of_lt_of_le (m2 w2) (le_trans c2 (by norm_num))
  have d3 : flowFactor rhoNu s < 0.6575 := lt_of_lt_of_le (m3 w2) (le_trans c3 (by norm_num))
  have d4 : flowFactor lambdaL s < 0.2746 := lt_of_lt_of_le (m4 w2) (le_trans c4 (by norm_num))
  unfold gaussFlow
  set A := flowFactor φ s
  set B := flowFactor gaussRadius s
  set C := flowFactor rhoNu s
  set D := flowFactor lambdaL s
  constructor
  · have h1 : (0.6063 * 0.9220 : ℝ) < A * B := by nlinarith
    have h2 : (0.6063 * 0.9220 * 0.6510 : ℝ) < A * B * C := by nlinarith
    have h3 : (0.6063 * 0.9220 * 0.6510 * 0.2694 : ℝ) < A * B * C * D := by nlinarith
    linarith [show (0.0980 : ℝ) < 0.6063 * 0.9220 * 0.6510 * 0.2694 by norm_num]
  · have h1 : A * B < (0.6124 * 0.9252 : ℝ) := by nlinarith
    have h2 : A * B * C < (0.6124 * 0.9252 * 0.6575 : ℝ) := by nlinarith
    have h3 : A * B * C * D < (0.6124 * 0.9252 * 0.6575 * 0.2746 : ℝ) := by nlinarith
    linarith [show (0.6124 * 0.9252 * 0.6575 * 0.2746 : ℝ) < 0.1023 by norm_num]

/-- **F — `0.0259 < uniformFlow ((1 + rungDepth)/2) < 0.0274`.** -/
theorem uniformFlow_weld :
    (0.0259 : ℝ) < uniformFlow ((1 + rungDepth) / 2) ∧ uniformFlow ((1 + rungDepth) / 2) < 0.0274 := by
  obtain ⟨w1, w2⟩ := weld_scale_between
  set s := (1 + rungDepth) / 2
  have hs : 0 < s := by linarith
  obtain ⟨p1, p2⟩ := phi_bracket
  obtain ⟨g1, g2⟩ := gaussRadius_bracket
  obtain ⟨n1, n2⟩ := rhoNu_bracket
  obtain ⟨l1, l2⟩ := lambdaL_bracket
  have a1 := flowFactor_lower (by norm_num) p1 p2 (by norm_num : (0 : ℝ) < 1.0306) (by norm_num)
  have a2 := chan_lower (by norm_num) g1 g2 (by norm_num : (0 : ℝ) < 1.04202) (by norm_num)
  have a3 := chan_lower (by norm_num) n1 n2 (by norm_num : (0 : ℝ) < 1.01715) (by norm_num)
  have a4 := chan_lower (by norm_num) l1 l2 (by norm_num : (0 : ℝ) < 1.00511) (by norm_num)
  have c1 := flowFactor_upper (by norm_num) p1 p2 (by norm_num : (0 : ℝ) < 1.0151) (by norm_num)
  have c2 := chan_upper (by norm_num) g1 g2 (by norm_num : (0 : ℝ) < 1.02079) (by norm_num)
  have c3 := chan_upper (by norm_num) n1 n2 (by norm_num : (0 : ℝ) < 1.00852) (by norm_num)
  have c4 := chan_upper (by norm_num) l1 l2 (by norm_num : (0 : ℝ) < 1.00253) (by norm_num)
  have m1 := flowFactor_strictMono phi_gt_one
  have m2 := chan_strictMono gaussRadius_gt_one
  have m3 := chan_strictMono rhoNu_gt_one
  have m4 := chan_strictMono lambdaL_gt_one
  have b1 : (0.6063 : ℝ) < flowFactor φ s := lt_of_le_of_lt (le_trans (by norm_num) a1) (m1 w1)
  have b2 : (0.7207 : ℝ) < chan gaussRadius s := lt_of_le_of_lt (le_trans (by norm_num) a2) (m2 w1)
  have b3 : (0.4093 : ℝ) < chan rhoNu s := lt_of_le_of_lt (le_trans (by norm_num) a3) (m3 w1)
  have b4 : (0.1453 : ℝ) < chan lambdaL s := lt_of_le_of_lt (le_trans (by norm_num) a4) (m4 w1)
  have d1 : flowFactor φ s < 0.6124 := lt_of_lt_of_le (m1 w2) (le_trans c1 (by norm_num))
  have d2 : chan gaussRadius s < 0.7265 := lt_of_lt_of_le (m2 w2) (le_trans c2 (by norm_num))
  have d3 : chan rhoNu s < 0.4147 := lt_of_lt_of_le (m3 w2) (le_trans c3 (by norm_num))
  have d4 : chan lambdaL s < 0.1483 := lt_of_lt_of_le (m4 w2) (le_trans c4 (by norm_num))
  unfold uniformFlow
  rw [chan_goldenSq]
  set A := flowFactor φ s
  set B := chan gaussRadius s
  set C := chan rhoNu s
  set D := chan lambdaL s
  constructor
  · have h1 : (0.6063 * 0.7207 : ℝ) < A * B := by nlinarith
    have h2 : (0.6063 * 0.7207 * 0.4093 : ℝ) < A * B * C := by nlinarith
    have h3 : (0.6063 * 0.7207 * 0.4093 * 0.1453 : ℝ) < A * B * C * D := by nlinarith
    linarith [show (0.0259 : ℝ) < 0.6063 * 0.7207 * 0.4093 * 0.1453 by norm_num]
  · have h1 : A * B < (0.6124 * 0.7265 : ℝ) := by nlinarith
    have h2 : A * B * C < (0.6124 * 0.7265 * 0.4147 : ℝ) := by nlinarith
    have h3 : A * B * C * D < (0.6124 * 0.7265 * 0.4147 * 0.1483 : ℝ) := by nlinarith
    linarith [show (0.6124 * 0.7265 * 0.4147 * 0.1483 : ℝ) < 0.0274 by norm_num]

/-! ## §4 — capstone -/

/-- **F (capstone) — the uniform channel flow is bracketed.**
(i) The systole is the log of the base level's over-extension radius, and a length `κ · log R` giving
the systole there has `κ = 1`; the base's determinant-one square has length `2 · systole`.
(ii) The even-rank products have determinant `1` at every power; the base and Gaussian products have
determinant `(−1)^k`.
(iii) The uniform channel flow is the shipped base factor times the other levels' shipped factors at half
scale.
(iv) `gaussFlow 1 ∈ (0.1054226, 0.1054227)`, `uniformFlow 1 ∈ (0.0284302, 0.0284303)`,
`gaussFlow` at the weld `∈ (0.0980, 0.1023)`, `uniformFlow` at the weld `∈ (0.0259, 0.0274)`. -/
theorem the_uniform_channel_flow_is_bracketed :
    (RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.systole =
        Real.log goldenSq ∧
      (∀ κ : ℝ, κ * Real.log goldenSq =
        RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.systole → κ = 1) ∧
      Real.log (goldenSq ^ 2) =
        2 * RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.systole) ∧
    (∀ k : ℕ, (coxA2 ^ k).det = 1 ∧ (coxD4 ^ k).det = 1 ∧ (coxE10 ^ k).det = 1) ∧
    (∀ k : ℕ, (w1 ^ k).det = (-1) ^ k ∧ (w2 ^ k).det = (-1) ^ k) ∧
    (∀ s : ℝ, uniformFlow s = flowFactor φ s * flowFactor gaussRadius (s / 2) *
      flowFactor rhoNu (s / 2) * flowFactor lambdaL (s / 2)) ∧
    ((0.1054226 : ℝ) < gaussFlow 1 ∧ gaussFlow 1 < 0.1054227) ∧
    ((0.0284302 : ℝ) < uniformFlow 1 ∧ uniformFlow 1 < 0.0284303) ∧
    ((0.0980 : ℝ) < gaussFlow ((1 + rungDepth) / 2) ∧ gaussFlow ((1 + rungDepth) / 2) < 0.1023) ∧
    ((0.0259 : ℝ) < uniformFlow ((1 + rungDepth) / 2) ∧ uniformFlow ((1 + rungDepth) / 2) < 0.0274) :=
  ⟨⟨systole_eq_log_goldenSq, the_length_coefficient_is_one, closing_square_length⟩,
   even_levels_close_at_once, fun k => ⟨(odd_levels_close_at_two k).1, (odd_levels_close_at_two k).2.1⟩,
   uniformFlow_eq, gaussFlow_one, uniformFlow_one, gaussFlow_weld, uniformFlow_weld⟩

#print axioms systole_eq_log_goldenSq
#print axioms the_length_coefficient_is_one
#print axioms closing_square_length
#print axioms even_levels_close_at_once
#print axioms odd_levels_close_at_two
#print axioms chan_goldenSq
#print axioms uniformFlow_eq
#print axioms gaussFlow_one
#print axioms uniformFlow_one
#print axioms chan_lower
#print axioms chan_upper
#print axioms gaussFlow_weld
#print axioms uniformFlow_weld
#print axioms the_uniform_channel_flow_is_bracketed

end RET.Convergence.TheUniformChannelFlowIsBracketed
