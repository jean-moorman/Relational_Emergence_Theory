/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheTotalIsTheHeatFlowsLimit — as `t → 0⁺` the heat family converges locally uniformly to its
  `t = 0` member, so every node of the total is a limit of nodes of the positive-time members

## §1 — the heat gap

For `R : ℝ` and `t : ℝ` let

  > `heatGap R t := ∫ (e^{t v²} − 1) · e^{R|v|} · |endsClearedKernel v| dv`

(integrable for every `R`, `t`: `heatGap_integrand_integrable`). For `t ≥ 0` and `|Im z| ≤ R`,

  > `‖heatFamily t z − heatFamily 0 z‖ ≤ heatGap R t` (`heatFamily_sub_norm_le`),

using `‖cos w‖ ≤ e^{|Im w|}`. Dominating the integrand by `e^{v²} e^{R|v|} |endsClearedKernel v|`
for `0 < t < 1`, dominated convergence gives `heatGap R t → 0` as `t → 0⁺` (`heatGap_tendsto`).

## §2 — locally uniform convergence

Every `z` has the neighbourhood `ball z 1`, on which `|Im| ≤ |Im z| + 1`; hence
`heatFamily t → heatFamily 0` locally uniformly on `ℂ` as `t → 0⁺`
(`heatFamily_tendstoLocallyUniformly`).

## §3 — the `t = 0` member is not locally zero

`heatFamily 0 (i/2) = −1` (`heatFamily_zero_at_the_ends`), since `¼ + (i/2)² = 0`. By the identity
theorem on the connected `ℂ`, `heatFamily 0` is not identically zero near any point
(`heatFamily_zero_not_locally_zero`).

## §4 — nodes of the total are limits of heat nodes

By `ZerosOfALimitAreLimitsOfZeros`, every zero `z₀` of `heatFamily 0` has, for every `ε > 0` and all
sufficiently small `t > 0`, a zero of `heatFamily t` in `ball z₀ ε`
(`nodes_of_the_total_are_limits_of_heat_nodes`). Hence if every positive-time member has only real
zeros, so does `heatFamily 0`, and Mathlib's `RiemannHypothesis` follows
(`riemannHypothesis_of_the_positive_heat_welds`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheHeatFamilyOfTheTotal
import RET.Convergence.ZerosOfALimitAreLimitsOfZeros
import Mathlib

namespace RET.Convergence.TheTotalIsTheHeatFlowsLimit

open Complex MeasureTheory Filter Topology Set Metric
open RET.Convergence.TheEndsClearedWeldKernel (endsClearedKernel)
open RET.Convergence.TheHeatFamilyOfTheTotal
open RET.Convergence.ZerosOfALimitAreLimitsOfZeros (zeros_of_the_limit_are_limits_of_zeros)

/-! ## §1 — the heat gap -/

/-- The integrand of the heat gap. -/
noncomputable def heatGapIntegrand (R t v : ℝ) : ℝ :=
  (Real.exp (t * v ^ 2) - 1) * Real.exp (R * |v|) * |endsClearedKernel v|

/-- **The heat gap**: the weighted kernel mass separating the member at `t` from the member at `0`. -/
noncomputable def heatGap (R t : ℝ) : ℝ := ∫ v : ℝ, heatGapIntegrand R t v

/-- **F — the heat gap integrand is integrable.** -/
theorem heatGap_integrand_integrable (R t : ℝ) : Integrable (heatGapIntegrand R t) := by
  refine ((weighted_kernel_integrable t R).sub (weighted_kernel_integrable 0 R)).congr
    (Eventually.of_forall fun v => ?_)
  simp only [Pi.sub_apply, heatGapIntegrand, zero_mul, Real.exp_zero]
  ring

/-- **F — every heat-family integrand is integrable.** -/
theorem heat_integrand_integrable (t : ℝ) (z : ℂ) :
    Integrable (fun v : ℝ =>
      ((Real.exp (t * v ^ 2) * endsClearedKernel v : ℝ) : ℂ) * Complex.cos (z * v)) := by
  have hc := endsClearedKernel_continuous
  exact (heatProfile_dominated t).2 |z.im| |>.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun v => trig_bound0 (f := heatProfile t) z v (norm_cos_le _))

theorem one_le_exp_heat {t : ℝ} (ht : 0 ≤ t) (v : ℝ) : 1 ≤ Real.exp (t * v ^ 2) :=
  Real.one_le_exp (by positivity)

/-- **F — the pointwise bound on the difference of the integrands.** -/
theorem heat_difference_integrand_bound {t R : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : |z.im| ≤ R) (v : ℝ) :
    ‖((Real.exp (t * v ^ 2) * endsClearedKernel v : ℝ) : ℂ) * Complex.cos (z * v) -
      ((Real.exp (0 * v ^ 2) * endsClearedKernel v : ℝ) : ℂ) * Complex.cos (z * v)‖ ≤
      heatGapIntegrand R t v := by
  have e : ((Real.exp (t * v ^ 2) * endsClearedKernel v : ℝ) : ℂ) * Complex.cos (z * v) -
      ((Real.exp (0 * v ^ 2) * endsClearedKernel v : ℝ) : ℂ) * Complex.cos (z * v) =
      (((Real.exp (t * v ^ 2) - 1) * endsClearedKernel v : ℝ) : ℂ) * Complex.cos (z * v) := by
    simp only [zero_mul, Real.exp_zero]
    push_cast
    ring
  have h1 : 0 ≤ Real.exp (t * v ^ 2) - 1 := sub_nonneg.mpr (one_le_exp_heat ht v)
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
  have hC := norm_cos_le (z * v)
  rw [im_mul_ofReal_abs] at hC
  have hC' : ‖Complex.cos (z * v)‖ ≤ Real.exp (R * |v|) :=
    hC.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz (abs_nonneg v)))
  have hk := abs_nonneg (endsClearedKernel v)
  unfold heatGapIntegrand
  calc (Real.exp (t * v ^ 2) - 1) * |endsClearedKernel v| * ‖Complex.cos (z * v)‖
      ≤ (Real.exp (t * v ^ 2) - 1) * |endsClearedKernel v| * Real.exp (R * |v|) := by gcongr
    _ = _ := by ring

/-- **F — on `|Im z| ≤ R`, the member at `t ≥ 0` is within the heat gap of the member at `0`.** -/
theorem heatFamily_sub_norm_le {t R : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : |z.im| ≤ R) :
    ‖heatFamily t z - heatFamily 0 z‖ ≤ heatGap R t := by
  unfold heatFamily heatGap
  rw [← integral_sub (heat_integrand_integrable t z) (heat_integrand_integrable 0 z)]
  exact norm_integral_le_of_norm_le (heatGap_integrand_integrable R t)
    (Eventually.of_forall fun v => heat_difference_integrand_bound ht hz v)

/-- **F — the heat gap closes as `t → 0⁺`.** -/
theorem heatGap_tendsto (R : ℝ) : Tendsto (heatGap R) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc := endsClearedKernel_continuous
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := 𝓝[>] (0 : ℝ))
    (F := fun t v => heatGapIntegrand R t v) (f := fun _ => (0 : ℝ))
    (fun v => Real.exp (1 * v ^ 2) * Real.exp (R * |v|) * |endsClearedKernel v|)
    (Eventually.of_forall fun t =>
      Continuous.aestronglyMeasurable (by unfold heatGapIntegrand; fun_prop))
    (by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      refine Eventually.of_forall fun v => ?_
      have ht0 : 0 ≤ t := ht.1.le
      have h1 : 0 ≤ Real.exp (t * v ^ 2) - 1 := sub_nonneg.mpr (one_le_exp_heat ht0 v)
      have h2 : Real.exp (t * v ^ 2) ≤ Real.exp (1 * v ^ 2) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2.le (sq_nonneg v))
      have hk := abs_nonneg (endsClearedKernel v)
      have hE := Real.exp_pos (R * |v|)
      unfold heatGapIntegrand
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
      linarith)
    (weighted_kernel_integrable 1 R)
    (Eventually.of_forall fun v => by
      have hcont : Continuous (fun t : ℝ => heatGapIntegrand R t v) := by
        unfold heatGapIntegrand; fun_prop
      have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [heatGapIntegrand] using this)
  rw [integral_zero] at h
  exact h

/-! ## §2 — locally uniform convergence -/

/-- **F — the heat family converges locally uniformly on `ℂ` to its `t = 0` member as `t → 0⁺`.** -/
theorem heatFamily_tendstoLocallyUniformly :
    TendstoLocallyUniformlyOn (fun t => heatFamily t) (heatFamily 0) (𝓝[>] (0 : ℝ)) Set.univ := by
  rw [tendstoLocallyUniformlyOn_univ, Metric.tendstoLocallyUniformly_iff]
  intro ε hε x
  refine ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_order.1 (heatGap_tendsto (|x.im| + 1))).2 ε hε] with t ht hδ y hy
  rw [dist_eq_norm, norm_sub_rev]
  exact (heatFamily_sub_norm_le (mem_Ioi.mp ht).le (abs_im_le_of_mem_ball hy)).trans_lt hδ

/-! ## §3 — the `t = 0` member is not locally zero -/

/-- **F — at `z = i/2` the `t = 0` member is `−1`.** -/
theorem heatFamily_zero_at_the_ends : heatFamily 0 (I / 2) = -1 := by
  rw [heatFamily_zero_eq]
  have h : (1 / 4 + (I / 2) ^ 2 : ℂ) = 0 := by linear_combination (1 / 4 : ℂ) * I_sq
  rw [h, zero_mul, zero_sub]

/-- **F — the `t = 0` member is not identically zero near any point.** -/
theorem heatFamily_zero_not_locally_zero (z₀ : ℂ) : ¬ ∀ᶠ z in 𝓝 z₀, heatFamily 0 z = 0 := by
  intro h
  have hA : AnalyticOnNhd ℂ (heatFamily 0) Set.univ :=
    fun w _ => (heatFamily_differentiable 0).analyticAt w
  have hEq := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ z₀) h
  have := hEq (mem_univ (I / 2))
  rw [heatFamily_zero_at_the_ends, Pi.zero_apply] at this
  norm_num at this

/-! ## §4 — nodes of the total are limits of heat nodes -/

/-- **F — every zero of the `t = 0` member is a limit of zeros of the positive-time members.** -/
theorem nodes_of_the_total_are_limits_of_heat_nodes {z₀ : ℂ} (h0 : heatFamily 0 z₀ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ z ∈ Metric.ball z₀ ε, heatFamily t z = 0 :=
  zeros_of_the_limit_are_limits_of_zeros isOpen_univ
    (Eventually.of_forall fun t => (heatFamily_differentiable t).differentiableOn)
    (heatFamily_differentiable 0).differentiableOn heatFamily_tendstoLocallyUniformly
    (mem_univ z₀) h0 (heatFamily_zero_not_locally_zero z₀) hε

/-- **F — if every positive-time member has only real zeros, so does the `t = 0` member.** -/
theorem real_nodes_of_the_positive_heat_welds
    (h : ∀ t : ℝ, 0 < t → ∀ z : ℂ, heatFamily t z = 0 → z.im = 0) :
    ∀ z : ℂ, heatFamily 0 z = 0 → z.im = 0 := by
  intro z₀ h0
  by_contra hne
  have hpos : 0 < |z₀.im| := abs_pos.mpr hne
  obtain ⟨t, ⟨z, hz, hz0⟩, ht⟩ :=
    ((nodes_of_the_total_are_limits_of_heat_nodes h0 hpos).and self_mem_nhdsWithin).exists
  have him : z.im = 0 := h t ht z hz0
  have hd : |(z₀ - z).im| ≤ ‖z₀ - z‖ := Complex.abs_im_le_norm _
  rw [Complex.sub_im, him, sub_zero] at hd
  rw [mem_ball, dist_eq_norm, norm_sub_rev] at hz
  linarith

/-- **F — real zeros of every positive-time member give Mathlib's `RiemannHypothesis`.** -/
theorem riemannHypothesis_of_the_positive_heat_welds
    (h : ∀ t : ℝ, 0 < t → ∀ z : ℂ, heatFamily t z = 0 → z.im = 0) : RiemannHypothesis :=
  riemannHypothesis_of_the_real_heat_nodes (real_nodes_of_the_positive_heat_welds h)

/-- **F (capstone) — THE TOTAL IS THE HEAT FLOW'S LIMIT.** As `t → 0⁺` the heat family converges
locally uniformly on `ℂ` to its `t = 0` member; that member is not identically zero near any point;
each of its zeros is, for every `ε > 0`, within `ε` of a zero of every sufficiently-small-positive-time
member; and real zeros of all positive-time members give `RiemannHypothesis`. -/
theorem the_total_is_the_heat_flows_limit :
    TendstoLocallyUniformlyOn (fun t => heatFamily t) (heatFamily 0) (𝓝[>] (0 : ℝ)) Set.univ ∧
    (∀ z₀ : ℂ, ¬ ∀ᶠ z in 𝓝 z₀, heatFamily 0 z = 0) ∧
    (∀ z₀ : ℂ, heatFamily 0 z₀ = 0 → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ z ∈ Metric.ball z₀ ε, heatFamily t z = 0) ∧
    ((∀ t : ℝ, 0 < t → ∀ z : ℂ, heatFamily t z = 0 → z.im = 0) → RiemannHypothesis) :=
  ⟨heatFamily_tendstoLocallyUniformly, heatFamily_zero_not_locally_zero,
    fun _ h0 _ hε => nodes_of_the_total_are_limits_of_heat_nodes h0 hε,
    riemannHypothesis_of_the_positive_heat_welds⟩

/-! ## Axiom footprint -/

#print axioms heatGap_integrand_integrable
#print axioms heatFamily_sub_norm_le
#print axioms heatGap_tendsto
#print axioms heatFamily_tendstoLocallyUniformly
#print axioms heatFamily_zero_at_the_ends
#print axioms heatFamily_zero_not_locally_zero
#print axioms nodes_of_the_total_are_limits_of_heat_nodes
#print axioms real_nodes_of_the_positive_heat_welds
#print axioms riemannHypothesis_of_the_positive_heat_welds
#print axioms the_total_is_the_heat_flows_limit

end RET.Convergence.TheTotalIsTheHeatFlowsLimit
