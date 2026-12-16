/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheLeadingFoldIsASquareAndTheBedrockFibreCarries — at every height the first fold-depth weight that
  can be nonzero is nonnegative, and where the reading vanishes to order `m` at the mediator it is the
  square of the reading's `m`-th derivative over `m!`; the kernel is negative everywhere, so along the
  fibre at height `0` every weight is nonnegative; and the bridge's density over the pair sum is
  signed at every height where the mediator reads Nothing

## §1 — the leading fold

If the weights below depth `m` vanish at height `t`, the depth-`m` weight is nonnegative
(`leading_foldWeight_nonneg`). If the reading's derivatives below order `m` vanish at `t`, the weights
below depth `m` vanish and the depth-`m` weight is `‖Ξ⁽ᵐ⁾(t)‖² / (m!)²`
(`leading_foldWeight_is_a_square`).

## §2 — the bedrock fibre

The ends-cleared kernel is negative at every point (`endsClearedKernel_neg`), so the product of the
kernel over a pair is positive and every weight at height `0` is nonnegative
(`foldWeight_nonneg_at_the_bedrock`).

## §3 — the bridge's density over the pair sum

`bridgeDensity t a := ∫ u, K u · K (a − u) · cos(t(2u − a))`. The fibre magnitude is the bridge
`cosh(δa)` integrated against it (`the_fibre_magnitude_is_the_bridge_on_the_density`). Where the
mediator reads Nothing, `Ξ t = 0`, the density takes a negative value
(`the_bridge_density_is_signed_at_a_node`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheFibreMagnitudeIsTheBridgeAtTheMediator
import Mathlib

namespace RET.Convergence.TheLeadingFoldIsASquareAndTheBedrockFibreCarries

open Complex MeasureTheory Filter Topology
open RET.Convergence.TheEndsClearedWeldKernel (endsClearedKernel)
open RET.Convergence.TheHeatFamilyOfTheTotal (heatFamily)
open RET.Convergence.TheFibreMagnitudeIsTheBridgeAtTheMediator
  (foldWeight the_fibre_magnitude_is_the_bridge the_fibre_magnitude_is_the_fold_series
    foldWeight_zero kernel_weight_integrable cosh_le_exp_abs)

/-! ## §1 — the leading fold -/

/-- A series `Σ c n δ^(2n)` whose coefficients below `m` vanish, divided by `δ^(2m)`, tends to `c m`
as `δ → 0`, `δ ≠ 0`. -/
theorem tendsto_div_of_even_series {c : ℕ → ℝ} {F : ℝ → ℝ}
    (hF : ∀ δ, HasSum (fun n => c n * δ ^ (2 * n)) (F δ)) (m : ℕ) (h : ∀ k < m, c k = 0) :
    Tendsto (fun δ => F δ / δ ^ (2 * m)) (𝓝[≠] 0) (𝓝 (c m)) := by
  have hshift : ∀ δ, HasSum (fun j : ℕ => c (j + m) * δ ^ (2 * (j + m))) (F δ) := by
    intro δ
    have := (hasSum_nat_add_iff' m).mpr (hF δ)
    rwa [Finset.sum_eq_zero (fun i hi => by rw [h i (Finset.mem_range.mp hi), zero_mul]),
      sub_zero] at this
  have hGeq : ∀ δ : ℝ, δ ≠ 0 → F δ / δ ^ (2 * m) = ∑' j : ℕ, c (j + m) * (δ ^ 2) ^ j := by
    intro δ hδ
    have hp : δ ^ (2 * m) ≠ 0 := pow_ne_zero _ hδ
    have h1 := (hshift δ).div_const (δ ^ (2 * m))
    have h2 : (fun j : ℕ => c (j + m) * δ ^ (2 * (j + m)) / δ ^ (2 * m)) =
        fun j : ℕ => c (j + m) * (δ ^ 2) ^ j := by
      funext j
      rw [mul_add, pow_add, ← mul_assoc, mul_div_cancel_right₀ _ hp, pow_mul]
    rw [h2] at h1
    exact h1.tsum_eq.symm
  have hsum : Summable (fun j : ℕ => |c (j + m)| * (1 / 4 : ℝ) ^ j) := by
    have h1 := ((hshift (1 / 2)).summable).abs.mul_right ((4 : ℝ) ^ m)
    refine h1.congr fun j => ?_
    have e : ((1 : ℝ) / 2) ^ (2 * (j + m)) * 4 ^ m = (1 / 4) ^ j := by
      rw [pow_mul, pow_add, mul_assoc, ← mul_pow]
      norm_num
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2) ^ (2 * (j + m))), mul_assoc, e]
  have hcont : ContinuousOn (fun δ : ℝ => ∑' j : ℕ, c (j + m) * (δ ^ 2) ^ j)
      (Set.Icc (-(1 / 2)) (1 / 2)) := by
    refine continuousOn_tsum (fun j => (by fun_prop : Continuous fun δ : ℝ =>
      c (j + m) * (δ ^ 2) ^ j).continuousOn) hsum fun j δ hδ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (sq_nonneg δ) j)]
    have hδ2 : δ ^ 2 ≤ 1 / 4 := by nlinarith [hδ.1, hδ.2]
    gcongr
  have hG0 : (∑' j : ℕ, c (j + m) * ((0 : ℝ) ^ 2) ^ j) = c m := by
    rw [tsum_eq_single 0 (fun j hj => by simp [hj])]
    simp
  have hcat := hcont.continuousAt
    (Icc_mem_nhds (show (-(1 / 2) : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num))
  have hT : Tendsto (fun δ : ℝ => ∑' j : ℕ, c (j + m) * (δ ^ 2) ^ j) (𝓝[≠] 0) (𝓝 (c m)) := by
    rw [← hG0]
    exact hcat.tendsto.mono_left nhdsWithin_le_nhds
  refine hT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (hGeq δ hδ).symm

/-- **F — the leading fold weight is nonnegative**: if the weights below depth `m` vanish at height
`t`, the depth-`m` weight is nonnegative. -/
theorem leading_foldWeight_nonneg (t : ℝ) (m : ℕ) (h : ∀ k < m, foldWeight k t = 0) :
    0 ≤ foldWeight m t := by
  have hT := tendsto_div_of_even_series
    (F := fun δ : ℝ => ‖heatFamily 0 ((t : ℂ) - (δ : ℂ) * I)‖ ^ 2)
    (the_fibre_magnitude_is_the_fold_series t) m h
  exact ge_of_tendsto hT (Eventually.of_forall fun δ =>
    div_nonneg (sq_nonneg _) ((even_two_mul m).pow_nonneg δ))

/-- The Taylor coefficients of the reading at height `t`, from order `m` on. -/
noncomputable def tailCoeff (t : ℝ) (m j : ℕ) : ℂ :=
  ((j + m).factorial : ℂ)⁻¹ * iteratedDeriv (j + m) (heatFamily 0) (t : ℂ)

/-- The Taylor series of the reading at height `t`, from order `m` on, divided by `w^m`. -/
noncomputable def tailSeries (t : ℝ) (m : ℕ) (w : ℂ) : ℂ := ∑' j : ℕ, tailCoeff t m j * w ^ j

/-- Where the derivatives below order `m` vanish, the reading is `w^m` times the tail series. -/
theorem heatFamily_eq_tail (t : ℝ) (m : ℕ)
    (h : ∀ k < m, iteratedDeriv k (heatFamily 0) (t : ℂ) = 0) (w : ℂ) :
    heatFamily 0 ((t : ℂ) + w) = w ^ m * tailSeries t m w := by
  have hT := Complex.hasSum_taylorSeries_of_entire
    (RET.Convergence.TheHeatFamilyOfTheTotal.heatFamily_differentiable 0) (t : ℂ) ((t : ℂ) + w)
  have hs := (hasSum_nat_add_iff' m).mpr hT
  rw [Finset.sum_eq_zero (fun i hi => by simp [h i (Finset.mem_range.mp hi)]), sub_zero] at hs
  have e : (fun j : ℕ => ((j + m).factorial : ℂ)⁻¹ • ((t : ℂ) + w - t) ^ (j + m) •
      iteratedDeriv (j + m) (heatFamily 0) (t : ℂ)) = fun j => w ^ m * (tailCoeff t m j * w ^ j) := by
    funext j
    simp only [smul_eq_mul, tailCoeff, add_sub_cancel_left, pow_add]
    ring
  rw [e] at hs
  exact hs.tsum_eq.symm.trans tsum_mul_left

/-- The tail series is continuous at `0`. -/
theorem tailSeries_continuousAt (t : ℝ) (m : ℕ) : ContinuousAt (tailSeries t m) 0 := by
  have hT := Complex.hasSum_taylorSeries_of_entire
    (RET.Convergence.TheHeatFamilyOfTheTotal.heatFamily_differentiable 0) (t : ℂ) ((t : ℂ) + 1)
  have hb : Summable (fun j : ℕ => ‖tailCoeff t m j‖) := by
    have h1 := (summable_nat_add_iff m).mpr (summable_norm_iff.mpr hT.summable)
    refine h1.congr fun j => ?_
    simp [tailCoeff, smul_eq_mul]
  have hc : ContinuousOn (tailSeries t m) (Metric.closedBall 0 1) := by
    refine continuousOn_tsum (fun j => (by fun_prop : Continuous fun w : ℂ =>
      tailCoeff t m j * w ^ j).continuousOn) hb fun j w hw => ?_
    have hw' : ‖w‖ ≤ 1 := by simpa using hw
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw')
  exact hc.continuousAt (Metric.closedBall_mem_nhds 0 one_pos)

/-- At `0` the tail series is the `m`-th Taylor coefficient. -/
theorem tailSeries_zero (t : ℝ) (m : ℕ) :
    tailSeries t m 0 = iteratedDeriv m (heatFamily 0) (t : ℂ) / (m.factorial : ℂ) := by
  unfold tailSeries
  rw [tsum_eq_single 0 (fun j hj => by simp [hj])]
  simp [tailCoeff, div_eq_inv_mul]

/-- Where the derivatives below order `m` vanish, `‖Ξ(t − δi)‖² / δ^(2m) → ‖Ξ⁽ᵐ⁾(t)‖² / (m!)²`. -/
theorem tendsto_fibre_magnitude_div (t : ℝ) (m : ℕ)
    (h : ∀ k < m, iteratedDeriv k (heatFamily 0) (t : ℂ) = 0) :
    Tendsto (fun δ : ℝ => ‖heatFamily 0 ((t : ℂ) - (δ : ℂ) * I)‖ ^ 2 / δ ^ (2 * m)) (𝓝[≠] 0)
      (𝓝 (‖iteratedDeriv m (heatFamily 0) (t : ℂ)‖ ^ 2 / ((m.factorial : ℝ) ^ 2))) := by
  have hc : Tendsto (fun δ : ℝ => -(δ : ℂ) * I) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun δ : ℝ => -(δ : ℂ) * I) := by fun_prop
    simpa using this.tendsto 0
  have hg := (((tailSeries_continuousAt t m).tendsto.comp hc).norm).pow 2
  rw [tailSeries_zero, norm_div, Complex.norm_natCast, div_pow] at hg
  refine (hg.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : δ ≠ 0 := hδ
  show ‖tailSeries t m (-(δ : ℂ) * I)‖ ^ 2 =
    ‖heatFamily 0 ((t : ℂ) - (δ : ℂ) * I)‖ ^ 2 / δ ^ (2 * m)
  have e1 : (t : ℂ) - (δ : ℂ) * I = (t : ℂ) + (-(δ : ℂ) * I) := by ring
  have hn : ‖-(δ : ℂ) * I‖ = |δ| := by simp
  have he : |δ| ^ (m * 2) = δ ^ (2 * m) := by rw [mul_comm m 2, pow_mul, sq_abs, ← pow_mul]
  rw [e1, heatFamily_eq_tail t m h, norm_mul, norm_pow, hn, mul_pow, ← pow_mul, he]
  field_simp

/-- **F — the leading fold is a square**: if the reading's derivatives below order `m` vanish at `t`,
the weights below depth `m` vanish and the depth-`m` weight is `‖Ξ⁽ᵐ⁾(t)‖² / (m!)²`. -/
theorem leading_foldWeight_is_a_square (t : ℝ) (m : ℕ)
    (h : ∀ k < m, iteratedDeriv k (heatFamily 0) (t : ℂ) = 0) :
    (∀ k < m, foldWeight k t = 0) ∧
    foldWeight m t = ‖iteratedDeriv m (heatFamily 0) (t : ℂ)‖ ^ 2 / ((m.factorial : ℝ) ^ 2) := by
  have hS := tendsto_fibre_magnitude_div t m h
  have hF := the_fibre_magnitude_is_the_fold_series t
  have hlow : ∀ k < m, foldWeight k t = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hT := tendsto_div_of_even_series
        (F := fun δ : ℝ => ‖heatFamily 0 ((t : ℂ) - (δ : ℂ) * I)‖ ^ 2) hF k
        (fun j hj => ih j hj (hj.trans hk))
      have h0 : Tendsto (fun δ : ℝ => δ ^ (2 * (m - k))) (𝓝[≠] 0) (𝓝 0) := by
        have : Tendsto (fun δ : ℝ => δ ^ (2 * (m - k))) (𝓝 0) (𝓝 ((0 : ℝ) ^ (2 * (m - k)))) :=
          (continuous_pow _).tendsto 0
        rw [zero_pow (by omega)] at this
        exact this.mono_left nhdsWithin_le_nhds
      have hT2 := h0.mul hS
      rw [zero_mul] at hT2
      refine tendsto_nhds_unique hT (hT2.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ' : δ ≠ 0 := hδ
      have e : 2 * m = 2 * (m - k) + 2 * k := by omega
      show δ ^ (2 * (m - k)) * (‖heatFamily 0 ((t : ℂ) - (δ : ℂ) * I)‖ ^ 2 / δ ^ (2 * m)) =
        ‖heatFamily 0 ((t : ℂ) - (δ : ℂ) * I)‖ ^ 2 / δ ^ (2 * k)
      rw [e, pow_add]
      field_simp
  exact ⟨hlow, tendsto_nhds_unique (tendsto_div_of_even_series
    (F := fun δ : ℝ => ‖heatFamily 0 ((t : ℂ) - (δ : ℂ) * I)‖ ^ 2) hF m hlow) hS⟩

/-! ## §2 — the bedrock fibre -/

open RET.Convergence.TheEndsClearedWeldKernel (term term2 rate rate_pos summable_term
  summable_term2 endsClearedKernel_eq_series) in
/-- **F — the ends-cleared kernel is negative at every point.** -/
theorem endsClearedKernel_neg (v : ℝ) : endsClearedKernel v < 0 := by
  rw [endsClearedKernel_eq_series]
  have hsum : Summable (fun n => term n |v| *
      (6 * rate n * Real.exp (2 * |v|) - 4 * rate n ^ 2 * Real.exp (2 * |v|) ^ 2)) := by
    refine (((summable_term |v|).div_const 4).sub (summable_term2 |v|)).congr fun n => ?_
    unfold term term2 RET.Convergence.TheEndsClearedWeldKernel.slope
    ring
  have hneg : ∀ n, term n |v| *
      (6 * rate n * Real.exp (2 * |v|) - 4 * rate n ^ 2 * Real.exp (2 * |v|) ^ 2) < 0 := by
    intro n
    have ht : 0 < term n |v| := by unfold term; positivity
    have hr : Real.pi ≤ rate n := by
      unfold rate
      have : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      nlinarith [Real.pi_pos]
    have hE : 1 ≤ Real.exp (2 * |v|) := Real.one_le_exp (by positivity)
    have hpi := Real.pi_gt_three
    have hrE : Real.pi ≤ rate n * Real.exp (2 * |v|) := by
      nlinarith [mul_le_mul hr hE zero_le_one (rate_pos n).le]
    have e : 6 * rate n * Real.exp (2 * |v|) - 4 * rate n ^ 2 * Real.exp (2 * |v|) ^ 2 =
        (rate n * Real.exp (2 * |v|)) * (6 - 4 * (rate n * Real.exp (2 * |v|))) := by ring
    rw [e]
    exact mul_neg_of_pos_of_neg ht
      (mul_neg_of_pos_of_neg (mul_pos (rate_pos n) (Real.exp_pos _)) (by linarith))
  exact hasSum_lt (g := fun _ => (0 : ℝ)) (fun n => (hneg n).le) (hneg 0) hsum.hasSum hasSum_zero

/-- **F — every fold weight at the bedrock height `0` is nonnegative.** -/
theorem foldWeight_nonneg_at_the_bedrock (n : ℕ) : 0 ≤ foldWeight n 0 := by
  unfold foldWeight
  refine integral_nonneg fun u => integral_nonneg fun v => ?_
  simp only [zero_mul, Real.cos_zero, mul_one]
  exact mul_nonneg (mul_pos_of_neg_of_neg (endsClearedKernel_neg u) (endsClearedKernel_neg v)).le
    (div_nonneg ((even_two_mul n).pow_nonneg _) (Nat.cast_nonneg _))

/-! ## §3 — the bridge's density over the pair sum -/

/-- The bridge's density over the pair sum `a`, at height `t`. -/
noncomputable def bridgeDensity (t a : ℝ) : ℝ :=
  ∫ u : ℝ, endsClearedKernel u * endsClearedKernel (a - u) * Real.cos (t * (2 * u - a))

/-- Against an exponentially bounded continuous weight, the density's integrand is integrable over
`(a, u)`. -/
theorem density_integrand_integrable (t : ℝ) {w : ℝ → ℝ} (hw : Continuous w) {C c : ℝ}
    (hc : 0 ≤ c) (hb : ∀ a, |w a| ≤ C * Real.exp (c * |a|)) :
    Integrable (fun p : ℝ × ℝ => w p.1 * (endsClearedKernel p.2 * endsClearedKernel (p.1 - p.2) *
      Real.cos (t * (2 * p.2 - p.1)))) (volume.prod volume) := by
  have hK := RET.Convergence.TheHeatFamilyOfTheTotal.endsClearedKernel_continuous
  have hC : 0 ≤ C := by
    by_contra hC
    rw [not_le] at hC
    have := mul_neg_of_neg_of_pos hC (Real.exp_pos (c * |(0 : ℝ)|))
    linarith [abs_nonneg (w 0), hb 0]
  have hconv := (kernel_weight_integrable c).convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
    (kernel_weight_integrable c) (μ := volume)
  refine (hconv.const_mul C).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun p => ?_)
  simp only [ContinuousLinearMap.mul_apply']
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  have hexp : Real.exp (c * |p.1|) ≤ Real.exp (c * |p.2|) * Real.exp (c * |p.1 - p.2|) := by
    rw [← Real.exp_add, ← mul_add]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hc
    have := abs_add_le p.2 (p.1 - p.2)
    rwa [add_sub_cancel] at this
  calc |w p.1| * (|endsClearedKernel p.2| * |endsClearedKernel (p.1 - p.2)| *
        |Real.cos (t * (2 * p.2 - p.1))|)
      ≤ (C * Real.exp (c * |p.1|)) *
          (|endsClearedKernel p.2| * |endsClearedKernel (p.1 - p.2)| * 1) := by
        gcongr
        · exact hb p.1
        · exact Real.abs_cos_le_one _
    _ ≤ (C * (Real.exp (c * |p.2|) * Real.exp (c * |p.1 - p.2|))) *
          (|endsClearedKernel p.2| * |endsClearedKernel (p.1 - p.2)| * 1) := by
        gcongr
    _ = C * (Real.exp (c * |p.2|) * |endsClearedKernel p.2| *
          (Real.exp (c * |p.1 - p.2|) * |endsClearedKernel (p.1 - p.2)|)) := by ring

/-- Against an exponentially bounded continuous weight `w`, the pair integral with `w(u + v)` is the
density integrated against `w`. -/
theorem integral_pair_eq_integral_density (t : ℝ) {w : ℝ → ℝ} (hw : Continuous w) {C c : ℝ}
    (hc : 0 ≤ c) (hb : ∀ a, |w a| ≤ C * Real.exp (c * |a|)) :
    ∫ u : ℝ, ∫ v : ℝ, endsClearedKernel u * endsClearedKernel v * Real.cos (t * (u - v)) *
      w (u + v) = ∫ a : ℝ, w a * bridgeDensity t a := by
  have hI := density_integrand_integrable t hw hc hb
  have h1 : ∀ u : ℝ, ∫ v : ℝ, endsClearedKernel u * endsClearedKernel v * Real.cos (t * (u - v)) *
      w (u + v) = ∫ a : ℝ, w a * (endsClearedKernel u * endsClearedKernel (a - u) *
        Real.cos (t * (2 * u - a))) := by
    intro u
    rw [← integral_sub_right_eq_self (fun v => endsClearedKernel u * endsClearedKernel v *
      Real.cos (t * (u - v)) * w (u + v)) u]
    congr 1
    funext a
    rw [show u + (a - u) = a by ring, show t * (u - (a - u)) = t * (2 * u - a) by ring]
    ring
  simp_rw [h1]
  have hswap : (∫ a : ℝ, ∫ u : ℝ, w a * (endsClearedKernel u * endsClearedKernel (a - u) *
      Real.cos (t * (2 * u - a)))) = ∫ u : ℝ, ∫ a : ℝ, w a * (endsClearedKernel u *
        endsClearedKernel (a - u) * Real.cos (t * (2 * u - a))) := integral_integral_swap hI
  rw [← hswap]
  congr 1
  funext a
  rw [integral_const_mul]
  rfl

/-- **F — the fibre magnitude is the bridge on the density**:
`‖Ξ(t − δi)‖² = ∫ a, cosh(δa) · bridgeDensity t a`. -/
theorem the_fibre_magnitude_is_the_bridge_on_the_density (t δ : ℝ) :
    ‖heatFamily 0 ((t : ℂ) - (δ : ℂ) * I)‖ ^ 2 = ∫ a : ℝ, Real.cosh (δ * a) * bridgeDensity t a := by
  rw [the_fibre_magnitude_is_the_bridge]
  exact integral_pair_eq_integral_density t (w := fun a => Real.cosh (δ * a)) (by fun_prop)
    (abs_nonneg δ) (C := 1) fun a => by
      rw [abs_of_pos (Real.cosh_pos _), one_mul, ← abs_mul]
      exact cosh_le_exp_abs _

/-- Every fold weight is a moment of the density. -/
theorem foldWeight_eq_moment (n : ℕ) (t : ℝ) :
    foldWeight n t = ∫ a : ℝ, a ^ (2 * n) / ((2 * n).factorial : ℝ) * bridgeDensity t a :=
  integral_pair_eq_integral_density t (w := fun a => a ^ (2 * n) / ((2 * n).factorial : ℝ))
    (by fun_prop) zero_le_one (C := 1) fun a => by
      rw [abs_div, abs_pow, Nat.abs_cast, one_mul, one_mul]
      exact Real.pow_div_factorial_le_exp _ (abs_nonneg a) _

/-- The density is integrable over the pair sum. -/
theorem bridgeDensity_integrable (t : ℝ) : Integrable (bridgeDensity t) := by
  have hI := density_integrand_integrable t (w := fun _ => (1 : ℝ)) continuous_const le_rfl
    (C := 1) fun a => by simp
  refine hI.integral_prod_left.congr (Eventually.of_forall fun a => ?_)
  simp only [one_mul]
  rfl

/-- The reading does not vanish along a whole fibre. -/
theorem not_zero_along_the_fibre (t : ℝ) :
    ¬ ∀ δ : ℝ, heatFamily 0 ((t : ℂ) - (δ : ℂ) * I) = 0 := by
  intro hall
  have hT : Tendsto (fun δ' : ℝ => (t : ℂ) - (δ' : ℂ) * I) (𝓝[≠] 0) (𝓝[≠] (t : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hc : Continuous (fun δ' : ℝ => (t : ℂ) - (δ' : ℂ) * I) := by fun_prop
      have h1 : Tendsto (fun δ' : ℝ => (t : ℂ) - (δ' : ℂ) * I) (𝓝 0) (𝓝 (t : ℂ)) := by
        simpa using hc.tendsto 0
      exact h1.mono_left nhdsWithin_le_nhds
    · refine eventually_nhdsWithin_of_forall fun x hx => ?_
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
      intro he
      apply hx
      have := congrArg Complex.im he
      simpa using this
  have hfreq : ∃ᶠ z in 𝓝[≠] (t : ℂ), heatFamily 0 z = 0 :=
    hT.frequently (Eventually.frequently (Eventually.of_forall hall))
  have hEq := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (fun w _ => (RET.Convergence.TheHeatFamilyOfTheTotal.heatFamily_differentiable 0).analyticAt w)
    isPreconnected_univ (Set.mem_univ (t : ℂ)) hfreq
  have hI := hEq (Set.mem_univ (I / 2))
  rw [RET.Convergence.TheTotalIsTheHeatFlowsLimit.heatFamily_zero_at_the_ends] at hI
  norm_num at hI

/-- **F — the bridge density is signed at a node**: where `Ξ t = 0`, the density takes a negative
value. -/
theorem the_bridge_density_is_signed_at_a_node (t : ℝ) (ht : heatFamily 0 (t : ℂ) = 0) :
    ∃ a : ℝ, bridgeDensity t a < 0 := by
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  have h0 : ∫ a : ℝ, bridgeDensity t a = 0 := by
    have := foldWeight_eq_moment 0 t
    rw [foldWeight_zero, ht, norm_zero] at this
    simpa using this.symm
  have hae := (integral_eq_zero_iff_of_nonneg (fun a => hcon a) (bridgeDensity_integrable t)).mp h0
  have hw : ∀ n, foldWeight n t = 0 := by
    intro n
    rw [foldWeight_eq_moment]
    refine (integral_congr_ae ?_).trans (integral_zero ℝ ℝ)
    filter_upwards [hae] with a ha
    rw [ha, Pi.zero_apply, mul_zero]
  apply not_zero_along_the_fibre t
  intro δ
  have hs := the_fibre_magnitude_is_the_fold_series t δ
  simp only [hw, zero_mul] at hs
  have := hs.unique hasSum_zero
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp this)

/-- **F — THE LEADING FOLD IS A SQUARE AND THE BEDROCK FIBRE CARRIES**: the conjunction of the six
results above. -/
theorem the_leading_fold_is_a_square_and_the_bedrock_fibre_carries :
    (∀ (t : ℝ) (m : ℕ), (∀ k < m, foldWeight k t = 0) → 0 ≤ foldWeight m t) ∧
    (∀ (t : ℝ) (m : ℕ), (∀ k < m, iteratedDeriv k (heatFamily 0) (t : ℂ) = 0) →
      (∀ k < m, foldWeight k t = 0) ∧
      foldWeight m t = ‖iteratedDeriv m (heatFamily 0) (t : ℂ)‖ ^ 2 / ((m.factorial : ℝ) ^ 2)) ∧
    (∀ v : ℝ, endsClearedKernel v < 0) ∧
    (∀ n : ℕ, 0 ≤ foldWeight n 0) ∧
    (∀ t δ : ℝ, ‖heatFamily 0 ((t : ℂ) - (δ : ℂ) * I)‖ ^ 2 =
      ∫ a : ℝ, Real.cosh (δ * a) * bridgeDensity t a) ∧
    (∀ t : ℝ, heatFamily 0 (t : ℂ) = 0 → ∃ a : ℝ, bridgeDensity t a < 0) :=
  ⟨leading_foldWeight_nonneg, leading_foldWeight_is_a_square, endsClearedKernel_neg,
    foldWeight_nonneg_at_the_bedrock, the_fibre_magnitude_is_the_bridge_on_the_density,
    the_bridge_density_is_signed_at_a_node⟩

/-! ## Axiom footprint -/

#print axioms leading_foldWeight_nonneg
#print axioms leading_foldWeight_is_a_square
#print axioms endsClearedKernel_neg
#print axioms foldWeight_nonneg_at_the_bedrock
#print axioms the_fibre_magnitude_is_the_bridge_on_the_density
#print axioms the_bridge_density_is_signed_at_a_node
#print axioms the_leading_fold_is_a_square_and_the_bedrock_fibre_carries

end RET.Convergence.TheLeadingFoldIsASquareAndTheBedrockFibreCarries
