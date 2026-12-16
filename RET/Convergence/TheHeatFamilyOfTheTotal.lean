/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheHeatFamilyOfTheTotal — the ends-cleared kernel weighted by `e^{t v²}`: an entire, even,
  conjugation-equivariant family whose `t = 0` member is `(¼ + z²) Λ₀(½ + i z) − 1`

## §1 — the decay of the ends-cleared kernel

On `w ≥ 0` every envelope term is bounded by `uI n · e^{−e^{2w}/4}` (`envelope_le_decay`), so

  > `|endsClearedKernel v| ≤ decayConst · e^{−e^{2|v|}/4}` (`kernel_decay`).

Since `e^{2w} ≥ 2w⁴/3`, every weight `e^{t v²} e^{a|v|}` is absorbed:
`v ↦ e^{t v²} · e^{a|v|} · |endsClearedKernel v|` is integrable for all real `t`, `a`
(`weighted_kernel_integrable`).

## §2 — cosine transforms of dominated profiles are entire

For a continuous real profile `f` with every `e^{a|v|} |f v|` integrable (`Dominated f`),
`z ↦ ∫ f v · cos (z v)` has complex derivative `∫ f v · (−sin (z v) · v)` at every `z`
(`hasDerivAt_cosIntegral`), using `‖cos w‖, ‖sin w‖ ≤ e^{|Im w|}`. The same holds for the sine
transform (`hasDerivAt_sinIntegral`).

## §3 — the heat family

  > `heatFamily t z := ∫ e^{t v²} · endsClearedKernel v · cos (z v) dv`

is entire in `z` for every real `t` (`heatFamily_differentiable`), even (`heatFamily_even`),
conjugation-equivariant (`heatFamily_conj`) and real on the real line (`heatFamily_real_on_real`).

## §4 — the member at `t = 0`

On the real line, `heatFamily 0 x = (¼ + x²) · spectralPoleReading (½ + i x)`
(`heatFamily_zero_on_the_real`). Both `heatFamily 0` and `z ↦ (¼ + z²) Λ₀(½ + i z) − 1` are entire and
agree on `ℝ`, hence everywhere (`heatFamily_zero_eq`). Its zeros are exactly the quarter-turned nodes of
the total (`heatFamily_zero_node_iff`), and the reality of those zeros gives Mathlib's
`RiemannHypothesis` (`riemannHypothesis_of_the_real_heat_nodes`).

## §5 — the heat equation

`∂ₜ heatFamily t z = ∫ v² e^{t v²} endsClearedKernel v · cos (z v)` (`heatFamily_hasDerivAt_time`), and
the second `z`-derivative of `heatFamily t` is the negative of the same integral
(`heatFamily_hasDerivAt_space`, `heatFamily_deriv_hasDerivAt_space`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheEndsClearedWeldKernel
import RET.Convergence.TheQuarterTurnReadsTheWeldAsTheReal
import RET.Convergence.TheTotalsZeroIsTheClosure
import Mathlib

namespace RET.Convergence.TheHeatFamilyOfTheTotal

open Complex MeasureTheory Filter Topology Set Metric
open RET.Convergence.TheEndsClearedWeldKernel
open RET.Convergence.TheSpectralPoleReadingIsUnique
  (spectralPoleReading spectralPoleReading_eq_completedRiemannZeta)
open RET.Convergence.TheQuarterTurnReadsTheWeldAsTheReal
  (quarterTurn Ξ riemannHypothesis_of_the_real_nodes)
open RET.Convergence.TheTotalsZeroIsTheClosure (totalNode)

/-! ## §1 — the decay of the ends-cleared kernel -/

/-- The decay constant of the ends-cleared kernel. -/
noncomputable def decayConst : ℝ := 5 / 4 * ∑' n, uI n

theorem decayConst_nonneg : 0 ≤ decayConst := by
  unfold decayConst
  have : 0 ≤ ∑' n, uI n := tsum_nonneg fun n => by unfold uI; positivity
  positivity

theorem envelope_le_decay (n : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    envelope n w ≤ uI n * Real.exp (-(Real.exp (2 * w) / 4)) := by
  unfold envelope uI
  rw [mul_assoc, ← Real.exp_add]
  have hr := one_le_rate n
  have hy : 1 ≤ Real.exp (2 * w) := Real.one_le_exp (by linarith)
  gcongr
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hy)]

theorem series_decay {f : ℕ → ℝ → ℝ} (hb : ∀ n w, ‖f n w‖ ≤ envelope n w) {w : ℝ} (hw : 0 ≤ w) :
    ‖∑' n, f n w‖ ≤ (∑' n, uI n) * Real.exp (-(Real.exp (2 * w) / 4)) :=
  tsum_of_norm_bounded (summable_uI.hasSum.mul_right _)
    (fun n => (hb n w).trans (envelope_le_decay n hw))

/-- **F — the ends-cleared kernel decays super-exponentially.** -/
theorem kernel_decay (v : ℝ) :
    |endsClearedKernel v| ≤ decayConst * Real.exp (-(Real.exp (2 * |v|) / 4)) := by
  have h1 := series_decay norm_term_le (abs_nonneg v)
  have h2 := series_decay norm_term2_le (abs_nonneg v)
  rw [← g_eq_tsum, Real.norm_eq_abs] at h1
  rw [Real.norm_eq_abs] at h2
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  unfold endsClearedKernel Phalf decayConst gDeriv2
  rw [abs_le]
  constructor <;> nlinarith

/-- **F — the kernel is continuous.** -/
theorem endsClearedKernel_continuous : Continuous endsClearedKernel := by
  have hP : ContinuousOn Phalf (Set.Ioi (-1)) :=
    (g_continuousOn.div_const 4).sub gDeriv2_continuousOn
  exact hP.comp_continuous continuous_abs
    (fun v => show (-1 : ℝ) < |v| by linarith [abs_nonneg v])

theorem exp_two_mul_ge {w : ℝ} (hw : 0 ≤ w) : 2 * w ^ 4 / 3 ≤ Real.exp (2 * w) := by
  have h := Real.pow_div_factorial_le_exp (2 * w) (by linarith) 4
  have e : (2 * w) ^ 4 / (Nat.factorial 4 : ℝ) = 2 * w ^ 4 / 3 := by
    norm_num [Nat.factorial]; ring
  linarith

theorem exponent_bound (t a : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    t * w ^ 2 + a * w + -(Real.exp (2 * w) / 4)
      ≤ (3 * (|t| + 3 / 2) ^ 2 / 2 + a ^ 2 / 2) + -1 * w ^ 2 := by
  have hE := exp_two_mul_ge hw
  have h1 : t * w ^ 2 ≤ |t| * w ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self t) (sq_nonneg w)
  have h2 : a * w ≤ (a ^ 2 + w ^ 2) / 2 := by nlinarith [sq_nonneg (a - w)]
  have h3 : (|t| + 3 / 2) * w ^ 2 ≤ w ^ 4 / 6 + 3 * (|t| + 3 / 2) ^ 2 / 2 := by
    nlinarith [sq_nonneg (w ^ 2 - 3 * (|t| + 3 / 2))]
  nlinarith

/-- **F — every exponential and Gaussian weight of the kernel is integrable.** -/
theorem weighted_kernel_integrable (t a : ℝ) :
    Integrable (fun v => Real.exp (t * v ^ 2) * Real.exp (a * |v|) * |endsClearedKernel v|) := by
  set K : ℝ := 3 * (|t| + 3 / 2) ^ 2 / 2 + a ^ 2 / 2
  have hG : Integrable (fun v : ℝ => decayConst * Real.exp K * Real.exp (-1 * v ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul _
  have hc := endsClearedKernel_continuous
  refine hG.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun v => ?_)
  have hk := kernel_decay v
  have hsq : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
  have hx := exponent_bound t a (abs_nonneg v)
  rw [← hsq] at hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc Real.exp (t * v ^ 2) * Real.exp (a * |v|) * |endsClearedKernel v|
      ≤ Real.exp (t * v ^ 2) * Real.exp (a * |v|) *
          (decayConst * Real.exp (-(Real.exp (2 * |v|) / 4))) := by gcongr
    _ = decayConst * Real.exp (t * v ^ 2 + a * |v| + -(Real.exp (2 * |v|) / 4)) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ decayConst * Real.exp (K + -1 * v ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) decayConst_nonneg
    _ = decayConst * Real.exp K * Real.exp (-1 * v ^ 2) := by rw [Real.exp_add]; ring

/-! ## §2 — cosine transforms of dominated profiles are entire -/

/-- A continuous real profile all of whose exponential weights are integrable. -/
def Dominated (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∀ a : ℝ, Integrable (fun v => Real.exp (a * |v|) * |f v|)

theorem norm_exp_mul_I_le (w : ℂ) : ‖Complex.exp (w * I)‖ ≤ Real.exp |w.im| := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp [neg_le_abs]

theorem norm_exp_neg_mul_I_le (w : ℂ) : ‖Complex.exp (-w * I)‖ ≤ Real.exp |w.im| := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp [le_abs_self]

/-- **F — `‖cos w‖ ≤ e^{|Im w|}`.** -/
theorem norm_cos_le (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  have h := Complex.two_cos (x := w)
  have h2 : ‖(2 : ℂ) * Complex.cos w‖ = 2 * ‖Complex.cos w‖ := by
    rw [norm_mul, Complex.norm_two]
  have := norm_add_le (Complex.exp (w * I)) (Complex.exp (-w * I))
  rw [← h, h2] at this
  linarith [norm_exp_mul_I_le w, norm_exp_neg_mul_I_le w]

/-- **F — `‖sin w‖ ≤ e^{|Im w|}`.** -/
theorem norm_sin_le (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have h := Complex.two_sin (x := w)
  have h2 : ‖(2 : ℂ) * Complex.sin w‖ = 2 * ‖Complex.sin w‖ := by
    rw [norm_mul, Complex.norm_two]
  have h3 : ‖(Complex.exp (-w * I) - Complex.exp (w * I)) * I‖
      = ‖Complex.exp (-w * I) - Complex.exp (w * I)‖ := by
    rw [norm_mul, Complex.norm_I, mul_one]
  have := norm_sub_le (Complex.exp (-w * I)) (Complex.exp (w * I))
  rw [← h3, ← h, h2] at this
  linarith [norm_exp_mul_I_le w, norm_exp_neg_mul_I_le w]

theorem im_mul_ofReal_abs (z : ℂ) (v : ℝ) : |(z * (v : ℂ)).im| = |z.im| * |v| := by
  simp [abs_mul]

theorem abs_im_le_of_mem_ball {z z₀ : ℂ} (hz : z ∈ Metric.ball z₀ 1) : |z.im| ≤ |z₀.im| + 1 := by
  have h1 : |(z - z₀).im| ≤ ‖z - z₀‖ := Complex.abs_im_le_norm _
  have h2 : ‖z - z₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hz
  rw [Complex.sub_im] at h1
  have := abs_sub_abs_le_abs_sub z.im z₀.im
  linarith

theorem abs_le_exp_abs (v : ℝ) : |v| ≤ Real.exp |v| := by
  linarith [Real.add_one_le_exp |v|]

/-- The trigonometric factor of a cosine or sine transform at `z` near `z₀`, with one factor `|v|`. -/
theorem trig_bound {f : ℝ → ℝ} {z z₀ : ℂ} (hz : z ∈ Metric.ball z₀ 1) (v : ℝ) {T : ℂ}
    (hT : ‖T‖ ≤ Real.exp |(z * (v : ℂ)).im|) :
    ‖(f v : ℂ) * (T * v)‖ ≤ Real.exp ((|z₀.im| + 2) * |v|) * |f v| := by
  have hb := abs_im_le_of_mem_ball hz
  rw [im_mul_ofReal_abs] at hT
  have hT' : ‖T‖ ≤ Real.exp ((|z₀.im| + 1) * |v|) :=
    hT.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (abs_nonneg v)))
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have e : Real.exp ((|z₀.im| + 2) * |v|) = Real.exp ((|z₀.im| + 1) * |v|) * Real.exp |v| := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have := abs_le_exp_abs v
  have hf := abs_nonneg (f v)
  calc |f v| * (‖T‖ * |v|) ≤ |f v| * (Real.exp ((|z₀.im| + 1) * |v|) * Real.exp |v|) := by
        gcongr
    _ = _ := by ring

theorem trig_bound0 {f : ℝ → ℝ} (z : ℂ) (v : ℝ) {T : ℂ}
    (hT : ‖T‖ ≤ Real.exp |(z * (v : ℂ)).im|) :
    ‖(f v : ℂ) * T‖ ≤ Real.exp (|z.im| * |v|) * |f v| := by
  rw [im_mul_ofReal_abs] at hT
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right hT (abs_nonneg _)

/-- **F — the cosine transform of a dominated profile is entire**, with the termwise derivative. -/
theorem hasDerivAt_cosIntegral {f : ℝ → ℝ} (hf : Dominated f) (z₀ : ℂ) :
    HasDerivAt (fun z : ℂ => ∫ v : ℝ, (f v : ℂ) * Complex.cos (z * v))
      (∫ v : ℝ, (f v : ℂ) * (-Complex.sin (z₀ * v) * v)) z₀ := by
  have hc := hf.1
  have hint : Integrable (fun v : ℝ => (f v : ℂ) * Complex.cos (z₀ * v)) :=
    (hf.2 |z₀.im|).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun v => trig_bound0 z₀ v (norm_cos_le _))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z v => (f v : ℂ) * Complex.cos (z * v))
    (F' := fun z v => (f v : ℂ) * (-Complex.sin (z * v) * v))
    (bound := fun v => Real.exp ((|z₀.im| + 2) * |v|) * |f v|)
    (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => Continuous.aestronglyMeasurable (by fun_prop)) hint
    (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun v z hz => trig_bound hz v (by rw [norm_neg]; exact norm_sin_le _))
    (hf.2 _)
    (Eventually.of_forall fun v z _ =>
      (((hasDerivAt_id' z).mul_const (v : ℂ)).ccos.const_mul (f v : ℂ)).congr_deriv
        (by ring))).2

/-- **F — the sine transform of a dominated profile is entire**, with the termwise derivative. -/
theorem hasDerivAt_sinIntegral {f : ℝ → ℝ} (hf : Dominated f) (z₀ : ℂ) :
    HasDerivAt (fun z : ℂ => ∫ v : ℝ, (f v : ℂ) * Complex.sin (z * v))
      (∫ v : ℝ, (f v : ℂ) * (Complex.cos (z₀ * v) * v)) z₀ := by
  have hc := hf.1
  have hint : Integrable (fun v : ℝ => (f v : ℂ) * Complex.sin (z₀ * v)) :=
    (hf.2 |z₀.im|).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun v => trig_bound0 z₀ v (norm_sin_le _))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z v => (f v : ℂ) * Complex.sin (z * v))
    (F' := fun z v => (f v : ℂ) * (Complex.cos (z * v) * v))
    (bound := fun v => Real.exp ((|z₀.im| + 2) * |v|) * |f v|)
    (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => Continuous.aestronglyMeasurable (by fun_prop)) hint
    (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun v z hz => trig_bound hz v (norm_cos_le _))
    (hf.2 _)
    (Eventually.of_forall fun v z _ =>
      (((hasDerivAt_id' z).mul_const (v : ℂ)).csin.const_mul (f v : ℂ)).congr_deriv
        (by ring))).2

/-- **F — multiplying a dominated profile by `v` keeps it dominated.** -/
theorem Dominated.mul_id {f : ℝ → ℝ} (hf : Dominated f) : Dominated (fun v => v * f v) := by
  have hc := hf.1
  refine ⟨by fun_prop, fun a => ?_⟩
  refine (hf.2 (a + 1)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_mul]
  have e : Real.exp ((a + 1) * |v|) = Real.exp (a * |v|) * Real.exp |v| := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have := abs_le_exp_abs v
  have h0 := abs_nonneg (f v)
  calc Real.exp (a * |v|) * (|v| * |f v|) ≤ Real.exp (a * |v|) * (Real.exp |v| * |f v|) := by
        gcongr
    _ = _ := by ring

/-! ## §3 — the heat family -/

/-- The kernel weighted by `e^{t v²}`. -/
noncomputable def heatProfile (t : ℝ) (v : ℝ) : ℝ := Real.exp (t * v ^ 2) * endsClearedKernel v

/-- **The heat family of the total**: the cosine transform of the kernel weighted by `e^{t v²}`. -/
noncomputable def heatFamily (t : ℝ) (z : ℂ) : ℂ :=
  ∫ v : ℝ, ((Real.exp (t * v ^ 2) * endsClearedKernel v : ℝ) : ℂ) * Complex.cos (z * v)

theorem heatFamily_eq (t : ℝ) :
    heatFamily t = fun z : ℂ => ∫ v : ℝ, (heatProfile t v : ℂ) * Complex.cos (z * v) := rfl

/-- **F — every weighted kernel is dominated.** -/
theorem heatProfile_dominated (t : ℝ) : Dominated (heatProfile t) := by
  have hc := endsClearedKernel_continuous
  refine ⟨by unfold heatProfile; fun_prop, fun a => ?_⟩
  refine (weighted_kernel_integrable t a).congr (Eventually.of_forall fun v => ?_)
  show _ = Real.exp (a * |v|) * |Real.exp (t * v ^ 2) * endsClearedKernel v|
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  ring

/-- **F — the heat family is entire in `z`.** -/
theorem heatFamily_differentiable (t : ℝ) : Differentiable ℂ (heatFamily t) := by
  rw [heatFamily_eq]
  exact fun z => (hasDerivAt_cosIntegral (heatProfile_dominated t) z).differentiableAt

/-- **F — the heat family is even.** -/
theorem heatFamily_even (t : ℝ) (z : ℂ) : heatFamily t (-z) = heatFamily t z := by
  unfold heatFamily
  congr 1; funext v
  rw [neg_mul, Complex.cos_neg]

/-- **F — the heat family commutes with conjugation.** -/
theorem heatFamily_conj (t : ℝ) (z : ℂ) :
    heatFamily t (starRingEnd ℂ z) = starRingEnd ℂ (heatFamily t z) := by
  unfold heatFamily
  refine Eq.trans ?_ integral_conj
  congr 1; funext v
  have e : starRingEnd ℂ z * (v : ℂ) = starRingEnd ℂ (z * v) := by
    rw [map_mul, Complex.conj_ofReal]
  rw [e, Complex.cos_conj, map_mul, Complex.conj_ofReal]

/-- **F — the heat family is real on the real line.** -/
theorem heatFamily_real_on_real (t : ℝ) (x : ℝ) : (heatFamily t x).im = 0 := by
  have h := heatFamily_conj t x
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-! ## §4 — the member at `t = 0` -/

/-- **F — on the real line, the `t = 0` member is the ends-cleared reading of the total.** -/
theorem heatFamily_zero_on_the_real (x : ℝ) :
    heatFamily 0 x = (1 / 4 + (x : ℂ) ^ 2) * spectralPoleReading (1 / 2 + x * I) := by
  rw [← the_ends_cleared_kernel_reads_the_entire_total]
  unfold heatFamily
  congr 1; funext v
  simp only [zero_mul, Real.exp_zero, one_mul, Complex.ofReal_cos, Complex.ofReal_mul]

theorem quarter_sq (z : ℂ) : (1 / 4 + z ^ 2 : ℂ) = (1 / 2 + I * z) * (1 - (1 / 2 + I * z)) := by
  linear_combination z ^ 2 * Complex.I_sq

theorem completed_identity {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    s * (1 - s) * completedRiemannZeta₀ s - 1 = s * (1 - s) * completedRiemannZeta s := by
  rw [completedRiemannZeta_eq]
  have h1 : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp
  ring

theorem weld_point_ne (x : ℝ) : (1 / 2 + I * x : ℂ) ≠ 0 ∧ (1 / 2 + I * x : ℂ) ≠ 1 := by
  constructor
  · intro h
    have := congrArg Complex.re h
    simp at this
  · intro h
    have := congrArg Complex.re h
    norm_num at this

/-- The entire comparison function `(¼ + z²) Λ₀(½ + i z) − 1`. -/
noncomputable def entireTotal (z : ℂ) : ℂ := (1 / 4 + z ^ 2) * completedRiemannZeta₀ (1 / 2 + I * z) - 1

theorem entireTotal_differentiable : Differentiable ℂ entireTotal := by
  have h := differentiable_completedZeta₀
  unfold entireTotal
  fun_prop

theorem heatFamily_zero_eq_on_real (x : ℝ) : heatFamily 0 x = entireTotal x := by
  obtain ⟨h0, h1⟩ := weld_point_ne x
  rw [heatFamily_zero_on_the_real, entireTotal, quarter_sq, completed_identity h0 h1,
    mul_comm (x : ℂ) I, spectralPoleReading_eq_completedRiemannZeta h0 h1]

theorem ofReal_tendsto_punctured :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have := (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    simpa using this
  · exact eventually_nhdsWithin_of_forall fun x hx => by simpa using hx

/-- **F — the `t = 0` member is `(¼ + z²) Λ₀(½ + i z) − 1` on all of `ℂ`.** -/
theorem heatFamily_zero_eq (z : ℂ) :
    heatFamily 0 z = (1 / 4 + z ^ 2) * completedRiemannZeta₀ (1 / 2 + I * z) - 1 := by
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), heatFamily 0 w = entireTotal w :=
    ofReal_tendsto_punctured.frequently
      (Eventually.frequently (Eventually.of_forall heatFamily_zero_eq_on_real))
  have heq : heatFamily 0 = entireTotal :=
    AnalyticOnNhd.eq_of_frequently_eq (fun w _ => (heatFamily_differentiable 0).analyticAt w)
      (fun w _ => entireTotal_differentiable.analyticAt w) hfreq
  exact congrFun heq z

/-- **F — the zeros of the `t = 0` member are the quarter-turned nodes of the total.** -/
theorem heatFamily_zero_node_iff (z : ℂ) : heatFamily 0 z = 0 ↔ totalNode (quarterTurn z) := by
  have hs : (1 / 2 + I * z : ℂ) = quarterTurn z := rfl
  rw [heatFamily_zero_eq, quarter_sq, hs]
  generalize quarterTurn z = s
  by_cases h0 : s = 0
  · subst h0; simp [totalNode]
  by_cases h1 : s = 1
  · subst h1; simp [totalNode]
  rw [completed_identity h0 h1]
  unfold totalNode
  rw [spectralPoleReading_eq_completedRiemannZeta h0 h1]
  have hne : s * (1 - s) ≠ 0 := mul_ne_zero h0 (sub_ne_zero.mpr (Ne.symm h1))
  simp [h0, h1, hne]

/-- **F — real zeros of the `t = 0` member give Mathlib's `RiemannHypothesis`.** -/
theorem riemannHypothesis_of_the_real_heat_nodes
    (h : ∀ z : ℂ, heatFamily 0 z = 0 → z.im = 0) : RiemannHypothesis :=
  riemannHypothesis_of_the_real_nodes fun z h0 h1 hz =>
    h z ((heatFamily_zero_node_iff z).mpr ⟨h0, h1, hz⟩)

/-! ## §5 — the heat equation -/

/-- The continuity of the real scalar action on `ℂ`, supplied directly from its bounded action. -/
local instance instContinuousSMulRealComplex : ContinuousSMul ℝ ℂ :=
  haveI : IsBoundedSMul ℝ ℂ := NormedSpace.toIsBoundedSMul
  IsBoundedSMul.continuousSMul

/-- The `v²`-weighted profile. -/
noncomputable def heatFlux (t : ℝ) (z : ℂ) : ℂ :=
  ∫ v : ℝ, ((v ^ 2 * Real.exp (t * v ^ 2) * endsClearedKernel v : ℝ) : ℂ) * Complex.cos (z * v)

/-- **F — the time derivative of the heat family is the `v²`-weighted transform.** -/
theorem heatFamily_hasDerivAt_time (t : ℝ) (z : ℂ) :
    HasDerivAt (fun s : ℝ => heatFamily s z) (heatFlux t z) t := by
  have hc := endsClearedKernel_continuous
  set c : ℝ := |z.im|
  have hint : Integrable (fun v : ℝ =>
      ((Real.exp (t * v ^ 2) * endsClearedKernel v : ℝ) : ℂ) * Complex.cos (z * v)) :=
    (heatProfile_dominated t).2 c |>.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun v => trig_bound0 (f := heatProfile t) z v (norm_cos_le _))
  have hbound : ∀ v : ℝ, ∀ s ∈ Metric.ball t 1,
      ‖((v ^ 2 * Real.exp (s * v ^ 2) * endsClearedKernel v : ℝ) : ℂ) * Complex.cos (z * v)‖ ≤
        Real.exp ((t + 2) * v ^ 2) * Real.exp (c * |v|) * |endsClearedKernel v| := by
    intro v s hs
    have hst : s ≤ t + 1 := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs; linarith
    have hC := norm_cos_le (z * v)
    rw [im_mul_ofReal_abs] at hC
    have hv2 : v ^ 2 ≤ Real.exp (v ^ 2) := by linarith [Real.add_one_le_exp (v ^ 2)]
    have hsv : Real.exp (s * v ^ 2) ≤ Real.exp ((t + 1) * v ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst (sq_nonneg v))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg v), abs_of_pos (Real.exp_pos _)]
    have e : Real.exp ((t + 2) * v ^ 2) = Real.exp (v ^ 2) * Real.exp ((t + 1) * v ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    have hk := abs_nonneg (endsClearedKernel v)
    calc v ^ 2 * Real.exp (s * v ^ 2) * |endsClearedKernel v| * ‖Complex.cos (z * v)‖
        ≤ Real.exp (v ^ 2) * Real.exp ((t + 1) * v ^ 2) * |endsClearedKernel v| *
            Real.exp (|z.im| * |v|) := by gcongr
      _ = _ := by ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s v => ((Real.exp (s * v ^ 2) * endsClearedKernel v : ℝ) : ℂ) * Complex.cos (z * v))
    (F' := fun s v =>
      ((v ^ 2 * Real.exp (s * v ^ 2) * endsClearedKernel v : ℝ) : ℂ) * Complex.cos (z * v))
    (bound := fun v => Real.exp ((t + 2) * v ^ 2) * Real.exp (c * |v|) * |endsClearedKernel v|)
    (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun s => Continuous.aestronglyMeasurable (by fun_prop)) hint
    (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun v s hs => hbound v s hs)
    (weighted_kernel_integrable (t + 2) c)
    (Eventually.of_forall fun v s _ => by
      have h1 : HasDerivAt (fun s : ℝ => s * v ^ 2) (1 * v ^ 2) s := (hasDerivAt_id' s).mul_const _
      have h2 := (h1.exp.mul_const (endsClearedKernel v)).ofReal_comp.mul_const
        (Complex.cos (z * v))
      refine h2.congr_deriv ?_
      push_cast; ring)).2

/-- **F — the first `z`-derivative of the heat family.** -/
theorem heatFamily_hasDerivAt_space (t : ℝ) (z : ℂ) :
    HasDerivAt (heatFamily t)
      (-∫ v : ℝ, ((v * heatProfile t v : ℝ) : ℂ) * Complex.sin (z * v)) z := by
  rw [heatFamily_eq, ← integral_neg]
  refine (hasDerivAt_cosIntegral (heatProfile_dominated t) z).congr_deriv ?_
  congr 1; funext v; push_cast; ring

/-- **F — the second `z`-derivative of the heat family is the negative of its time derivative.** -/
theorem heatFamily_deriv_hasDerivAt_space (t : ℝ) (z : ℂ) :
    HasDerivAt (deriv (heatFamily t)) (-heatFlux t z) z := by
  have hd : deriv (heatFamily t) =
      fun w => -∫ v : ℝ, ((v * heatProfile t v : ℝ) : ℂ) * Complex.sin (w * v) :=
    funext fun w => (heatFamily_hasDerivAt_space t w).deriv
  rw [hd]
  refine ((hasDerivAt_sinIntegral (heatProfile_dominated t).mul_id z).neg).congr_deriv ?_
  unfold heatFlux heatProfile
  congr 1; congr 1; funext v; push_cast; ring

/-- **F (capstone) — THE HEAT FAMILY OF THE TOTAL.** For every real `t`, `heatFamily t` is entire, even,
conjugation-equivariant and real on the real line; its `t = 0` member is the ends-cleared reading of the
total on `ℝ` and `(¼ + z²) Λ₀(½ + i z) − 1` on `ℂ`; its `t = 0` zeros are the quarter-turned nodes of the
total; and reality of those zeros gives `RiemannHypothesis`. -/
theorem the_heat_family_of_the_total :
    (∀ t : ℝ, Differentiable ℂ (heatFamily t)) ∧
    (∀ (t : ℝ) (z : ℂ), heatFamily t (-z) = heatFamily t z) ∧
    (∀ (t : ℝ) (z : ℂ), heatFamily t (starRingEnd ℂ z) = starRingEnd ℂ (heatFamily t z)) ∧
    (∀ t x : ℝ, (heatFamily t x).im = 0) ∧
    (∀ x : ℝ, heatFamily 0 x = (1 / 4 + (x : ℂ) ^ 2) * spectralPoleReading (1 / 2 + x * I)) ∧
    (∀ z : ℂ, heatFamily 0 z = (1 / 4 + z ^ 2) * completedRiemannZeta₀ (1 / 2 + I * z) - 1) ∧
    (∀ z : ℂ, heatFamily 0 z = 0 ↔ totalNode (quarterTurn z)) ∧
    ((∀ z : ℂ, heatFamily 0 z = 0 → z.im = 0) → RiemannHypothesis) :=
  ⟨heatFamily_differentiable, heatFamily_even, heatFamily_conj, heatFamily_real_on_real,
    heatFamily_zero_on_the_real, heatFamily_zero_eq, heatFamily_zero_node_iff,
    riemannHypothesis_of_the_real_heat_nodes⟩

/-! ## Axiom footprint -/

#print axioms kernel_decay
#print axioms weighted_kernel_integrable
#print axioms hasDerivAt_cosIntegral
#print axioms hasDerivAt_sinIntegral
#print axioms heatFamily_differentiable
#print axioms heatFamily_even
#print axioms heatFamily_conj
#print axioms heatFamily_real_on_real
#print axioms heatFamily_zero_on_the_real
#print axioms heatFamily_zero_eq
#print axioms heatFamily_zero_node_iff
#print axioms riemannHypothesis_of_the_real_heat_nodes
#print axioms heatFamily_hasDerivAt_time
#print axioms heatFamily_hasDerivAt_space
#print axioms heatFamily_deriv_hasDerivAt_space
#print axioms the_heat_family_of_the_total

end RET.Convergence.TheHeatFamilyOfTheTotal
