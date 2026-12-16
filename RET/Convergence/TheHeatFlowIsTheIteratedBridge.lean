/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheHeatFlowIsTheIteratedBridge — the heat weight `e^{t v²}` as the limit of `n` cosh steps: for
  `f` continuous, even, nonzero, with the kernel's decay, if every zero of its cosine transform lies
  in `|Im z| ≤ Δ`, then for `t ≥ 0` every zero of the transform of `e^{t v²} · f v` lies in
  `|Im z| ≤ √(max (Δ² − 2t) 0)`

## §1 — the `cosh`-weighted profiles keep every hypothesis

`cosTransform (k · g) = k · cosTransform g` (`cosTransform_const_mul`); `cosh(c v)ᵏ ≤ e^{k c² v²/2}`
(`cosh_pow_le`), so `cosh(c v)ᵏ · f v` has the decay of `f` with `a + k c²/2` (`coshWeighted_decay`).

## §2 — `n` cosh steps shrink the strip

By induction on `n`: the kernel at `k + 1` is `cosh(|c| v)` times the kernel at `k`; by
`cosTransform_shift_add` and `cosTransform_const_mul`, twice its transform is the shift pair of
the kernel at `k`, so
`the_strip_shrinks` at `s = |c|` (nothing to do at `c = 0`) and
`max (max (Δ² − k c²) 0 − c²) 0 = max (Δ² − (k + 1) c²) 0` give

  > every zero of the transform of `cosh(c v)ⁿ · f v` lies in `|Im z| ≤ √(max (Δ² − n c²) 0)`
  > (`the_cosh_steps_shrink_the_strip`).

## §3 — `cosh(√(2t/n) v)ⁿ` rises to `e^{t v²}`

With `stepWidth t n = √(2t/n)`: `(1 + t v²/n)ⁿ ≤ cosh(√(2t/n) v)ⁿ ≤ e^{t v²}` (`le_cosh_step`, from
`1 + y²/2 ≤ cosh y`; `cosh_step_le_exp`), so `cosh(√(2t/n) v)ⁿ → e^{t v²}` (`tendsto_cosh_step`).

## §4 — the transforms converge locally uniformly

On `|Im z| ≤ R` the two transforms differ by at most `∫ (e^{t v²} − cosh(√(2t/n) v)ⁿ) e^{R|v|} |f v|`
(`cosTransform_step_sub_le`), which tends to `0` by dominated convergence (`stepGap_tendsto`), so
the transforms of `cosh(√(2t/n) v)ⁿ · f v` converge locally uniformly on `ℂ` to the transform of
`e^{t v²} · f v` (`cosTransform_step_tendstoLocallyUniformly`).

## §5 — the heat flow shrinks the strip

For `n ≥ 1`, `n · (2t/n) = 2t`, so every zero of the `n`-th transform lies in
`|Im z| ≤ √(max (Δ² − 2t) 0)`. The limit is entire and not identically zero
(`cosTransform_ne_zero`), hence not locally zero anywhere; by `zeros_of_the_limit_are_limits_of_zeros`
each of its zeros is within every `ε > 0` of a zero of some approximant, so

  > for `t ≥ 0` every zero of the transform of `e^{t v²} · f v` lies in `|Im z| ≤ √(max (Δ² − 2t) 0)`
  > (`the_heat_flow_shrinks_the_strip`),

and, at `Δ = 0`, real zeros stay real for every `t ≥ 0` (`the_real_zeros_persist`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheStripShrinks
import RET.Convergence.ZerosOfALimitAreLimitsOfZeros
import Mathlib

namespace RET.Convergence.TheHeatFlowIsTheIteratedBridge

open Complex Filter Topology Set MeasureTheory
open RET.Convergence.TheHeatFamilyOfTheTotal (Dominated norm_cos_le im_mul_ofReal_abs
  abs_im_le_of_mem_ball)
open RET.Convergence.TheHeatFamilyIsAProduct (cosTransform dominated_of_decay
  cosTransform_differentiable cosTransform_ne_zero)
open RET.Convergence.TheStripShrinks (the_strip_shrinks cosTransform_shift_add)

/-! ## §1 — the `cosh`-weighted profiles keep every hypothesis -/

theorem cosTransform_const_mul (k : ℝ) (g : ℝ → ℝ) (z : ℂ) :
    cosTransform (fun v => k * g v) z = k * cosTransform g z := by
  unfold cosTransform
  refine Eq.trans ?_ (integral_const_mul (μ := volume) (k : ℂ)
    (fun v : ℝ => (g v : ℂ) * Complex.cos (z * v)))
  congr 1; funext v
  push_cast; ring

theorem cosh_pow_le (c : ℝ) (k : ℕ) (v : ℝ) :
    Real.cosh (c * v) ^ k ≤ Real.exp (k * c ^ 2 / 2 * v ^ 2) := by
  calc Real.cosh (c * v) ^ k ≤ Real.exp ((c * v) ^ 2 / 2) ^ k :=
        pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) k
    _ = Real.exp (k * c ^ 2 / 2 * v ^ 2) := by rw [← Real.exp_nat_mul]; ring_nf

theorem coshWeighted_decay {f : ℝ → ℝ} {C a b : ℝ}
    (hdecay : ∀ v, |f v| ≤ C * Real.exp (a * v ^ 2 + b * |v| - Real.exp (2 * |v|) / 4))
    (c : ℝ) (k : ℕ) (v : ℝ) :
    |Real.cosh (c * v) ^ k * f v| ≤
      C * Real.exp ((a + k * c ^ 2 / 2) * v ^ 2 + b * |v| - Real.exp (2 * |v|) / 4) := by
  rw [abs_mul, abs_of_pos (pow_pos (Real.cosh_pos _) _)]
  calc Real.cosh (c * v) ^ k * |f v|
      ≤ Real.exp (k * c ^ 2 / 2 * v ^ 2) *
          (C * Real.exp (a * v ^ 2 + b * |v| - Real.exp (2 * |v|) / 4)) :=
        mul_le_mul (cosh_pow_le c k v) (hdecay v) (abs_nonneg _) (Real.exp_pos _).le
    _ = C * Real.exp ((a + k * c ^ 2 / 2) * v ^ 2 + b * |v| - Real.exp (2 * |v|) / 4) := by
        rw [mul_left_comm, ← Real.exp_add]; ring_nf

/-! ## §2 — `n` cosh steps shrink the strip -/

/-- **`n` cosh steps shrink the strip**: if every zero of the cosine transform of `f` lies in
`|Im z| ≤ Δ`, every zero of the transform of `cosh(c v)ⁿ · f v` lies in
`|Im z| ≤ √(max (Δ² − n c²) 0)`. -/
theorem the_cosh_steps_shrink_the_strip {f : ℝ → ℝ} {C a b : ℝ} (hf : Continuous f)
    (heven : ∀ v, f (-v) = f v)
    (hdecay : ∀ v, |f v| ≤ C * Real.exp (a * v ^ 2 + b * |v| - Real.exp (2 * |v|) / 4))
    (hfne : ∃ v, f v ≠ 0) {Δ c : ℝ} (hΔ : 0 ≤ Δ)
    (hzeros : ∀ z : ℂ, cosTransform f z = 0 → |z.im| ≤ Δ) (n : ℕ) (z : ℂ)
    (hz : cosTransform (fun v => Real.cosh (c * v) ^ n * f v) z = 0) :
    |z.im| ≤ Real.sqrt (max (Δ ^ 2 - n * c ^ 2) 0) := by
  induction n generalizing z with
  | zero =>
    simp only [pow_zero, one_mul] at hz
    have h := hzeros z hz
    simpa [Real.sqrt_sq hΔ, max_eq_left (sq_nonneg Δ)] using h
  | succ k ih =>
    set g : ℝ → ℝ := fun v => Real.cosh (c * v) ^ k * f v
    have hgc : Continuous g := by simp only [g]; fun_prop
    have hge : ∀ v, g (-v) = g v := fun v => by
      simp only [g, mul_neg, Real.cosh_neg, heven]
    have hgd := coshWeighted_decay hdecay c k
    obtain ⟨v₀, hv₀⟩ := hfne
    have hgne : ∃ v, g v ≠ 0 := ⟨v₀, mul_ne_zero (pow_pos (Real.cosh_pos _) _).ne' hv₀⟩
    set Δk := Real.sqrt (max (Δ ^ 2 - k * c ^ 2) 0)
    have hΔk : 0 ≤ Δk := Real.sqrt_nonneg _
    have hΔk2 : Δk ^ 2 = max (Δ ^ 2 - k * c ^ 2) 0 := Real.sq_sqrt (le_max_right _ _)
    have hmax : max (Δk ^ 2 - c ^ 2) 0 = max (Δ ^ 2 - ((k + 1 : ℕ) : ℝ) * c ^ 2) 0 := by
      rw [hΔk2]; push_cast
      rcases le_total (Δ ^ 2 - k * c ^ 2) 0 with h | h
      · rw [max_eq_right h, max_eq_right (by nlinarith [sq_nonneg c]),
          max_eq_right (by nlinarith [sq_nonneg c])]
      · rw [max_eq_left h]; ring_nf
    -- the kernel at `k + 1` is `cosh(|c| v) · g`
    have hkern : (fun v => Real.cosh (c * v) ^ (k + 1) * f v) =
        fun v => Real.cosh (|c| * v) * g v := by
      funext v
      have : Real.cosh (|c| * v) = Real.cosh (c * v) := by
        rcases abs_choice c with h | h <;> rw [h]; simp [neg_mul, Real.cosh_neg]
      rw [this]; simp only [g]; ring
    rw [hkern] at hz
    rcases eq_or_lt_of_le (abs_nonneg c) with hc0 | hcpos
    · -- `c = 0`: no shrink
      have hc : c = 0 := abs_eq_zero.mp hc0.symm
      have hz' : cosTransform g z = 0 := by
        simpa [hc, ← hc0] using hz
      have := ih z hz'
      rw [← hmax]; simp only [hc, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero]
      rw [max_eq_left (sq_nonneg _), Real.sqrt_sq hΔk]
      exact this
    · -- `c ≠ 0`: the strip lemma at `s = |c|`
      have hpair : cosTransform g (z + |c| * I) + cosTransform g (z - |c| * I) = 0 := by
        rw [cosTransform_shift_add (dominated_of_decay hgc hgd) |c| z]
        have h2 := cosTransform_const_mul 2 (fun v => Real.cosh (|c| * v) * g v) z
        simp only [← mul_assoc] at h2
        rw [h2, hz, mul_zero]
      have := the_strip_shrinks hgc hge hgd hgne hΔk hcpos (fun w hw => ih w hw) z hpair
      rwa [sq_abs, hmax] at this

/-! ## §3 — `cosh(√(2t/n) v)ⁿ` rises to `e^{t v²}` -/

/-- The step width `√(2t/n)`. -/
noncomputable def stepWidth (t : ℝ) (n : ℕ) : ℝ := Real.sqrt (2 * t / n)

theorem stepWidth_sq {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : stepWidth t n ^ 2 = 2 * t / n :=
  Real.sq_sqrt (by positivity)

theorem one_add_sq_half_le_cosh (y : ℝ) : 1 + y ^ 2 / 2 ≤ Real.cosh y := by
  have h := sum_le_hasSum (Finset.range 2)
    (fun n _ => div_nonneg (by rw [pow_mul]; positivity) (by positivity)) (Real.hasSum_cosh y)
  simpa [Finset.sum_range_succ] using h

theorem cosh_step_le_exp {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (v : ℝ) :
    Real.cosh (stepWidth t n * v) ^ n ≤ Real.exp (t * v ^ 2) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp only [pow_zero]; exact Real.one_le_exp (by positivity)
  · refine (cosh_pow_le _ n v).trans (le_of_eq ?_)
    rw [stepWidth_sq ht]
    congr 1
    field_simp

theorem le_cosh_step {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (v : ℝ) :
    (1 + t * v ^ 2 / n) ^ n ≤ Real.cosh (stepWidth t n * v) ^ n := by
  refine pow_le_pow_left₀
    (add_nonneg zero_le_one (div_nonneg (mul_nonneg ht (sq_nonneg v)) (Nat.cast_nonneg n))) ?_ n
  refine le_trans (le_of_eq ?_) (one_add_sq_half_le_cosh _)
  rw [mul_pow, stepWidth_sq ht]
  ring

theorem tendsto_cosh_step {t : ℝ} (ht : 0 ≤ t) (v : ℝ) :
    Tendsto (fun n : ℕ => Real.cosh (stepWidth t n * v) ^ n) atTop (𝓝 (Real.exp (t * v ^ 2))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (Real.tendsto_one_add_div_pow_exp (t * v ^ 2))
    tendsto_const_nhds (fun n => le_cosh_step ht n v) (fun n => cosh_step_le_exp ht n v)

/-! ## §4 — the transforms converge locally uniformly -/

section Flow

variable {f : ℝ → ℝ} {C a b : ℝ}

/-- The gap integrand between the heat weight and the `n`-th cosh weight. -/
noncomputable def stepGapIntegrand (f : ℝ → ℝ) (t R : ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  (Real.exp (t * v ^ 2) - Real.cosh (stepWidth t n * v) ^ n) * Real.exp (R * |v|) * |f v|

theorem heatWeighted_decay
    (hdecay : ∀ v, |f v| ≤ C * Real.exp (a * v ^ 2 + b * |v| - Real.exp (2 * |v|) / 4)) (t v : ℝ) :
    |Real.exp (t * v ^ 2) * f v| ≤
      C * Real.exp ((a + t) * v ^ 2 + b * |v| - Real.exp (2 * |v|) / 4) := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (t * v ^ 2) * |f v|
      ≤ Real.exp (t * v ^ 2) * (C * Real.exp (a * v ^ 2 + b * |v| - Real.exp (2 * |v|) / 4)) :=
        mul_le_mul_of_nonneg_left (hdecay v) (Real.exp_pos _).le
    _ = C * Real.exp ((a + t) * v ^ 2 + b * |v| - Real.exp (2 * |v|) / 4) := by
        rw [mul_left_comm, ← Real.exp_add]; ring_nf

theorem stepGap_tendsto (hf : Continuous f)
    (hdecay : ∀ v, |f v| ≤ C * Real.exp (a * v ^ 2 + b * |v| - Real.exp (2 * |v|) / 4))
    {t : ℝ} (ht : 0 ≤ t) (R : ℝ) :
    Tendsto (fun n : ℕ => ∫ v, stepGapIntegrand f t R n v) atTop (𝓝 0) := by
  have hφ : Continuous (fun v => Real.exp (t * v ^ 2) * f v) := by fun_prop
  have hdom := (dominated_of_decay hφ (heatWeighted_decay hdecay t)).2 R
  have h := tendsto_integral_of_dominated_convergence (μ := volume)
    (F := fun n v => stepGapIntegrand f t R n v) (f := fun _ => (0 : ℝ))
    (fun v => Real.exp (R * |v|) * |Real.exp (t * v ^ 2) * f v|)
    (fun n => Continuous.aestronglyMeasurable (by unfold stepGapIntegrand stepWidth; fun_prop))
    hdom
    (fun n => Eventually.of_forall fun v => by
      have h1 : 0 ≤ Real.exp (t * v ^ 2) - Real.cosh (stepWidth t n * v) ^ n :=
        sub_nonneg.mpr (cosh_step_le_exp ht n v)
      have h2 : Real.exp (t * v ^ 2) - Real.cosh (stepWidth t n * v) ^ n ≤ Real.exp (t * v ^ 2) := by
        have := pow_pos (Real.cosh_pos (stepWidth t n * v)) n; linarith
      unfold stepGapIntegrand
      beta_reduce
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_mul, abs_of_pos (Real.exp_pos _)]
      have := Real.exp_pos (R * |v|)
      have := abs_nonneg (f v)
      calc (Real.exp (t * v ^ 2) - Real.cosh (stepWidth t n * v) ^ n) * Real.exp (R * |v|) * |f v|
          ≤ Real.exp (t * v ^ 2) * Real.exp (R * |v|) * |f v| := by gcongr
        _ = Real.exp (R * |v|) * (Real.exp (t * v ^ 2) * |f v|) := by ring)
    (Eventually.of_forall fun v => by
      have := ((tendsto_const_nhds (x := Real.exp (t * v ^ 2))).sub (tendsto_cosh_step ht v)).mul_const
        (Real.exp (R * |v|) * |f v|)
      simpa [stepGapIntegrand, mul_assoc] using this)
  simpa using h

theorem cosTransform_step_sub_le (hf : Continuous f)
    (hdecay : ∀ v, |f v| ≤ C * Real.exp (a * v ^ 2 + b * |v| - Real.exp (2 * |v|) / 4))
    {t R : ℝ} (ht : 0 ≤ t) (n : ℕ) {z : ℂ} (hz : |z.im| ≤ R) :
    ‖cosTransform (fun v => Real.exp (t * v ^ 2) * f v) z -
      cosTransform (fun v => Real.cosh (stepWidth t n * v) ^ n * f v) z‖ ≤
      ∫ v, stepGapIntegrand f t R n v := by
  have hφ : Continuous (fun v => Real.exp (t * v ^ 2) * f v) := by fun_prop
  have hψ : Continuous (fun v => Real.cosh (stepWidth t n * v) ^ n * f v) := by fun_prop
  have hd1 := dominated_of_decay hφ (heatWeighted_decay hdecay t)
  have hd2 := dominated_of_decay hψ (coshWeighted_decay hdecay (stepWidth t n) n)
  have hint : Integrable (stepGapIntegrand f t R n) := by
    have h1 := hd1.2 R
    have h2 := hd2.2 R
    refine (h1.sub h2).congr (Eventually.of_forall fun v => ?_)
    simp only [Pi.sub_apply, stepGapIntegrand, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (pow_pos (Real.cosh_pos _) _)]
    ring
  unfold cosTransform
  rw [← integral_sub (RET.Convergence.TheStripShrinks.cosTransform_integrable hd1 z)
    (RET.Convergence.TheStripShrinks.cosTransform_integrable hd2 z)]
  refine norm_integral_le_of_norm_le hint (Eventually.of_forall fun v => ?_)
  have e : ((Real.exp (t * v ^ 2) * f v : ℝ) : ℂ) * Complex.cos (z * v) -
      ((Real.cosh (stepWidth t n * v) ^ n * f v : ℝ) : ℂ) * Complex.cos (z * v) =
      (((Real.exp (t * v ^ 2) - Real.cosh (stepWidth t n * v) ^ n) * f v : ℝ) : ℂ) *
        Complex.cos (z * v) := by push_cast; ring
  have h1 : 0 ≤ Real.exp (t * v ^ 2) - Real.cosh (stepWidth t n * v) ^ n :=
    sub_nonneg.mpr (cosh_step_le_exp ht n v)
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
  have hC := norm_cos_le (z * v)
  rw [im_mul_ofReal_abs] at hC
  have hC' : ‖Complex.cos (z * v)‖ ≤ Real.exp (R * |v|) :=
    hC.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz (abs_nonneg v)))
  have hk := abs_nonneg (f v)
  unfold stepGapIntegrand
  calc (Real.exp (t * v ^ 2) - Real.cosh (stepWidth t n * v) ^ n) * |f v| * ‖Complex.cos (z * v)‖
      ≤ (Real.exp (t * v ^ 2) - Real.cosh (stepWidth t n * v) ^ n) * |f v| * Real.exp (R * |v|) := by
        gcongr
    _ = _ := by ring

theorem cosTransform_step_tendstoLocallyUniformly (hf : Continuous f)
    (hdecay : ∀ v, |f v| ≤ C * Real.exp (a * v ^ 2 + b * |v| - Real.exp (2 * |v|) / 4))
    {t : ℝ} (ht : 0 ≤ t) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) => cosTransform (fun v => Real.cosh (stepWidth t n * v) ^ n * f v))
      (cosTransform (fun v => Real.exp (t * v ^ 2) * f v)) atTop Set.univ := by
  rw [tendstoLocallyUniformlyOn_univ, Metric.tendstoLocallyUniformly_iff]
  intro ε hε x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
  filter_upwards [(tendsto_order.1 (stepGap_tendsto hf hdecay ht (|x.im| + 1))).2 ε hε]
    with n hn y hy
  rw [dist_eq_norm]
  exact (cosTransform_step_sub_le hf hdecay ht n (abs_im_le_of_mem_ball hy)).trans_lt hn

end Flow

/-! ## §5 — the heat flow shrinks the strip -/

open RET.Convergence.ZerosOfALimitAreLimitsOfZeros (zeros_of_the_limit_are_limits_of_zeros)

/-- **The heat flow shrinks the strip**: if every zero of the cosine transform of `f` lies in
`|Im z| ≤ Δ`, then for `t ≥ 0` every zero of the transform of `e^{t v²} · f v` lies in
`|Im z| ≤ √(max (Δ² − 2t) 0)`. -/
theorem the_heat_flow_shrinks_the_strip {f : ℝ → ℝ} {C a b : ℝ} (hf : Continuous f)
    (heven : ∀ v, f (-v) = f v)
    (hdecay : ∀ v, |f v| ≤ C * Real.exp (a * v ^ 2 + b * |v| - Real.exp (2 * |v|) / 4))
    (hfne : ∃ v, f v ≠ 0) {Δ t : ℝ} (hΔ : 0 ≤ Δ) (ht : 0 ≤ t)
    (hzeros : ∀ z : ℂ, cosTransform f z = 0 → |z.im| ≤ Δ) (z : ℂ)
    (hz : cosTransform (fun v => Real.exp (t * v ^ 2) * f v) z = 0) :
    |z.im| ≤ Real.sqrt (max (Δ ^ 2 - 2 * t) 0) := by
  set Δt := Real.sqrt (max (Δ ^ 2 - 2 * t) 0)
  set Fn : ℕ → ℂ → ℂ := fun n => cosTransform (fun v => Real.cosh (stepWidth t n * v) ^ n * f v)
  set F := cosTransform (fun v => Real.exp (t * v ^ 2) * f v)
  -- the approximants' zeros lie in the strip
  have hFn : ∀ n : ℕ, 1 ≤ n → ∀ w, Fn n w = 0 → |w.im| ≤ Δt := by
    intro n hn w hw
    have h := the_cosh_steps_shrink_the_strip hf heven hdecay hfne hΔ hzeros n w hw
    have hnc : (n : ℝ) * stepWidth t n ^ 2 = 2 * t := by
      rw [stepWidth_sq ht]; field_simp
    rwa [hnc] at h
  -- the limit
  have hφ : Continuous (fun v => Real.exp (t * v ^ 2) * f v) := by fun_prop
  have hφe : ∀ v, Real.exp (t * (-v) ^ 2) * f (-v) = Real.exp (t * v ^ 2) * f v := fun v => by
    rw [neg_sq, heven]
  have hφne : ∃ v, Real.exp (t * v ^ 2) * f v ≠ 0 := by
    obtain ⟨v, hv⟩ := hfne; exact ⟨v, mul_ne_zero (Real.exp_pos _).ne' hv⟩
  have hFd : Differentiable ℂ F :=
    cosTransform_differentiable (dominated_of_decay hφ (heatWeighted_decay hdecay t))
  have hnt : ¬ ∀ᶠ w in 𝓝 z, F w = 0 := by
    intro hev
    obtain ⟨w, hw⟩ := cosTransform_ne_zero hφ hφe (heatWeighted_decay hdecay t) hφne
    have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun x _ => hFd.analyticAt x) isPreconnected_univ (mem_univ z) hev (mem_univ w)
    exact hw this
  have hFnd : ∀ᶠ n in atTop, DifferentiableOn ℂ (Fn n) Set.univ :=
    Eventually.of_forall fun n => (cosTransform_differentiable (dominated_of_decay (by fun_prop)
      (coshWeighted_decay hdecay (stepWidth t n) n))).differentiableOn
  have hlim := cosTransform_step_tendstoLocallyUniformly hf hdecay ht
  -- every `ε`
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hev := zeros_of_the_limit_are_limits_of_zeros isOpen_univ hFnd hFd.differentiableOn hlim
    (mem_univ z) hz hnt hε
  obtain ⟨n, hn⟩ := (hev.and (eventually_ge_atTop 1)).exists
  obtain ⟨⟨w, hw, hw0⟩, hn1⟩ := hn
  have hwΔ := hFn n hn1 w hw0
  have hd : |z.im - w.im| < ε := by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    rw [norm_sub_rev] at hw
    exact lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (z - w)) hw
  have := abs_sub_abs_le_abs_sub z.im w.im
  linarith

/-- **Real zeros persist under the heat flow**: if every zero of the cosine transform of `f` is
real, then so is every zero of the transform of `e^{t v²} · f v`, for every `t ≥ 0`. -/
theorem the_real_zeros_persist {f : ℝ → ℝ} {C a b : ℝ} (hf : Continuous f)
    (heven : ∀ v, f (-v) = f v)
    (hdecay : ∀ v, |f v| ≤ C * Real.exp (a * v ^ 2 + b * |v| - Real.exp (2 * |v|) / 4))
    (hfne : ∃ v, f v ≠ 0) (hreal : ∀ z : ℂ, cosTransform f z = 0 → z.im = 0)
    {t : ℝ} (ht : 0 ≤ t) (z : ℂ) (hz : cosTransform (fun v => Real.exp (t * v ^ 2) * f v) z = 0) :
    z.im = 0 := by
  have h := the_heat_flow_shrinks_the_strip hf heven hdecay hfne le_rfl ht
    (fun w hw => by rw [hreal w hw, abs_zero]) z hz
  have h0 : max ((0 : ℝ) ^ 2 - 2 * t) 0 = 0 := max_eq_right (by nlinarith)
  rw [h0, Real.sqrt_zero] at h
  exact abs_nonpos_iff.mp h

/-- **Capstone — the heat flow is the iterated bridge.** For `f` continuous, even, nonzero, with the
kernel's decay, and `0 ≤ Δ` with every zero of its cosine transform in `|Im z| ≤ Δ`: every zero of the
transform of `cosh(c v)ⁿ · f v` lies in `|Im z| ≤ √(max (Δ² − n c²) 0)`; those transforms at
`c = √(2t/n)` converge locally uniformly to the transform of `e^{t v²} · f v` for `t ≥ 0`; and every
zero of that transform lies in `|Im z| ≤ √(max (Δ² − 2t) 0)`. -/
theorem the_heat_flow_is_the_iterated_bridge {f : ℝ → ℝ} {C a b : ℝ} (hf : Continuous f)
    (heven : ∀ v, f (-v) = f v)
    (hdecay : ∀ v, |f v| ≤ C * Real.exp (a * v ^ 2 + b * |v| - Real.exp (2 * |v|) / 4))
    (hfne : ∃ v, f v ≠ 0) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hzeros : ∀ z : ℂ, cosTransform f z = 0 → |z.im| ≤ Δ) :
    (∀ (c : ℝ) (n : ℕ) (z : ℂ), cosTransform (fun v => Real.cosh (c * v) ^ n * f v) z = 0 →
      |z.im| ≤ Real.sqrt (max (Δ ^ 2 - n * c ^ 2) 0)) ∧
    (∀ t : ℝ, 0 ≤ t → TendstoLocallyUniformlyOn
      (fun (n : ℕ) => cosTransform (fun v => Real.cosh (stepWidth t n * v) ^ n * f v))
      (cosTransform (fun v => Real.exp (t * v ^ 2) * f v)) atTop Set.univ) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ z : ℂ, cosTransform (fun v => Real.exp (t * v ^ 2) * f v) z = 0 →
      |z.im| ≤ Real.sqrt (max (Δ ^ 2 - 2 * t) 0)) :=
  ⟨fun _ n z hz => the_cosh_steps_shrink_the_strip hf heven hdecay hfne hΔ hzeros n z hz,
    fun _ ht => cosTransform_step_tendstoLocallyUniformly hf hdecay ht,
    fun _ ht z hz => the_heat_flow_shrinks_the_strip hf heven hdecay hfne hΔ ht hzeros z hz⟩

/-! ## Axiom footprint -/

#print axioms cosTransform_const_mul
#print axioms coshWeighted_decay
#print axioms the_cosh_steps_shrink_the_strip
#print axioms tendsto_cosh_step
#print axioms stepGap_tendsto
#print axioms cosTransform_step_sub_le
#print axioms cosTransform_step_tendstoLocallyUniformly
#print axioms the_heat_flow_shrinks_the_strip
#print axioms the_real_zeros_persist
#print axioms the_heat_flow_is_the_iterated_bridge

end RET.Convergence.TheHeatFlowIsTheIteratedBridge
