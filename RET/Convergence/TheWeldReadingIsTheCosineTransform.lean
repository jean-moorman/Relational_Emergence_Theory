/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheWeldReadingIsTheCosineTransform — on the weld, the spectral pole's reading of the loop's heat
  trace is the cosine transform of one real, even kernel, less the two ends' term; so it is real

## The weld kernel

Read the heat trace (with the bedrock winding removed at the ends, `endsRemoved`) along the scale
`x = e^{−2v}`, weighted by the geometric mean `x^{¼}`:

  > `weldKernel v := e^{−v/2} · endsRemoved (e^{−2v})`

* **it is even** (`weldKernel_even`): `v ↦ −v` exchanges the source end `x → 0` with the sink end
  `x → ∞`, and the exchange law (`TheLoopsHeatTraceIsTheCompletedZeta.the_exchange_law`) is exactly the
  statement that the geometric-mean weighting makes the kernel symmetric;
* **it is real** (`weldKernel_im`): every term of the heat trace is a real Gaussian;
* **it is integrable** (`weldKernel_integrable`): the spectral pole's reading converges on the whole
  plane (the entire `Λ₀` of the functional-equation pair), carried to `ℝ` by `x = e^{−2v}`.

## The weld reading

`the_weld_reading_is_the_cosine_transform`: for every real `t`,

  > `spectralPoleReading (½ + i t) = ∫ weldKernel v · cos (t v) dv − 1 / (¼ + t²)`

The integral is the spectral pole's reading on the weld — the whole continuum of spectral characters
`cos (t v)` against one kernel. The last term is the two ends' contribution, `1/s + 1/(1 − s)` at
`s = ½ + i t`.

`the_weld_reading_is_real` follows: on the weld the reading is real, since the kernel is real and even.
With `spectralPoleReading = completedRiemannZeta` off `s = 0, 1`
(`TheSpectralPoleReadingIsUnique.spectralPoleReading_eq_completedRiemannZeta`), this is the completed
zeta on the critical line.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheLoopsHeatTraceIsTheCompletedZeta
import RET.Convergence.TheSpectralPoleReadingIsUnique
import Mathlib

namespace RET.Convergence.TheWeldReadingIsTheCosineTransform

open Complex Real HurwitzZeta MeasureTheory
open RET.Convergence.TheLoopsHeatTraceIsTheCompletedZeta
  (heatTrace the_exchange_law endsRemoved endsRemoved_eq_f_modif)
open RET.Convergence.TheSpectralPoleReadingIsUnique
  (spectralPoleReading spectralPoleReading_eq_ends spectralPoleReading_eq_completedRiemannZeta)

theorem weld_ne_zero (t : ℝ) : (1 / 2 + (t : ℂ) * I) ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

theorem weld_ne_one (t : ℝ) : (1 / 2 + (t : ℂ) * I) ≠ 1 := by
  intro h; have := congrArg Complex.re h; norm_num at this

/-! ## §1 — `endsRemoved` is real and carries the exchange law -/

theorem endsRemoved_im (x : ℝ) : (endsRemoved x).im = 0 := by
  unfold endsRemoved
  simp only [Set.indicator, add_im]
  split_ifs <;> simp

/-- **F — the exchange law on `endsRemoved`.** `endsRemoved (1/x) = x^{½} · endsRemoved x` for `x > 0`:
the bedrock term removed at one end is the exchange image of the one removed at the other. -/
theorem endsRemoved_exchange {x : ℝ} (hx : 0 < x) :
    endsRemoved (1 / x) = ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ) * endsRemoved x := by
  have hfe := the_exchange_law hx
  have hsq : x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hx]; norm_num
  have hinv : (1 / x) ^ (-(1 / 2 : ℝ)) = x ^ (1 / 2 : ℝ) := by
    rw [Real.div_rpow zero_le_one hx.le, Real.one_rpow, Real.rpow_neg hx.le, one_div, inv_inv]
  unfold endsRemoved
  rcases lt_trichotomy x 1 with h | h | h
  · -- x < 1, so 1/x > 1
    have h1 : 1 / x ∈ Set.Ioi (1 : ℝ) := by
      show 1 < 1 / x; rw [lt_div_iff₀ hx]; linarith
    have h2 : 1 / x ∉ Set.Ioo (0 : ℝ) 1 := fun hm => absurd hm.2 (not_lt.mpr (le_of_lt h1))
    have h3 : x ∉ Set.Ioi (1 : ℝ) := fun hm => absurd (lt_trans h (hm : 1 < x)) (lt_irrefl _)
    have h4 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx, h⟩
    rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem h3,
      Set.indicator_of_mem h4, hfe]
    have hc : ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, hsq, Complex.ofReal_one]
    push_cast
    linear_combination hc
  · subst h; simp
  · -- x > 1, so 1/x < 1
    have h1 : 1 / x ∉ Set.Ioi (1 : ℝ) := by
      show ¬ 1 < 1 / x; rw [lt_div_iff₀ hx]; linarith
    have h2 : 1 / x ∈ Set.Ioo (0 : ℝ) 1 := ⟨one_div_pos.mpr hx, by rw [div_lt_one hx]; exact h⟩
    have h3 : x ∈ Set.Ioi (1 : ℝ) := h
    have h4 : x ∉ Set.Ioo (0 : ℝ) 1 := fun hm => absurd hm.2 (not_lt.mpr (le_of_lt h))
    rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Set.indicator_of_mem h3,
      Set.indicator_of_notMem h4, hfe, hinv]
    push_cast
    ring

/-! ## §2 — the weld kernel -/

/-- The **weld kernel**: the heat trace, bedrock removed at the ends, read along `x = e^{−2v}` with the
geometric-mean weight. -/
noncomputable def weldKernel (v : ℝ) : ℂ :=
  ((Real.exp (-(1 / 2) * v) : ℝ) : ℂ) * endsRemoved (Real.exp (-(2 * v)))

/-- **F — the weld kernel is real.** -/
theorem weldKernel_im (v : ℝ) : (weldKernel v).im = 0 := by
  unfold weldKernel
  rw [Complex.mul_im, endsRemoved_im, Complex.ofReal_im]
  ring

/-- **F — THE WELD KERNEL IS EVEN.** The exchange of the ends, `v ↦ −v`, fixes it. -/
theorem weldKernel_even (v : ℝ) : weldKernel (-v) = weldKernel v := by
  unfold weldKernel
  have hx : 0 < Real.exp (2 * v) := Real.exp_pos _
  have e1 : Real.exp (-(2 * v)) = 1 / Real.exp (2 * v) := by rw [Real.exp_neg, one_div]
  have e2 : Real.exp (2 * v) ^ (1 / 2 : ℝ) = Real.exp v := by
    rw [← Real.exp_mul]; ring_nf
  rw [e1, endsRemoved_exchange hx, e2, show -(2 * -v) = 2 * v by ring]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  ring

/-! ## §3 — integrability, from the spectral pole's convergence -/

private theorem rexp_neg_deriv (x : ℝ) :
    HasDerivWithinAt (Real.exp ∘ Neg.neg) (-Real.exp (-x)) Set.univ x :=
  mul_neg_one (Real.exp (-x)) ▸
    ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).hasDerivWithinAt

private theorem rexp_neg_image : Real.exp ∘ Neg.neg '' Set.univ = Set.Ioi 0 := by
  rw [Set.image_comp, Set.image_univ_of_surjective neg_surjective, Set.image_univ, Real.range_exp]

private theorem rexp_neg_injOn : Set.univ.InjOn (Real.exp ∘ Neg.neg) :=
  Real.exp_injective.injOn.comp neg_injective.injOn (Set.univ.mapsTo_univ _)

/-- The Mellin integrand, carried to `ℝ` by `x = e^{−u}`, at exponent `¼`. -/
theorem mellin_integrand_integrable :
    Integrable (fun u : ℝ => ((Real.exp (-(1 / 4) * u) : ℝ) : ℂ) * endsRemoved (Real.exp (-u))) := by
  have hc : MellinConvergent endsRemoved ((1 / 4 : ℝ) : ℂ) := by
    rw [← endsRemoved_eq_f_modif]
    exact ((hurwitzEvenFEPair 0).toStrongFEPair.hasMellin ((1 / 4 : ℝ) : ℂ)).1
  unfold MellinConvergent at hc
  rw [← rexp_neg_image, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun x _ => rexp_neg_deriv x) rexp_neg_injOn] at hc
  rw [← integrableOn_univ]
  refine hc.congr_fun (fun u _ => ?_) MeasurableSet.univ
  simp only [Function.comp_apply, abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul]
  have hpos : (0 : ℝ) ≤ Real.exp (-u) := (Real.exp_pos _).le
  have hr : Real.exp (-u) * Real.exp (-u) ^ ((1 / 4 : ℝ) - 1) = Real.exp (-(1 / 4) * u) := by
    rw [← Real.exp_mul, ← Real.exp_add]; ring_nf
  rw [show ((1 / 4 : ℝ) : ℂ) - 1 = (((1 / 4 : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hpos, ← hr, Complex.ofReal_mul, mul_assoc]
  exact Complex.real_smul

/-- **F — the weld kernel is integrable.** -/
theorem weldKernel_integrable : Integrable weldKernel := by
  have h := (mellin_integrand_integrable).comp_mul_left' (two_ne_zero : (2 : ℝ) ≠ 0)
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [weldKernel]
  congr 3
  ring_nf

/-! ## §4 — the weld reading is the cosine transform -/

/-- The Mellin transform at `¼ + i t/2`, as an integral over `ℝ`. -/
theorem mellin_on_the_weld (t : ℝ) :
    mellin endsRemoved ((1 / 2 + t * I) / 2) =
      ∫ u : ℝ, Complex.exp (-(t / 2 : ℝ) * u * I) *
        (((Real.exp (-(1 / 4) * u) : ℝ) : ℂ) * endsRemoved (Real.exp (-u))) := by
  rw [mellin_eq_fourier, Real.fourier_eq']
  congr 1
  funext u
  have hre : ((1 / 2 + t * I) / 2 : ℂ).re = 1 / 4 := by simp; norm_num
  have him : ((1 / 2 + t * I) / 2 : ℂ).im = t / 2 := by simp
  have hin : ∀ a b : ℝ, inner ℝ a b = b * a := fun a b => rfl
  rw [hre, him]
  simp only [smul_eq_mul, hin]
  congr 2
  push_cast
  field_simp

/-- Substituting `u = 2v`. -/
theorem mellin_on_the_weld_scaled (t : ℝ) :
    mellin endsRemoved ((1 / 2 + t * I) / 2) =
      2 * ∫ v : ℝ, Complex.exp (-(t * v) * I) * weldKernel v := by
  rw [mellin_on_the_weld]
  have h := MeasureTheory.Measure.integral_comp_mul_left
    (fun u : ℝ => Complex.exp (-(t / 2 : ℝ) * u * I) *
      (((Real.exp (-(1 / 4) * u) : ℝ) : ℂ) * endsRemoved (Real.exp (-u)))) 2
  simp only [abs_inv, abs_two] at h
  have e : (fun v : ℝ => Complex.exp (-(t / 2 : ℝ) * ((2 * v : ℝ) : ℂ) * I) *
      (((Real.exp (-(1 / 4) * (2 * v)) : ℝ) : ℂ) * endsRemoved (Real.exp (-(2 * v)))))
      = fun v : ℝ => Complex.exp (-(t * v) * I) * weldKernel v := by
    funext v
    unfold weldKernel
    have h1 : -(((t / 2 : ℝ)) : ℂ) * (((2 * v : ℝ)) : ℂ) * I = -((t : ℂ) * (v : ℂ)) * I := by
      push_cast; ring
    have h2 : -(1 / 4 : ℝ) * (2 * v) = -(1 / 2) * v := by ring
    rw [h1, h2]
  rw [e] at h
  have key : ∀ z : ℂ, z = 2 * ((2 : ℝ)⁻¹ • z) := fun z => by
    rw [Complex.real_smul]; push_cast; field_simp
  rw [h]
  exact key _

/-- The characters `e^{∓ i t v}` against the kernel are integrable. -/
theorem char_mul_integrable (c : ℝ) :
    Integrable (fun v : ℝ => Complex.exp (c * v * I) * weldKernel v) :=
  weldKernel_integrable.bdd_mul (c := 1)
    (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun v => by
      rw [show (c : ℂ) * v * I = ((c * v : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])

/-- **F — THE WELD READING IS THE COSINE TRANSFORM OF THE WELD KERNEL**, less the two ends' term. -/
theorem the_weld_reading_is_the_cosine_transform (t : ℝ) :
    spectralPoleReading (1 / 2 + t * I) =
      (∫ v : ℝ, weldKernel v * (Real.cos (t * v) : ℂ)) - 1 / (1 / 4 + (t : ℂ) ^ 2) := by
  rw [spectralPoleReading_eq_ends (weld_ne_zero t) (weld_ne_one t), mellin_on_the_weld_scaled]
  -- the reflected integral equals the original, by evenness
  have hrefl : (∫ v : ℝ, Complex.exp (-(t * v) * I) * weldKernel v)
      = ∫ v : ℝ, Complex.exp ((t * v) * I) * weldKernel v := by
    rw [← integral_neg_eq_self (fun v : ℝ => Complex.exp (-(t * v) * I) * weldKernel v) volume]
    congr 1; funext v
    rw [weldKernel_even]; push_cast; ring_nf
  have hcos : (∫ v : ℝ, weldKernel v * (Real.cos (t * v) : ℂ))
      = (∫ v : ℝ, Complex.exp (-(t * v) * I) * weldKernel v) := by
    have hsum : (∫ v : ℝ, Complex.exp (-(t * v) * I) * weldKernel v)
        + (∫ v : ℝ, Complex.exp ((t * v) * I) * weldKernel v)
        = 2 * ∫ v : ℝ, weldKernel v * (Real.cos (t * v) : ℂ) := by
      have i1 := char_mul_integrable (-t)
      have i2 := char_mul_integrable t
      rw [← integral_add (by simpa using i1) i2]
      have hpt : (fun v : ℝ => Complex.exp (-(t * v) * I) * weldKernel v
          + Complex.exp ((t * v) * I) * weldKernel v)
          = fun v : ℝ => (2 : ℂ) * (weldKernel v * (Real.cos (t * v) : ℂ)) := by
        funext v
        rw [Complex.ofReal_cos, Complex.cos]
        push_cast
        ring_nf
      rw [hpt]
      exact integral_const_mul (2 : ℂ) (fun v : ℝ => weldKernel v * (Real.cos (t * v) : ℂ))
    rw [← hrefl] at hsum
    linear_combination (-(1 / 2 : ℂ)) * hsum
  rw [hcos]
  have hs : (1 / 2 + (t : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hs' : (1 - (1 / 2 + (t : ℂ) * I)) ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have hq : (1 / 4 + (t : ℂ) ^ 2) ≠ 0 := by
    intro h; have := congrArg Complex.re h
    rw [Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re] at this
    norm_num at this; nlinarith [sq_nonneg t]
  have hends : 1 / (1 / 2 + (t : ℂ) * I) + 1 / (1 - (1 / 2 + (t : ℂ) * I))
      = 1 / (1 / 4 + (t : ℂ) ^ 2) := by
    rw [div_add_div _ _ hs hs', div_eq_div_iff (mul_ne_zero hs hs') hq]
    ring_nf; rw [Complex.I_sq]; ring
  rw [← hends]
  ring

/-- The cosine-weighted kernel is integrable. -/
theorem cos_mul_integrable (t : ℝ) :
    Integrable (fun v : ℝ => weldKernel v * (Real.cos (t * v) : ℂ)) := by
  have h := weldKernel_integrable.bdd_mul (c := 1) (f := fun v : ℝ => ((Real.cos (t * v) : ℝ) : ℂ))
    (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun v => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only; ring

/-- **F — THE WELD READING IS REAL.** The kernel is real and the characters are real on the weld. -/
theorem the_weld_reading_is_real (t : ℝ) : (spectralPoleReading (1 / 2 + t * I)).im = 0 := by
  rw [the_weld_reading_is_the_cosine_transform, Complex.sub_im]
  have hI := integral_im (𝕜 := ℂ) (cos_mul_integrable t)
  simp only [RCLike.im_to_complex] at hI
  have h0 : (fun v : ℝ => (weldKernel v * (Real.cos (t * v) : ℂ)).im) = fun _ => 0 := by
    funext v; rw [Complex.mul_im, weldKernel_im, Complex.ofReal_im]; ring
  have h1 : (∫ v : ℝ, weldKernel v * (Real.cos (t * v) : ℂ)).im = 0 :=
    hI.symm.trans (by simp only [h0, integral_zero])
  rw [h1,
    show (1 / (1 / 4 + (t : ℂ) ^ 2)) = ((1 / (1 / 4 + t ^ 2) : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_im]
  ring

/-! ## §5 — capstone -/

/-- **F (capstone) — THE WELD READING IS THE COSINE TRANSFORM.**

(i) The weld kernel is real, even under the exchange of the ends, and integrable.
(ii) On the weld, the spectral pole's reading is its cosine transform, less the ends' term.
(iii) The weld reading is real; it is `completedRiemannZeta (½ + i t)`. -/
theorem the_weld_reading :
    (∀ v : ℝ, (weldKernel v).im = 0) ∧
    (∀ v : ℝ, weldKernel (-v) = weldKernel v) ∧
    Integrable weldKernel ∧
    (∀ t : ℝ, spectralPoleReading (1 / 2 + t * I) =
      (∫ v : ℝ, weldKernel v * (Real.cos (t * v) : ℂ)) - 1 / (1 / 4 + (t : ℂ) ^ 2)) ∧
    (∀ t : ℝ, (spectralPoleReading (1 / 2 + t * I)).im = 0) ∧
    (∀ t : ℝ, spectralPoleReading (1 / 2 + t * I) = completedRiemannZeta (1 / 2 + t * I)) :=
  ⟨weldKernel_im, weldKernel_even, weldKernel_integrable, the_weld_reading_is_the_cosine_transform,
   the_weld_reading_is_real,
   fun t => spectralPoleReading_eq_completedRiemannZeta (weld_ne_zero t) (weld_ne_one t)⟩

/-! ## Axiom footprint -/

#print axioms endsRemoved_exchange
#print axioms weldKernel_im
#print axioms weldKernel_even
#print axioms mellin_integrand_integrable
#print axioms weldKernel_integrable
#print axioms mellin_on_the_weld
#print axioms mellin_on_the_weld_scaled
#print axioms the_weld_reading_is_the_cosine_transform
#print axioms the_weld_reading_is_real
#print axioms the_weld_reading

end RET.Convergence.TheWeldReadingIsTheCosineTransform
