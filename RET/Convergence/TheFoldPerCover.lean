/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheFoldPerCover — the fold, cover by cover: each winding `n ≥ 1` of the sink half is read by both
  ends at once, and the spectral pole's reading is the sum of these two-ended cover readings

## The two-ended reading of one cover

The sink half's heat trace is the sum over the windings, `ω(x) = ∑_{n ≥ 1} e^{−π n² x}`
(`TheFoldAtTheJointNode.omega_hasSum`). The winding `n` contributes, read by the source end `x^{s/2}` and
the sink end `x^{(1−s)/2}` over the sink half:

  > `coverFold n s := ∫_{x > 1} e^{−π n² x} · (x^{s/2 − 1} + x^{(1−s)/2 − 1}) dx`

## The fold is the sum of the cover readings

  > `completedRiemannZeta₀ s = ∑_{n ≥ 1} coverFold n s` (`the_fold_per_cover`)
  > `completedRiemannZeta s = ∑_{n ≥ 1} coverFold n s − 1/s − 1/(1−s)` (`the_fold_per_cover_completed`)

for every `s ∈ ℂ`. The interchange of the sum over covers with the reading over the sink half is
controlled by one comparison: for `n ≥ 1` and `x ≥ 1`, `n² x ≥ n² + x − 1`, so each cover's term is at most
`e^{−π n²}` times one integrable profile (`cover_term_norm_le`), and `∑ e^{−π n²}` converges.

Each cover reading `coverFold n s` is carried to itself by the exchange `s ↦ 1 − s`
(`coverFold_one_sub`): the source end and the sink end trade places.

## Each cover enters through its own reading

Rescaling the sink half by the cover's square, `x = y/n²`, factors each end
(`end_term_scales`, `sq_cpow_half`):

  > `coverFold n s = n^{−s} · T(s/2, n²) + n^{−(1−s)} · T((1−s)/2, n²)` (`coverFold_factors`)

with `T(w, b) := ∫_{y > b} e^{−π y} y^{w − 1} dy`, the spectral pole's reading above the scale `b`. The
cover `n` enters at the source end through its own reading `n^{−s}` and at the sink end through
`n^{−(1−s)}`; these readings are completely multiplicative, so composing covers multiplies them. The
node equation, cover by cover (`the_node_equation_per_cover`):

  > `Λ(s) = ∑_{n ≥ 1} (n^{−s} T(s/2, n²) + n^{−(1−s)} T((1−s)/2, n²)) − 1/s − 1/(1−s)`

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheFoldAtTheJointNode
import Mathlib

namespace RET.Convergence.TheFoldPerCover

open Complex Real MeasureTheory
open RET.Convergence.TheFoldAtTheJointNode (omega omega_hasSum the_fold)

/-! ## §1 — the two-ended reading -/

/-- The two ends' reading of the scale at `x`: source `x^{s/2 − 1}` and sink `x^{(1−s)/2 − 1}`. -/
noncomputable def ends (s : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (s / 2 - 1) + (x : ℂ) ^ ((1 - s) / 2 - 1)

/-- The winding `n`'s term. -/
noncomputable def coverTerm (s : ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  ((Real.exp (-π * (n : ℝ) ^ 2 * x) : ℝ) : ℂ) * ends s x

/-- The **two-ended reading of the cover `n`** over the sink half. -/
noncomputable def coverFold (n : ℕ) (s : ℂ) : ℂ := ∫ x in Set.Ioi (1 : ℝ), coverTerm s n x

/-- **F — each cover reading is carried to itself by the exchange of the ends.** -/
theorem coverFold_one_sub (n : ℕ) (s : ℂ) : coverFold n (1 - s) = coverFold n s := by
  unfold coverFold coverTerm ends
  congr 1; funext x
  rw [show (1 - (1 - s)) / 2 - 1 = s / 2 - 1 by ring]
  ring

/-! ## §2 — the domination -/

/-- The exponent that bounds both ends' readings on `x ≥ 1`. -/
noncomputable def cExp (s : ℂ) : ℝ := |s.re| / 2 + 1

theorem ends_norm_le (s : ℂ) {x : ℝ} (hx : 1 ≤ x) : ‖ends s x‖ ≤ 2 * x ^ cExp s := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  unfold ends
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have ha : (s / 2 - 1 : ℂ).re ≤ cExp s := by
    unfold cExp
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
    have := le_abs_self s.re; linarith
  have hb : ((1 - s) / 2 - 1 : ℂ).re ≤ cExp s := by
    unfold cExp
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
    have := neg_abs_le s.re; linarith
  have h1 := Real.rpow_le_rpow_of_exponent_le hx ha
  have h2 := Real.rpow_le_rpow_of_exponent_le hx hb
  linarith

theorem exp_le_profile {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 1 ≤ x) :
    Real.exp (-π * (n : ℝ) ^ 2 * x) ≤ Real.exp (-π * (n : ℝ) ^ 2) * (Real.exp π * Real.exp (-π * x)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hpi := Real.pi_pos
  nlinarith [mul_nonneg (sub_nonneg.mpr hn2) (sub_nonneg.mpr hx)]

/-- The **profile**: one integrable function dominating every cover's term, up to `e^{−π n²}`. -/
noncomputable def profile (s : ℂ) (x : ℝ) : ℝ := 2 * x ^ cExp s * (Real.exp π * Real.exp (-π * x))

theorem profile_integrableOn (s : ℂ) : IntegrableOn (profile s) (Set.Ioi 1) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := cExp s) (p := 1) (b := π)
    (by unfold cExp; have := abs_nonneg s.re; linarith) le_rfl Real.pi_pos
  have h1 := (h.mono_set (Set.Ioi_subset_Ioi zero_le_one)).const_mul (2 * Real.exp π)
  refine IntegrableOn.congr_fun h1 (fun x hx => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, profile]
  ring

theorem cover_term_norm_le (s : ℂ) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 1 ≤ x) :
    ‖coverTerm s n x‖ ≤ Real.exp (-π * (n : ℝ) ^ 2) * profile s x := by
  unfold coverTerm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have he := exp_le_profile hn hx
  have hk := ends_norm_le s hx
  have hp : 0 ≤ Real.exp π * Real.exp (-π * x) := by positivity
  calc Real.exp (-π * (n : ℝ) ^ 2 * x) * ‖ends s x‖
      ≤ (Real.exp (-π * (n : ℝ) ^ 2) * (Real.exp π * Real.exp (-π * x))) * (2 * x ^ cExp s) :=
        mul_le_mul he hk (norm_nonneg _) (by positivity)
    _ = Real.exp (-π * (n : ℝ) ^ 2) * profile s x := by unfold profile; ring

theorem ends_continuousOn (s : ℂ) : ContinuousOn (ends s) (Set.Ioi 0) := by
  intro x hx
  have hx0 : x ≠ 0 := ne_of_gt hx
  unfold ends
  exact ((continuousAt_ofReal_cpow_const x _ (Or.inr hx0)).add
    (continuousAt_ofReal_cpow_const x _ (Or.inr hx0))).continuousWithinAt

theorem coverTerm_integrableOn (s : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (coverTerm s n) (Set.Ioi 1) := by
  have hmeas : AEStronglyMeasurable (coverTerm s n) (volume.restrict (Set.Ioi (1 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have hc : ContinuousOn (fun x : ℝ => ((Real.exp (-π * (n : ℝ) ^ 2 * x) : ℝ) : ℂ)) (Set.Ioi 1) :=
      (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn
    exact hc.mul ((ends_continuousOn s).mono (Set.Ioi_subset_Ioi zero_le_one))
  refine Integrable.mono' ((profile_integrableOn s).const_mul (Real.exp (-π * (n : ℝ) ^ 2))) hmeas ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  exact cover_term_norm_le s hn (le_of_lt hx)

/-! ## §3 — the fold is the sum of the cover readings -/

theorem summable_cover_norms (s : ℂ) :
    Summable (fun n : ℕ => ∫ x in Set.Ioi (1 : ℝ), ‖coverTerm s (n + 1) x‖) := by
  set C := ∫ x in Set.Ioi (1 : ℝ), profile s x
  have hbound : ∀ n : ℕ, (∫ x in Set.Ioi (1 : ℝ), ‖coverTerm s (n + 1) x‖)
      ≤ Real.exp (-(n : ℝ)) * C := by
    intro n
    have hle : (∫ x in Set.Ioi (1 : ℝ), ‖coverTerm s (n + 1) x‖)
        ≤ ∫ x in Set.Ioi (1 : ℝ), Real.exp (-π * ((n + 1 : ℕ) : ℝ) ^ 2) * profile s x := by
      refine setIntegral_mono_on (coverTerm_integrableOn s (by omega)).norm
        ((profile_integrableOn s).const_mul _) measurableSet_Ioi fun x hx => ?_
      exact cover_term_norm_le s (by omega) (le_of_lt hx)
    rw [integral_const_mul] at hle
    refine hle.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · apply Real.exp_le_exp.mpr
      push_cast
      have := Real.pi_gt_three
      nlinarith [sq_nonneg ((n : ℝ) + 1)]
    · refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
      unfold profile
      have : (0 : ℝ) < x := lt_trans one_pos hx
      positivity
  refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) hbound ?_
  exact Real.summable_exp_neg_nat.mul_right C

/-- **F — THE FOLD PER COVER.** The spectral pole's reading is the sum over the windings `n ≥ 1` of
their two-ended readings. -/
theorem the_fold_per_cover (s : ℂ) :
    completedRiemannZeta₀ s = ∑' n : ℕ, coverFold (n + 1) s := by
  rw [the_fold]
  unfold coverFold
  rw [integral_tsum_of_summable_integral_norm (fun n => coverTerm_integrableOn s (by omega))
    (summable_cover_norms s)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
  have hs := ((omega_hasSum hx0).map Complex.ofRealCLM Complex.ofRealCLM.continuous).mul_right
    (ends s x)
  simp only [Function.comp_def, Complex.ofRealCLM_apply] at hs
  change (omega x : ℂ) * ends s x = _
  rw [← hs.tsum_eq]
  unfold coverTerm
  congr 1; funext n
  push_cast
  ring

/-- **F — THE FOLD PER COVER, COMPLETED.** -/
theorem the_fold_per_cover_completed (s : ℂ) :
    completedRiemannZeta s = (∑' n : ℕ, coverFold (n + 1) s) - 1 / s - 1 / (1 - s) := by
  rw [completedRiemannZeta_eq, the_fold_per_cover]

/-! ## §4 — each cover's reading factors: the cover's own reading times a tail at the joint node -/

/-- The **tail** of the spectral pole's reading above the scale `b`. -/
noncomputable def tail (w : ℂ) (b : ℝ) : ℂ :=
  ∫ y in Set.Ioi b, ((Real.exp (-π * y) : ℝ) : ℂ) * (y : ℂ) ^ (w - 1)

/-- A term `e^{−π n² x} f(x)` is integrable on the sink half when `f` is continuous and grows at most like
the profile. -/
theorem term_integrableOn (s : ℂ) {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Ioi 0)) (hb : ∀ x : ℝ, 1 ≤ x → ‖f x‖ ≤ 2 * x ^ cExp s) :
    IntegrableOn (fun x : ℝ => ((Real.exp (-π * (n : ℝ) ^ 2 * x) : ℝ) : ℂ) * f x) (Set.Ioi 1) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => ((Real.exp (-π * (n : ℝ) ^ 2 * x) : ℝ) : ℂ) * f x)
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have hc : ContinuousOn (fun x : ℝ => ((Real.exp (-π * (n : ℝ) ^ 2 * x) : ℝ) : ℂ)) (Set.Ioi 1) :=
      (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn
    exact hc.mul (hf.mono (Set.Ioi_subset_Ioi zero_le_one))
  refine Integrable.mono' ((profile_integrableOn s).const_mul (Real.exp (-π * (n : ℝ) ^ 2))) hmeas ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  have hx1 : 1 ≤ x := le_of_lt hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have he := exp_le_profile hn hx1
  have hk := hb x hx1
  calc Real.exp (-π * (n : ℝ) ^ 2 * x) * ‖f x‖
      ≤ (Real.exp (-π * (n : ℝ) ^ 2) * (Real.exp π * Real.exp (-π * x))) * (2 * x ^ cExp s) :=
        mul_le_mul he hk (norm_nonneg _) (by positivity)
    _ = Real.exp (-π * (n : ℝ) ^ 2) * profile s x := by unfold profile; ring

theorem source_end_norm_le (s : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖(x : ℂ) ^ (s / 2 - 1)‖ ≤ 2 * x ^ cExp s := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have ha : (s / 2 - 1 : ℂ).re ≤ cExp s := by
    unfold cExp
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
    have := le_abs_self s.re; linarith
  have h1 := Real.rpow_le_rpow_of_exponent_le hx ha
  have h2 : 0 ≤ x ^ cExp s := Real.rpow_nonneg hx0.le _
  linarith

theorem sink_end_norm_le (s : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖(x : ℂ) ^ ((1 - s) / 2 - 1)‖ ≤ 2 * x ^ cExp s := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hb : ((1 - s) / 2 - 1 : ℂ).re ≤ cExp s := by
    unfold cExp
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
    have := neg_abs_le s.re; linarith
  have h1 := Real.rpow_le_rpow_of_exponent_le hx hb
  have h2 : 0 ≤ x ^ cExp s := Real.rpow_nonneg hx0.le _
  linarith

theorem cpow_continuousOn (w : ℂ) : ContinuousOn (fun x : ℝ => (x : ℂ) ^ w) (Set.Ioi 0) :=
  fun x hx => (continuousAt_ofReal_cpow_const x w (Or.inr (ne_of_gt hx))).continuousWithinAt

/-- **F — one end of one cover rescales to the tail above `n²`.** -/
theorem end_term_scales (w : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    (∫ x in Set.Ioi (1 : ℝ), ((Real.exp (-π * (n : ℝ) ^ 2 * x) : ℝ) : ℂ) * (x : ℂ) ^ (w - 1))
      = ((((n : ℝ) ^ 2 : ℝ) : ℂ) ^ w)⁻¹ * tail w ((n : ℝ) ^ 2) := by
  set b : ℝ := (n : ℝ) ^ 2 with hbdef
  have hb : 0 < b := by rw [hbdef]; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                        positivity
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  set h : ℝ → ℂ := fun y => ((Real.exp (-π * y) : ℝ) : ℂ) * ((y : ℂ) / (b : ℂ)) ^ (w - 1)
  have hg : (fun x : ℝ => ((Real.exp (-π * (n : ℝ) ^ 2 * x) : ℝ) : ℂ) * (x : ℂ) ^ (w - 1))
      = fun x => h (b * x) := by
    funext x
    simp only [h]
    rw [show (((b * x : ℝ)) : ℂ) / (b : ℂ) = (x : ℂ) by push_cast; field_simp,
      show -π * (n : ℝ) ^ 2 * x = -π * (b * x) by rw [hbdef]; ring]
  rw [hg, integral_comp_mul_left_Ioi h 1 hb, mul_one]
  have hin : ∫ y in Set.Ioi b, h y
      = ∫ y in Set.Ioi b, ((b : ℂ) ^ (w - 1))⁻¹ * (((Real.exp (-π * y) : ℝ) : ℂ) * (y : ℂ) ^ (w - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : (0 : ℝ) ≤ y := le_of_lt (lt_trans hb hy)
    simp only [h]
    rw [div_eq_mul_inv, show ((b : ℂ))⁻¹ = (((b⁻¹ : ℝ)) : ℂ) by push_cast; rfl,
      Complex.mul_cpow_ofReal_nonneg hy0 (inv_nonneg.mpr hb.le),
      Complex.ofReal_inv,
      Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hb.le]; exact Real.pi_pos.ne)]
    ring
  rw [hin]
  have hconst : (∫ y in Set.Ioi b, ((b : ℂ) ^ (w - 1))⁻¹ * (((Real.exp (-π * y) : ℝ) : ℂ) * (y : ℂ) ^ (w - 1)))
      = ((b : ℂ) ^ (w - 1))⁻¹ * tail w b := integral_const_mul _ _
  rw [hconst]
  have hsplit : (b : ℂ) ^ w = (b : ℂ) * (b : ℂ) ^ (w - 1) := by
    have e : (b : ℂ) ^ w = (b : ℂ) ^ ((1 : ℂ) + (w - 1)) := by congr 1; ring
    rw [e, Complex.cpow_add _ _ hbC, Complex.cpow_one]
  have hbw : (b : ℂ) ^ (w - 1) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hbC h.1
  have key : (b⁻¹ : ℝ) • (((b : ℂ) ^ (w - 1))⁻¹ * tail w b) = ((b : ℂ) ^ w)⁻¹ * tail w b := by
    rw [Complex.real_smul, hsplit]
    push_cast
    field_simp
  exact key

/-- For a cover `n ≥ 1`, `(n²)^{z/2} = n^z`. -/
theorem sq_cpow_half {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    ((((n : ℝ) ^ 2 : ℝ) : ℂ)) ^ (z / 2) = (n : ℂ) ^ z := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog0 : (Complex.log (n : ℂ)).im = 0 := by
    rw [← Complex.natCast_log, Complex.ofReal_im]
  have hlog : (Complex.log (n : ℂ) * 2).im = 0 := by
    rw [Complex.mul_im, hlog0]; simp
  have key := Complex.cpow_mul (x := (n : ℂ)) (y := 2) (z := z / 2)
    (by rw [hlog]; linarith [Real.pi_pos]) (by rw [hlog]; exact Real.pi_pos.le)
  push_cast
  rw [← Complex.cpow_two, ← key]
  congr 1
  ring

/-- **F — EACH COVER'S READING FACTORS.** The cover `n` contributes its own reading `n^{−s}` at the source
end and `n^{−(1−s)}` at the sink end, each times the tail above `n²`. The factors `n^{−s}` are completely
multiplicative: composing covers multiplies them. -/
theorem coverFold_factors (s : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    coverFold n s = (n : ℂ) ^ (-s) * tail (s / 2) ((n : ℝ) ^ 2)
      + (n : ℂ) ^ (-(1 - s)) * tail ((1 - s) / 2) ((n : ℝ) ^ 2) := by
  unfold coverFold coverTerm ends
  have i1 := term_integrableOn s hn (cpow_continuousOn (s / 2 - 1)) (fun x hx => source_end_norm_le s hx)
  have i2 := term_integrableOn s hn (cpow_continuousOn ((1 - s) / 2 - 1))
    (fun x hx => sink_end_norm_le s hx)
  have e : (fun x : ℝ => ((Real.exp (-π * (n : ℝ) ^ 2 * x) : ℝ) : ℂ)
      * ((x : ℂ) ^ (s / 2 - 1) + (x : ℂ) ^ ((1 - s) / 2 - 1)))
      = fun x => ((Real.exp (-π * (n : ℝ) ^ 2 * x) : ℝ) : ℂ) * (x : ℂ) ^ (s / 2 - 1)
        + ((Real.exp (-π * (n : ℝ) ^ 2 * x) : ℝ) : ℂ) * (x : ℂ) ^ ((1 - s) / 2 - 1) := by
    funext x; ring
  rw [e, integral_add i1 i2, end_term_scales _ hn, end_term_scales _ hn, sq_cpow_half hn,
    sq_cpow_half hn, Complex.cpow_neg, Complex.cpow_neg]

/-- **F — THE NODE EQUATION, COVER BY COVER.** `Λ(s) = ∑_{n ≥ 1} (n^{−s} T(s/2, n²) + n^{−(1−s)} T((1−s)/2, n²))
− 1/s − 1/(1−s)`: every cover enters through its own reading at each end. -/
theorem the_node_equation_per_cover (s : ℂ) :
    completedRiemannZeta s =
      (∑' n : ℕ, ((((n + 1 : ℕ) : ℂ)) ^ (-s) * tail (s / 2) ((((n + 1 : ℕ)) : ℝ) ^ 2)
        + (((n + 1 : ℕ) : ℂ)) ^ (-(1 - s)) * tail ((1 - s) / 2) ((((n + 1 : ℕ)) : ℝ) ^ 2)))
        - 1 / s - 1 / (1 - s) := by
  rw [the_fold_per_cover_completed]
  congr 3
  funext n
  exact coverFold_factors s (by omega)

/-! ## Axiom footprint -/

#print axioms coverFold_one_sub
#print axioms ends_norm_le
#print axioms exp_le_profile
#print axioms profile_integrableOn
#print axioms cover_term_norm_le
#print axioms coverTerm_integrableOn
#print axioms summable_cover_norms
#print axioms the_fold_per_cover
#print axioms the_fold_per_cover_completed
#print axioms term_integrableOn
#print axioms end_term_scales
#print axioms sq_cpow_half
#print axioms coverFold_factors
#print axioms the_node_equation_per_cover

end RET.Convergence.TheFoldPerCover
