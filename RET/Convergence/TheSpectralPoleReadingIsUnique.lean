/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheSpectralPoleReadingIsUnique — the spectral pole's reading is characterized, not written down:
  agreeing with the Mellin integral wherever it converges, linear, and covariant under the ruler's moves,
  it is unique off the exponents `0` and `½` and does not exist at them; and its reading of the covers'
  trace at `s/2` is `completedRiemannZeta s`

## What can be read

Three terms of the heat trace survive at the ends of the scale, and the Mellin integral absorbs none
of them on the whole plane:

  * `sinkEnd`     — `1` on `x > 1`;
  * `sourceEnd`   — `x^{−½}` on `0 < x < 1`, the exchange image of `sinkEnd`:
    `sourceEnd x = x^{−½} · sinkEnd (1/x)` (`sourceEnd_is_the_exchange_image`);
  * `bedrockTerm` — `1` at every scale, the bedrock winding `n = 0`'s term.

A function is `Readable` when it has a `Decomp`: a piece whose Mellin integral converges on the whole
plane plus multiples of the three terms. The decomposition is unique (`decomposition_unique`): at
`w = 1` the sink side fixes `sink + bedrock`, and at `w = 0` the source side — where `x^{−3/2}` dominates
`x^{−1}` near `0` (`source_coeff_forces`) — fixes `source` and `bedrock`.

## What a reading is

`IsSpectralReading w R`: on the readable functions `R`

  * agrees with `mellin · w` wherever that integral converges;
  * is additive and homogeneous;
  * is covariant under the ruler's moves: `R (f (a ·)) = a^{−w} · R f` for `a > 0`.

## The three terms' readings are forced

A move by `a` changes `sinkEnd` by a piece supported between `1` and `1/a`, whose reading is
`(1 − a^{−w})/w` (`sinkMove_mellin`). Additivity and covariance then give
`a^{−w} X = X + (1 − a^{−w})/w`, and one move with `a^{−w} ≠ 1` (`exists_move`) forces `X = −1/w`
(`the_sink_end_reading_is_forced`). The same argument at the source end forces `1/(w − ½)`
(`the_source_end_reading_is_forced`). A move leaves the bedrock term where it is, so its reading equals
itself times `a^{−w}` and is forced to `0` (`the_bedrock_reading_is_forced`). The source end's constant
(`1` on `0 < x ≤ 1`) is the bedrock term less the sink end's term, up to a piece on `x ≤ 0`, so it reads
`1/w` (`the_source_constant_reading_is_forced`). Every reading is therefore determined on everything
readable (`every_reading_is_forced`).

Where the three terms' Mellin integral converges, it is the forced value (`three_terms_mellin`):
`−c₁/w + c₂/(w − ½)`, the bedrock term contributing nothing.

## Existence, and the two poles

`canonicalReading` — the forced value on the unique decomposition — is a reading at every `w ≠ 0, ½`
(`the_canonical_reading_is_a_reading`). At `w = 0` the sink end's move has reading `1` while covariance
demands `0`, and at `w = ½` likewise at the source end, so no reading exists there
(`no_reading_at_the_sink_pole`, `no_reading_at_the_source_pole`). A reading exists exactly off the two
poles (`a_reading_exists_iff`).

## The heat trace and the covers' trace

`heatTraceC = bulk + sinkEnd + sourceEnd`, with `bulk` equal to `endsRemoved` off the joint node `x = 1`
(`bulk_ae`), hence Mellin-convergent on the whole plane. The deck's windings are the bedrock `0` and
each cover `±n` twice: `heatTrace = 1 + 2·ω` (`the_deck_is_the_bedrock_and_each_cover_twice`), where
`ω = ∑_{n ≥ 1} e^{−π n² x}` is the covers' trace (`coverTrace_is_the_sum_over_the_covers`). So
`coverTraceC = ½·bulk + ½·sinkEnd + ½·sourceEnd − ½·bedrockTerm` (`cover_decomposition`), and every
reading reads it as `mellin endsRemoved w / 2 − ½/w + ½/(w − ½)` (`every_reading_of_the_cover_trace`).

`spectralPoleReading s` is the covers' trace read at `s/2`, by a reading that exists there. Off
`s = 0, 1` it equals `completedRiemannZeta s` (`spectralPoleReading_eq_completedRiemannZeta`) and is
carried to itself by `s ↦ 1 − s`.

## The two poles are exchanged

Placed at the two poles `0` and `½`, `TheArrowsEndsForceTheReflection`'s exchange of the ends is
`σ ↦ ½ − σ` with weld `¼` (`the_poles_exchange`), and at the exchanged exponent the sink end's forced
value is the source end's (`the_end_values_are_exchanged`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheLoopsHeatTraceIsTheCompletedZeta
import RET.Convergence.TheArrowsEndsForceTheReflection
import RET.Convergence.TheFoldAtTheJointNode
import Mathlib

namespace RET.Convergence.TheSpectralPoleReadingIsUnique

open Complex MeasureTheory Set
open RET.Convergence.TheLoopsHeatTraceIsTheCompletedZeta (heatTrace endsRemoved endsRemoved_eq_f_modif)

/-! ## §1 — the two ends' bedrock terms -/

noncomputable def sinkEnd : ℝ → ℂ := (Ioi (1 : ℝ)).indicator (fun _ => 1)

noncomputable def sourceEnd : ℝ → ℂ := (Ioo (0 : ℝ) 1).indicator (fun x => (x : ℂ) ^ (-(1 / 2 : ℂ)))

theorem sourceEnd_is_the_exchange_image {x : ℝ} (hx : 0 < x) :
    sourceEnd x = (x : ℂ) ^ (-(1 / 2 : ℂ)) * sinkEnd x⁻¹ := by
  unfold sourceEnd sinkEnd
  by_cases h : x < 1
  · have h1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx, h⟩
    have h2 : x⁻¹ ∈ Ioi (1 : ℝ) := (one_lt_inv₀ hx).mpr h
    rw [indicator_of_mem h1, indicator_of_mem h2, mul_one]
  · have h1 : x ∉ Ioo (0 : ℝ) 1 := fun hm => h hm.2
    have h2 : x⁻¹ ∉ Ioi (1 : ℝ) := fun hm => h ((one_lt_inv₀ hx).mp hm)
    rw [indicator_of_notMem h1, indicator_of_notMem h2, mul_zero]

/-! ## §2 — Mellin convergence is closed under the linear operations -/

theorem mc_add {f g : ℝ → ℂ} {z : ℂ} (hf : MellinConvergent f z) (hg : MellinConvergent g z) :
    MellinConvergent (f + g) z := by
  unfold MellinConvergent at *
  have h := hf.add hg
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply, smul_eq_mul]; ring

theorem mc_smul {f : ℝ → ℂ} {z : ℂ} (hf : MellinConvergent f z) (c : ℂ) :
    MellinConvergent (c • f) z := hf.const_smul c

theorem mc_sub {f g : ℝ → ℂ} {z : ℂ} (hf : MellinConvergent f z) (hg : MellinConvergent g z) :
    MellinConvergent (f - g) z := by
  have h := mc_add hf (mc_smul hg (-1))
  convert h using 1
  funext t; simp [sub_eq_add_neg]

theorem mellin_add' {f g : ℝ → ℂ} {z : ℂ} (hf : MellinConvergent f z) (hg : MellinConvergent g z) :
    mellin (f + g) z = mellin f z + mellin g z := by
  unfold mellin
  rw [← integral_add hf hg]
  congr 1; funext t; simp only [Pi.add_apply, smul_eq_mul]; ring

theorem mellin_smul' (f : ℝ → ℂ) (z c : ℂ) : mellin (c • f) z = c * mellin f z := by
  have h := mellin_const_smul f z c
  rw [smul_eq_mul] at h
  exact h

theorem mc_zero (z : ℂ) : MellinConvergent (0 : ℝ → ℂ) z := by
  unfold MellinConvergent; simp

theorem mc_indicator {G : ℝ → ℂ} {z : ℂ} (hG : MellinConvergent G z) {s : Set ℝ}
    (hs : MeasurableSet s) : MellinConvergent (s.indicator G) z := by
  unfold MellinConvergent at *
  have h : (fun t : ℝ => (t : ℂ) ^ (z - 1) • s.indicator G t)
      = s.indicator (fun t : ℝ => (t : ℂ) ^ (z - 1) • G t) :=
    funext fun t => (indicator_smul_apply s (fun t : ℝ => (t : ℂ) ^ (z - 1)) G t).symm
  rw [h]
  exact hG.indicator hs

/-! ## §3 — the reading of a difference of two pieces inside the scales -/

theorem mellin_indicator_diff {φ : ℝ → ℂ} {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hA0 : A ⊆ Ioi 0) (hB0 : B ⊆ Ioi 0) {z : ℂ}
    (iA : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) * φ t) A)
    (iB : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) * φ t) B) :
    MellinConvergent (fun x => A.indicator φ x - B.indicator φ x) z ∧
    mellin (fun x => A.indicator φ x - B.indicator φ x) z =
      (∫ t in A, (t : ℂ) ^ (z - 1) * φ t) - ∫ t in B, (t : ℂ) ^ (z - 1) * φ t := by
  set F : ℝ → ℂ := fun t => (t : ℂ) ^ (z - 1) * φ t
  have heq : (fun t : ℝ => (t : ℂ) ^ (z - 1) • (A.indicator φ t - B.indicator φ t))
      = fun t => A.indicator F t - B.indicator F t := by
    funext t
    simp only [smul_eq_mul, mul_sub, F]
    rw [indicator_mul_right, indicator_mul_right]
  have iAi : Integrable (A.indicator F) := iA.integrable_indicator hA
  have iBi : Integrable (B.indicator F) := iB.integrable_indicator hB
  refine ⟨?_, ?_⟩
  · unfold MellinConvergent
    rw [heq]
    exact (iAi.sub iBi).integrableOn
  · unfold mellin
    rw [heq, integral_sub iAi.integrableOn iBi.integrableOn,
      setIntegral_indicator hA, setIntegral_indicator hB,
      inter_eq_right.mpr hA0, inter_eq_right.mpr hB0]

/-! ## §4 — power identities on the positive scales -/

theorem inv_cpow' {a : ℝ} (ha : 0 < a) (z : ℂ) : ((a⁻¹ : ℝ) : ℂ) ^ z = (a : ℂ) ^ (-z) := by
  have harg : (a : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg ha.le]; exact Real.pi_ne_zero.symm
  rw [Complex.ofReal_inv, Complex.inv_cpow _ _ harg, Complex.cpow_neg]

theorem cpow_split {a : ℝ} (ha : 0 < a) (w : ℂ) :
    (a : ℂ) ^ (-w) = (a : ℂ) ^ (-(1 / 2 : ℂ)) * (a : ℂ) ^ (-(w - 1 / 2)) := by
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [← Complex.cpow_add _ _ ha0]; congr 1; ring

theorem cpow_half_cancel {a : ℝ} (ha : 0 < a) :
    (a : ℂ) ^ (-(1 / 2 : ℂ)) * (a : ℂ) ^ (1 / 2 : ℂ) = 1 := by
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [← Complex.cpow_add _ _ ha0]; simp

/-- **F — for every nonzero exponent some move along the ruler is not neutral.** -/
theorem exists_move {v : ℂ} (hv : v ≠ 0) : ∃ a : ℝ, 0 < a ∧ (a : ℂ) ^ (-v) ≠ 1 := by
  have key : ∀ r : ℝ, ((Real.exp r : ℝ) : ℂ) ^ (-v) = Complex.exp ((r : ℂ) * (-v)) := by
    intro r
    have h0 : ((Real.exp r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos r).ne'
    rw [Complex.cpow_def_of_ne_zero h0, ← Complex.ofReal_log (Real.exp_pos r).le, Real.log_exp]
  by_cases hre : v.re = 0
  · have him : v.im ≠ 0 := by
      intro h; apply hv; apply Complex.ext <;> simp [hre, h]
    refine ⟨Real.exp (Real.pi / v.im), Real.exp_pos _, ?_⟩
    rw [key]
    set y := v.im with hy
    have hv' : v = (y : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre, hy]
    have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast him
    have : ((Real.pi / y : ℝ) : ℂ) * (-v) = -(Real.pi * Complex.I) := by
      rw [hv']; push_cast; field_simp
    rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  · refine ⟨Real.exp 1, Real.exp_pos 1, ?_⟩
    rw [key]
    intro h
    have hn := congrArg norm h
    rw [Complex.norm_exp, norm_one] at hn
    simp at hn
    exact hre hn

/-! ## §5 — the moves of the two ends -/

/-- What a move by `a` adds to the sink end. -/
noncomputable def sinkMove (a : ℝ) (x : ℝ) : ℂ := sinkEnd (a * x) - sinkEnd x

/-- What a move by `a` adds to the source end, with the move's own weight `a^{½}` restored. -/
noncomputable def sourceMove (a : ℝ) (x : ℝ) : ℂ :=
  (a : ℂ) ^ (1 / 2 : ℂ) * sourceEnd (a * x) - sourceEnd x

theorem mem_inv_iff {a x : ℝ} (ha : 0 < a) : 1 < a * x ↔ a⁻¹ < x := by
  rw [inv_lt_iff_one_lt_mul₀' ha]

theorem sinkMove_eq {a : ℝ} (ha : 0 < a) (x : ℝ) :
    sinkMove a x = (Ioc a⁻¹ 1).indicator (fun _ => (1 : ℂ)) x
      - (Ioc 1 a⁻¹).indicator (fun _ => (1 : ℂ)) x := by
  unfold sinkMove sinkEnd
  simp only [indicator_apply, mem_Ioi, mem_Ioc, mem_inv_iff ha]
  by_cases h1 : a⁻¹ < x <;> by_cases h2 : 1 < x <;> by_cases h3 : x ≤ 1 <;>
    by_cases h4 : x ≤ a⁻¹ <;> simp [h1, h2, h3, h4] <;> linarith

theorem source_weight {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    (a : ℂ) ^ (1 / 2 : ℂ) * ((a : ℂ) * (x : ℂ)) ^ (-(1 / 2 : ℂ)) = (x : ℂ) ^ (-(1 / 2 : ℂ)) := by
  rw [Complex.mul_cpow_ofReal_nonneg ha.le hx.le, ← mul_assoc, mul_comm ((a : ℂ) ^ (1 / 2 : ℂ)),
    cpow_half_cancel ha, one_mul]

theorem lt_inv_iff' {a x : ℝ} (ha : 0 < a) : a * x < 1 ↔ x < a⁻¹ := by
  rw [← one_div, lt_div_iff₀ ha, mul_comm]

theorem sourceMove_eq {a : ℝ} (ha : 0 < a) (x : ℝ) :
    sourceMove a x = (Ico 1 a⁻¹).indicator (fun x : ℝ => (x : ℂ) ^ (-(1 / 2 : ℂ))) x
      - (Ico a⁻¹ 1).indicator (fun x : ℝ => (x : ℂ) ^ (-(1 / 2 : ℂ))) x := by
  unfold sourceMove sourceEnd
  have hpos : 0 < a * x ↔ 0 < x := mul_pos_iff_of_pos_left ha
  simp only [indicator_apply, mem_Ioo, mem_Ico, hpos, lt_inv_iff' ha]
  by_cases h0 : 0 < x
  · have hw := source_weight ha h0
    rw [Complex.ofReal_mul]
    by_cases h1 : x < a⁻¹ <;> by_cases h2 : x < 1 <;> by_cases h3 : 1 ≤ x <;>
      by_cases h4 : a⁻¹ ≤ x <;>
      simp only [h0, h1, h2, h3, h4, and_true, and_false, if_true, if_false,
        mul_zero, sub_zero, zero_sub, sub_self] <;>
      first | (exfalso; linarith) | (rw [hw]; ring1) | ring1 | (rw [hw])
  · have hx : ¬ (1 ≤ x) := fun h => h0 (by linarith)
    have hx' : ¬ (a⁻¹ ≤ x) := fun h => h0 (lt_of_lt_of_le (inv_pos.mpr ha) h)
    simp [h0, hx, hx']

/-- The integrand of a move's reading is continuous on any interval of positive scales. -/
theorem cont_pow {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (r : ℂ) :
    ContinuousOn (fun t : ℝ => (t : ℂ) ^ r) (Icc (min u v) (max u v)) := by
  refine (Complex.continuous_ofReal.continuousOn).cpow_const (fun t ht => ?_)
  exact Complex.ofReal_mem_slitPlane.mpr (lt_of_lt_of_le (lt_min hu hv) ht.1)

theorem zero_notMem_uIcc {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : (0 : ℝ) ∉ uIcc u v := by
  intro h
  rw [mem_uIcc] at h
  rcases h with h | h <;> linarith [h.1]

/-- **F — the sink move's reading is the interval reading from `a⁻¹` to `1`.** -/
theorem sinkMove_reading {a : ℝ} (ha : 0 < a) (z : ℂ) :
    MellinConvergent (sinkMove a) z ∧
    mellin (sinkMove a) z = ∫ t in a⁻¹..1, (t : ℂ) ^ (z - 1) := by
  have hai : 0 < a⁻¹ := inv_pos.mpr ha
  have hc : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) * (fun _ => (1 : ℂ)) t)
      (Icc (min a⁻¹ 1) (max a⁻¹ 1)) := by
    simp only [mul_one]
    exact (cont_pow hai one_pos (z - 1)).integrableOn_Icc
  have hsub : ∀ {s : Set ℝ}, s ⊆ Icc (min a⁻¹ 1) (max a⁻¹ 1) →
      IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) * (fun _ => (1 : ℂ)) t) s :=
    fun h => hc.mono_set h
  have hA : Ioc a⁻¹ 1 ⊆ Icc (min a⁻¹ 1) (max a⁻¹ 1) :=
    fun t ht => ⟨le_trans (min_le_left _ _) ht.1.le, le_trans ht.2 (le_max_right _ _)⟩
  have hB : Ioc 1 a⁻¹ ⊆ Icc (min a⁻¹ 1) (max a⁻¹ 1) :=
    fun t ht => ⟨le_trans (min_le_right _ _) ht.1.le, le_trans ht.2 (le_max_left _ _)⟩
  have h := mellin_indicator_diff (φ := fun _ => (1 : ℂ)) measurableSet_Ioc measurableSet_Ioc
    (fun t ht => lt_trans hai ht.1) (fun t ht => lt_trans one_pos ht.1) (hsub hA) (hsub hB)
  have hfun : sinkMove a = fun x => (Ioc a⁻¹ 1).indicator (fun _ => (1 : ℂ)) x
      - (Ioc 1 a⁻¹).indicator (fun _ => (1 : ℂ)) x := funext (sinkMove_eq ha)
  rw [hfun]
  refine ⟨h.1, ?_⟩
  rw [h.2]
  simp only [mul_one]
  rfl

/-- **F — the source move's reading is the interval reading from `1` to `a⁻¹`.** -/
theorem sourceMove_reading {a : ℝ} (ha : 0 < a) (z : ℂ) :
    MellinConvergent (sourceMove a) z ∧
    mellin (sourceMove a) z = ∫ t in (1 : ℝ)..a⁻¹, (t : ℂ) ^ (z - 1) * (t : ℂ) ^ (-(1 / 2 : ℂ)) := by
  have hai : 0 < a⁻¹ := inv_pos.mpr ha
  set ψ : ℝ → ℂ := fun x => (x : ℂ) ^ (-(1 / 2 : ℂ))
  have hc : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) * ψ t) (Icc (min a⁻¹ 1) (max a⁻¹ 1)) :=
    ((cont_pow hai one_pos (z - 1)).mul (cont_pow hai one_pos _)).integrableOn_Icc
  have hA : Ico 1 a⁻¹ ⊆ Icc (min a⁻¹ 1) (max a⁻¹ 1) :=
    fun t ht => ⟨le_trans (min_le_right _ _) ht.1, le_trans ht.2.le (le_max_left _ _)⟩
  have hB : Ico a⁻¹ 1 ⊆ Icc (min a⁻¹ 1) (max a⁻¹ 1) :=
    fun t ht => ⟨le_trans (min_le_left _ _) ht.1, le_trans ht.2.le (le_max_right _ _)⟩
  have h := mellin_indicator_diff (φ := ψ) measurableSet_Ico measurableSet_Ico
    (fun t ht => lt_of_lt_of_le one_pos ht.1) (fun t ht => lt_of_lt_of_le hai ht.1)
    (hc.mono_set hA) (hc.mono_set hB)
  have hfun : sourceMove a = fun x => (Ico 1 a⁻¹).indicator ψ x - (Ico a⁻¹ 1).indicator ψ x :=
    funext (sourceMove_eq ha)
  rw [hfun]
  refine ⟨h.1, ?_⟩
  rw [h.2, integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc]
  rfl

/-- **F — the sink move's reading, in closed form** (`z ≠ 0`). -/
theorem sinkMove_mellin {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ≠ 0) :
    mellin (sinkMove a) z = (1 - (a : ℂ) ^ (-z)) / z := by
  rw [(sinkMove_reading ha z).2,
    integral_cpow (Or.inr ⟨fun h => hz (by linear_combination h),
      zero_notMem_uIcc (inv_pos.mpr ha) one_pos⟩)]
  rw [show z - 1 + 1 = z by ring, inv_cpow' ha, Complex.ofReal_one, Complex.one_cpow]

/-- **F — the source move's reading, in closed form** (`z ≠ ½`). -/
theorem sourceMove_mellin {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ≠ 1 / 2) :
    mellin (sourceMove a) z = ((a : ℂ) ^ (-(z - 1 / 2)) - 1) / (z - 1 / 2) := by
  have hai : 0 < a⁻¹ := inv_pos.mpr ha
  rw [(sourceMove_reading ha z).2]
  have hcongr : EqOn (fun t : ℝ => (t : ℂ) ^ (z - 1) * (t : ℂ) ^ (-(1 / 2 : ℂ)))
      (fun t : ℝ => (t : ℂ) ^ (z - 1 + -(1 / 2 : ℂ))) (uIcc 1 a⁻¹) := by
    intro t ht
    have htp : 0 < t := by
      rw [mem_uIcc] at ht
      rcases ht with h | h <;> linarith [h.1]
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast htp.ne'
    simp only
    rw [Complex.cpow_add _ _ ht0]
  rw [intervalIntegral.integral_congr hcongr,
    integral_cpow (Or.inr ⟨fun h => hz (by linear_combination h),
      zero_notMem_uIcc one_pos hai⟩)]
  rw [show z - 1 + -(1 / 2 : ℂ) + 1 = z - 1 / 2 by ring, inv_cpow' ha, Complex.ofReal_one,
    Complex.one_cpow]

/-! ## §6 — what can be read, and what a reading is -/

/-- The **bedrock term**: the constant `1` at every scale — the reading of the bedrock winding `n = 0`. -/
def bedrockTerm : ℝ → ℂ := fun _ => 1

/-- A **decomposition**: a piece whose reading converges on the whole plane, plus multiples of the
sink end's term, the source end's term, and the bedrock term. -/
@[ext] structure Decomp where
  bulk : ℝ → ℂ
  sink : ℂ
  source : ℂ
  bedrock : ℂ

/-- The function a decomposition presents. -/
noncomputable def Decomp.fn (p : Decomp) : ℝ → ℂ :=
  p.bulk + p.sink • sinkEnd + p.source • sourceEnd + p.bedrock • bedrockTerm

theorem Decomp.fn_apply (p : Decomp) (x : ℝ) :
    p.fn x = p.bulk x + p.sink * sinkEnd x + p.source * sourceEnd x + p.bedrock := by
  simp [Decomp.fn, bedrockTerm]

/-- A function is **readable** when it has a decomposition. -/
def Readable (f : ℝ → ℂ) : Prop := ∃ p : Decomp, (∀ z, MellinConvergent p.bulk z) ∧ f = p.fn

/-- A **reading at exponent `w`**: it agrees with the Mellin integral wherever that converges, it is
linear, and a move along the ruler multiplies it by the character `a^{−w}`. -/
structure IsSpectralReading (w : ℂ) (R : (ℝ → ℂ) → ℂ) : Prop where
  agrees : ∀ f, Readable f → MellinConvergent f w → R f = mellin f w
  additive : ∀ f g, Readable f → Readable g → R (f + g) = R f + R g
  homogeneous : ∀ (c : ℂ) f, Readable f → R (c • f) = c * R f
  covariant : ∀ f, Readable f → ∀ a : ℝ, 0 < a → R (fun x => f (a * x)) = (a : ℂ) ^ (-w) * R f

theorem readable_of_convergent {h : ℝ → ℂ} (hh : ∀ z, MellinConvergent h z) : Readable h :=
  ⟨⟨h, 0, 0, 0⟩, hh, by funext x; simp [Decomp.fn_apply]⟩

theorem readable_sinkEnd : Readable sinkEnd :=
  ⟨⟨0, 1, 0, 0⟩, fun z => mc_zero z, by funext x; simp [Decomp.fn_apply]⟩

theorem readable_sourceEnd : Readable sourceEnd :=
  ⟨⟨0, 0, 1, 0⟩, fun z => mc_zero z, by funext x; simp [Decomp.fn_apply]⟩

theorem readable_bedrock : Readable bedrockTerm :=
  ⟨⟨0, 0, 0, 1⟩, fun z => mc_zero z, by funext x; simp [Decomp.fn_apply, bedrockTerm]⟩

theorem readable_add {f g : ℝ → ℂ} (hf : Readable f) (hg : Readable g) : Readable (f + g) := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  refine ⟨⟨p.bulk + q.bulk, p.sink + q.sink, p.source + q.source, p.bedrock + q.bedrock⟩,
    fun z => mc_add (hp z) (hq z), ?_⟩
  funext x; simp only [Pi.add_apply, Decomp.fn_apply]; ring

theorem readable_smul (c : ℂ) {f : ℝ → ℂ} (hf : Readable f) : Readable (c • f) := by
  obtain ⟨p, hp, rfl⟩ := hf
  refine ⟨⟨c • p.bulk, c * p.sink, c * p.source, c * p.bedrock⟩, fun z => mc_smul (hp z) c, ?_⟩
  funext x; simp only [Pi.smul_apply, smul_eq_mul, Decomp.fn_apply]; ring

/-! ## §7 — the three terms' readings are forced -/

theorem sink_split {a : ℝ} : (fun x => sinkEnd (a * x)) = sinkEnd + sinkMove a := by
  funext x; simp [sinkMove]

theorem source_split {a : ℝ} (ha : 0 < a) :
    (fun x => sourceEnd (a * x)) = (a : ℂ) ^ (-(1 / 2 : ℂ)) • (sourceEnd + sourceMove a) := by
  funext x
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, sourceMove]
  linear_combination (-(sourceEnd (a * x))) * cpow_half_cancel ha

theorem half_pow_ne_zero {a : ℝ} (ha : 0 < a) : (a : ℂ) ^ (-(1 / 2 : ℂ)) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (cpow_half_cancel ha)

/-- **F — THE SINK END'S READING IS FORCED: `−1/w`.** -/
theorem the_sink_end_reading_is_forced {w : ℂ} {R : (ℝ → ℂ) → ℂ} (hR : IsSpectralReading w R)
    (hw : w ≠ 0) : R sinkEnd = -1 / w := by
  obtain ⟨a, ha, hne⟩ := exists_move hw
  have hconv : ∀ z, MellinConvergent (sinkMove a) z := fun z => (sinkMove_reading ha z).1
  have hmove := hR.covariant sinkEnd readable_sinkEnd a ha
  rw [sink_split, hR.additive _ _ readable_sinkEnd (readable_of_convergent hconv),
    hR.agrees _ (readable_of_convergent hconv) (hconv w), sinkMove_mellin ha hw] at hmove
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination (-1 : ℂ) * hmove

/-- **F — THE SOURCE END'S READING IS FORCED: `1/(w − ½)`.** -/
theorem the_source_end_reading_is_forced {w : ℂ} {R : (ℝ → ℂ) → ℂ} (hR : IsSpectralReading w R)
    (hw : w ≠ 1 / 2) : R sourceEnd = 1 / (w - 1 / 2) := by
  obtain ⟨a, ha, hne⟩ := exists_move (sub_ne_zero.mpr hw)
  have hconv : ∀ z, MellinConvergent (sourceMove a) z := fun z => (sourceMove_reading ha z).1
  have hTE : Readable (sourceEnd + sourceMove a) :=
    readable_add readable_sourceEnd (readable_of_convergent hconv)
  have hmove := hR.covariant sourceEnd readable_sourceEnd a ha
  rw [source_split ha, hR.homogeneous _ _ hTE,
    hR.additive _ _ readable_sourceEnd (readable_of_convergent hconv),
    hR.agrees _ (readable_of_convergent hconv) (hconv w), sourceMove_mellin ha hw,
    cpow_split ha w] at hmove
  apply mul_left_cancel₀ (mul_ne_zero (half_pow_ne_zero ha) (sub_ne_zero.mpr hne))
  linear_combination (-1 : ℂ) * hmove

/-- **F — THE BEDROCK TERM'S READING IS FORCED: `0`.** Every move leaves it where it is, so its reading
equals its reading times `a^{−w}`, and one move with `a^{−w} ≠ 1` forces it to vanish. -/
theorem the_bedrock_reading_is_forced {w : ℂ} {R : (ℝ → ℂ) → ℂ} (hR : IsSpectralReading w R)
    (hw : w ≠ 0) : R bedrockTerm = 0 := by
  obtain ⟨a, ha, hne⟩ := exists_move hw
  have hmove := hR.covariant bedrockTerm readable_bedrock a ha
  rw [show (fun x => bedrockTerm (a * x)) = bedrockTerm from rfl] at hmove
  have h : ((a : ℂ) ^ (-w) - 1) * R bedrockTerm = 0 := by linear_combination -hmove
  rcases mul_eq_zero.mp h with h1 | h1
  · exact absurd (sub_eq_zero.mp h1) hne
  · exact h1

/-- The **forced value** on a decomposition. The bedrock term contributes nothing. -/
noncomputable def forcedValue (w : ℂ) (p : Decomp) : ℂ :=
  mellin p.bulk w - p.sink / w + p.source / (w - 1 / 2)

/-- **F — EVERY READING IS FORCED ON EVERYTHING READABLE.** -/
theorem every_reading_is_forced {w : ℂ} {R : (ℝ → ℂ) → ℂ} (hR : IsSpectralReading w R)
    (hw0 : w ≠ 0) (hw1 : w ≠ 1 / 2) {f : ℝ → ℂ} {p : Decomp}
    (hp : ∀ z, MellinConvergent p.bulk z) (hf : f = p.fn) :
    R f = forcedValue w p := by
  have r1 := readable_of_convergent hp
  have r2 := readable_smul p.sink readable_sinkEnd
  have r3 := readable_smul p.source readable_sourceEnd
  have r4 := readable_smul p.bedrock readable_bedrock
  rw [hf]
  unfold Decomp.fn
  rw [hR.additive _ _ (readable_add (readable_add r1 r2) r3) r4,
    hR.additive _ _ (readable_add r1 r2) r3, hR.additive _ _ r1 r2,
    hR.homogeneous _ _ readable_sinkEnd, hR.homogeneous _ _ readable_sourceEnd,
    hR.homogeneous _ _ readable_bedrock, hR.agrees _ r1 (hp w),
    the_sink_end_reading_is_forced hR hw0, the_source_end_reading_is_forced hR hw1,
    the_bedrock_reading_is_forced hR hw0]
  unfold forcedValue
  ring

/-! ## §8 — the three terms are independent, and read the convergent value where they converge -/

theorem sinkEnd_on_Ioi {t : ℝ} (ht : 1 < t) : sinkEnd t = 1 ∧ sourceEnd t = 0 := by
  unfold sinkEnd sourceEnd
  exact ⟨indicator_of_mem ht _, indicator_of_notMem (fun h => by linarith [h.2]) _⟩

theorem sourceEnd_on_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    sinkEnd t = 0 ∧ sourceEnd t = (t : ℂ) ^ (-(1 / 2 : ℂ)) := by
  unfold sinkEnd sourceEnd
  refine ⟨indicator_of_notMem (fun h => ?_) _, indicator_of_mem ht _⟩
  have h' : 1 < t := h
  linarith [ht.2]

theorem integral_Ioo_cpow {r : ℂ} (hr : -1 < r.re) :
    ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ r = 1 / (r + 1) := by
  have hr1 : r + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_cpow (Or.inl hr), Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_zero,
    Complex.zero_cpow hr1]
  ring

/-- **F — the sink side.** A multiple of `t^{w−1}` integrable on `x > 1` is zero unless `Re w < 0`,
and its integral is `−d/w`. -/
theorem ioi_part {w d : ℂ} (h : IntegrableOn (fun t : ℝ => d * (t : ℂ) ^ (w - 1)) (Ioi 1)) :
    (d ≠ 0 → w.re < 0) ∧ ∫ t in Ioi (1 : ℝ), d * (t : ℂ) ^ (w - 1) = -d / w := by
  by_cases hd : d = 0
  · subst hd; simp
  · have h' : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (w - 1)) (Ioi 1) := by
      have h3 : IntegrableOn (fun t : ℝ => d⁻¹ * (d * (t : ℂ) ^ (w - 1))) (Ioi 1) :=
        h.const_mul d⁻¹
      refine h3.congr_fun (fun t _ => ?_) measurableSet_Ioi
      field_simp
    have hre : (w - 1).re < -1 := (integrableOn_Ioi_cpow_iff one_pos).mp h'
    have hw : w.re < 0 := by simp at hre; linarith
    refine ⟨fun _ => hw, ?_⟩
    have hmul : ∫ t in Ioi (1 : ℝ), d * (t : ℂ) ^ (w - 1) = d * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (w - 1) :=
      integral_const_mul _ _
    rw [hmul, integral_Ioi_cpow_of_lt hre one_pos,
      Complex.ofReal_one,
      Complex.one_cpow, show w - 1 + 1 = w by ring]
    ring

/-- **F — the source side, by domination near `0`.** If `c₂ t^{w−3/2} + c₃ t^{w−1}` is integrable on
`0 < t < 1`, then `c₂ ≠ 0` needs `Re w > ½`. Near `0` the first term dominates. -/
theorem source_coeff_forces {w c₂ c₃ : ℂ} (hc₂ : c₂ ≠ 0)
    (h : IntegrableOn (fun t : ℝ => c₂ * (t : ℂ) ^ (w - 3 / 2) + c₃ * (t : ℂ) ^ (w - 1))
      (Ioo 0 1)) : 1 / 2 < w.re := by
  set b : ℝ := ‖c₂‖ / (2 * (‖c₃‖ + 1))
  have hn2 : 0 < ‖c₂‖ := norm_pos_iff.mpr hc₂
  have hb : 0 < b := by positivity
  set δ : ℝ := min 1 (b ^ 2)
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hsub : Ioo (0 : ℝ) δ ⊆ Ioo 0 1 := fun t ht => ⟨ht.1, lt_of_lt_of_le ht.2 hδ1⟩
  have hF := h.mono_set hsub
  have hdom : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (w - 3 / 2)) (Ioo 0 δ) := by
    refine Integrable.mono' (hF.norm.const_mul (2 / ‖c₂‖)) ?_ ?_
    · exact (by measurability : Measurable (fun t : ℝ => (t : ℂ) ^ (w - 3 / 2))).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun t ht => ?_)
      have ht0 : 0 < t := ht.1
      have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      have hsplit : c₂ * (t : ℂ) ^ (w - 3 / 2) + c₃ * (t : ℂ) ^ (w - 1)
          = (t : ℂ) ^ (w - 3 / 2) * (c₂ + c₃ * (t : ℂ) ^ (1 / 2 : ℂ)) := by
        rw [show w - 1 = (w - 3 / 2) + 1 / 2 by ring, Complex.cpow_add _ _ htc]; ring
      have hsq : ‖(t : ℂ) ^ (1 / 2 : ℂ)‖ ≤ b := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        have : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
        rw [this, ← Real.sqrt_eq_rpow]
        have htb : t < b ^ 2 := lt_of_lt_of_le ht.2 (min_le_right _ _)
        have := Real.sqrt_lt_sqrt ht0.le htb
        rw [Real.sqrt_sq hb.le] at this
        exact this.le
      have hlow : ‖c₂‖ / 2 ≤ ‖c₂ + c₃ * (t : ℂ) ^ (1 / 2 : ℂ)‖ := by
        have h1 : ‖c₂‖ ≤ ‖c₂ + c₃ * (t : ℂ) ^ (1 / 2 : ℂ)‖ + ‖c₃ * (t : ℂ) ^ (1 / 2 : ℂ)‖ := by
          have := norm_sub_le (c₂ + c₃ * (t : ℂ) ^ (1 / 2 : ℂ)) (c₃ * (t : ℂ) ^ (1 / 2 : ℂ))
          simpa using this
        have h2 : ‖c₃ * (t : ℂ) ^ (1 / 2 : ℂ)‖ ≤ ‖c₂‖ / 2 := by
          rw [norm_mul]
          calc ‖c₃‖ * ‖(t : ℂ) ^ (1 / 2 : ℂ)‖ ≤ ‖c₃‖ * b :=
                mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
            _ ≤ ‖c₂‖ / 2 := by
                simp only [b]
                rw [mul_div_assoc']
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                nlinarith [norm_nonneg c₃]
        linarith
      rw [hsplit, norm_mul]
      have hX := norm_nonneg ((t : ℂ) ^ (w - 3 / 2))
      calc ‖(t : ℂ) ^ (w - 3 / 2)‖
          = 2 / ‖c₂‖ * (‖(t : ℂ) ^ (w - 3 / 2)‖ * (‖c₂‖ / 2)) := by field_simp
        _ ≤ 2 / ‖c₂‖ * (‖(t : ℂ) ^ (w - 3 / 2)‖ * ‖c₂ + c₃ * (t : ℂ) ^ (1 / 2 : ℂ)‖) := by
          gcongr
  have := (intervalIntegral.integrableOn_Ioo_cpow_iff hδ).mp hdom
  simp at this
  linarith

/-- **F — the source side, in full.** Integrability of `c₂ t^{w−3/2} + c₃ t^{w−1}` on `0 < t < 1`
forces `Re w > ½` if `c₂ ≠ 0` and `Re w > 0` if `c₃ ≠ 0`, and the integral is
`c₂/(w − ½) + c₃/w`. -/
theorem ioo_part {w c₂ c₃ : ℂ}
    (h : IntegrableOn (fun t : ℝ => c₂ * (t : ℂ) ^ (w - 3 / 2) + c₃ * (t : ℂ) ^ (w - 1))
      (Ioo 0 1)) :
    (c₂ ≠ 0 → 1 / 2 < w.re) ∧ (c₃ ≠ 0 → 0 < w.re) ∧
    ∫ t in Ioo (0 : ℝ) 1, (c₂ * (t : ℂ) ^ (w - 3 / 2) + c₃ * (t : ℂ) ^ (w - 1))
      = c₂ / (w - 1 / 2) + c₃ / w := by
  have hA : c₂ ≠ 0 → 1 / 2 < w.re := fun hc => source_coeff_forces hc h
  have hB : c₃ ≠ 0 → 0 < w.re := by
    intro hc3
    by_cases hc2 : c₂ = 0
    · have h' : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (w - 1)) (Ioo 0 1) := by
        have h3 : IntegrableOn
            (fun t : ℝ => c₃⁻¹ * (c₂ * (t : ℂ) ^ (w - 3 / 2) + c₃ * (t : ℂ) ^ (w - 1)))
            (Ioo 0 1) := h.const_mul c₃⁻¹
        refine h3.congr_fun (fun t _ => ?_) measurableSet_Ioo
        rw [hc2]; field_simp; ring
      have := (intervalIntegral.integrableOn_Ioo_cpow_iff one_pos).mp h'
      simp at this; linarith
    · have := hA hc2; linarith
  refine ⟨hA, hB, ?_⟩
  have i1 : IntegrableOn (fun t : ℝ => c₂ * (t : ℂ) ^ (w - 3 / 2)) (Ioo 0 1) := by
    by_cases hc2 : c₂ = 0
    · subst hc2; simp
    · have := (intervalIntegral.integrableOn_Ioo_cpow_iff (s := w - 3 / 2) one_pos).mpr
        (by have := hA hc2; simp; linarith)
      exact this.const_mul c₂
  have i2 : IntegrableOn (fun t : ℝ => c₃ * (t : ℂ) ^ (w - 1)) (Ioo 0 1) := by
    by_cases hc3 : c₃ = 0
    · subst hc3; simp
    · have := (intervalIntegral.integrableOn_Ioo_cpow_iff (s := w - 1) one_pos).mpr
        (by have := hB hc3; simp; linarith)
      exact this.const_mul c₃
  rw [integral_add i1 i2]
  congr 1
  · by_cases hc2 : c₂ = 0
    · subst hc2; simp
    · have hmul : ∫ t in Ioo (0 : ℝ) 1, c₂ * (t : ℂ) ^ (w - 3 / 2)
          = c₂ * ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (w - 3 / 2) := integral_const_mul _ _
      rw [hmul,
        integral_Ioo_cpow (by have := hA hc2; simp; linarith)]
      rw [show w - 3 / 2 + 1 = w - 1 / 2 by ring]; ring
  · by_cases hc3 : c₃ = 0
    · subst hc3; simp
    · have hmul : ∫ t in Ioo (0 : ℝ) 1, c₃ * (t : ℂ) ^ (w - 1)
          = c₃ * ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (w - 1) := integral_const_mul _ _
      rw [hmul,
        integral_Ioo_cpow (by have := hB hc3; simp; linarith)]
      rw [show w - 1 + 1 = w by ring]; ring

/-- The integrand of the three terms, on the two sides of the joint node. -/
theorem three_terms_on_Ioi {w c₁ c₂ c₃ : ℂ} {t : ℝ} (ht : 1 < t) :
    (t : ℂ) ^ (w - 1) • (c₁ * sinkEnd t + c₂ * sourceEnd t + c₃) = (c₁ + c₃) * (t : ℂ) ^ (w - 1) := by
  rw [(sinkEnd_on_Ioi ht).1, (sinkEnd_on_Ioi ht).2, smul_eq_mul]; ring

theorem three_terms_on_Ioo {w c₁ c₂ c₃ : ℂ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (t : ℂ) ^ (w - 1) • (c₁ * sinkEnd t + c₂ * sourceEnd t + c₃)
      = c₂ * (t : ℂ) ^ (w - 3 / 2) + c₃ * (t : ℂ) ^ (w - 1) := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
  rw [(sourceEnd_on_Ioo ht).1, (sourceEnd_on_Ioo ht).2, smul_eq_mul,
    show w - 3 / 2 = (w - 1) + -(1 / 2 : ℂ) by ring, Complex.cpow_add _ _ ht0]
  ring

/-- **F — the three terms' combination, where its Mellin integral converges, reads
`−c₁/w + c₂/(w − ½)`** — the bedrock term contributing nothing. -/
theorem three_terms_mellin {w c₁ c₂ c₃ : ℂ}
    (hG : MellinConvergent (fun x => c₁ * sinkEnd x + c₂ * sourceEnd x + c₃) w) :
    mellin (fun x => c₁ * sinkEnd x + c₂ * sourceEnd x + c₃) w = -c₁ / w + c₂ / (w - 1 / 2) := by
  unfold MellinConvergent at hG
  set I : ℝ → ℂ := fun t => (t : ℂ) ^ (w - 1) • (c₁ * sinkEnd t + c₂ * sourceEnd t + c₃)
  have hIoi : IntegrableOn (fun t : ℝ => (c₁ + c₃) * (t : ℂ) ^ (w - 1)) (Ioi 1) :=
    (hG.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun
      (fun t ht => three_terms_on_Ioi ht) measurableSet_Ioi
  have hIoo : IntegrableOn (fun t : ℝ => c₂ * (t : ℂ) ^ (w - 3 / 2) + c₃ * (t : ℂ) ^ (w - 1))
      (Ioo 0 1) :=
    (hG.mono_set (fun t (ht : t ∈ Ioo (0 : ℝ) 1) => (ht.1 : 0 < t))).congr_fun
      (fun t ht => three_terms_on_Ioo ht) measurableSet_Ioo
  unfold mellin
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hG.mono_set (fun t ht => (ht.1 : 0 < t)))
      (hG.mono_set (Ioi_subset_Ioi zero_le_one)),
    integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (fun t ht => three_terms_on_Ioo ht),
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => three_terms_on_Ioi ht),
    (ioo_part hIoo).2.2, (ioi_part hIoi).2]
  ring

/-- **F — THE DECOMPOSITION IS UNIQUE.** The three terms are independent of each other and of every
piece that converges on the whole plane. -/
theorem decomposition_unique {p q : Decomp} (hp : ∀ z, MellinConvergent p.bulk z)
    (hq : ∀ z, MellinConvergent q.bulk z) (h : p.fn = q.fn) : p = q := by
  set d₁ := p.sink - q.sink
  set d₂ := p.source - q.source
  set d₃ := p.bedrock - q.bedrock
  have hF : ∀ z, MellinConvergent (q.bulk - p.bulk) z := fun z => mc_sub (hq z) (hp z)
  have hpt : ∀ x, (q.bulk - p.bulk) x = d₁ * sinkEnd x + d₂ * sourceEnd x + d₃ := by
    intro x
    have := congrFun h x
    rw [Decomp.fn_apply, Decomp.fn_apply] at this
    simp only [Pi.sub_apply, d₁, d₂, d₃]
    linear_combination -this
  have hfun : (q.bulk - p.bulk) = fun x => d₁ * sinkEnd x + d₂ * sourceEnd x + d₃ := funext hpt
  have h13 : d₁ + d₃ = 0 := by
    have hi := ((hF 1).mono_set (Ioi_subset_Ioi zero_le_one))
    rw [hfun] at hi
    have hc : IntegrableOn (fun _ : ℝ => d₁ + d₃) (Ioi 1) :=
      hi.congr_fun (fun t ht => by rw [three_terms_on_Ioi ht]; simp) measurableSet_Ioi
    rcases (integrableOn_const_iff).mp hc with h0 | h0
    · simpa using h0
    · rw [Real.volume_Ioi] at h0; exact absurd h0 (lt_irrefl _)
  have hIoo : IntegrableOn (fun t : ℝ => d₂ * (t : ℂ) ^ ((0 : ℂ) - 3 / 2) + d₃ * (t : ℂ) ^ ((0 : ℂ) - 1))
      (Ioo 0 1) := by
    have hi := (hF 0).mono_set (fun t (ht : t ∈ Ioo (0 : ℝ) 1) => (ht.1 : 0 < t))
    rw [hfun] at hi
    exact hi.congr_fun (fun t ht => three_terms_on_Ioo ht) measurableSet_Ioo
  have h2 : d₂ = 0 := by
    by_contra hc; have := (ioo_part hIoo).1 hc; simp at this; linarith
  have h3 : d₃ = 0 := by
    by_contra hc; have := (ioo_part hIoo).2.1 hc; simp at this
  have h1 : d₁ = 0 := by rw [h3, add_zero] at h13; exact h13
  have h0 : p.bulk = q.bulk := by
    funext x
    have := hpt x
    rw [h1, h2, h3] at this
    simp only [Pi.sub_apply, zero_mul, add_zero] at this
    linear_combination -this
  exact Decomp.ext h0 (sub_eq_zero.mp h1) (sub_eq_zero.mp h2) (sub_eq_zero.mp h3)

/-- **F — where the sink end's reading converges, it is the forced value.** -/
theorem sinkEnd_mellin_of_convergent {w : ℂ} (h : MellinConvergent sinkEnd w) :
    mellin sinkEnd w = -1 / w := by
  have hfun : (fun x => (1 : ℂ) * sinkEnd x + 0 * sourceEnd x + 0) = sinkEnd := by
    funext x; ring
  have := three_terms_mellin (w := w) (c₁ := 1) (c₂ := 0) (c₃ := 0) (by rw [hfun]; exact h)
  rw [hfun] at this
  rw [this]; ring

/-- **F — where the source end's reading converges, it is the forced value.** -/
theorem sourceEnd_mellin_of_convergent {w : ℂ} (h : MellinConvergent sourceEnd w) :
    mellin sourceEnd w = 1 / (w - 1 / 2) := by
  have hfun : (fun x => (0 : ℂ) * sinkEnd x + 1 * sourceEnd x + 0) = sourceEnd := by
    funext x; ring
  have := three_terms_mellin (w := w) (c₁ := 0) (c₂ := 1) (c₃ := 0) (by rw [hfun]; exact h)
  rw [hfun] at this
  rw [this]; ring

theorem sinkEnd_off {x : ℝ} (hx : ¬ 1 < x) : sinkEnd x = 0 := by
  unfold sinkEnd; exact indicator_of_notMem hx _

theorem sourceEnd_off {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1) : sourceEnd x = 0 := by
  unfold sourceEnd; exact indicator_of_notMem hx _

/-! ## §9 — a reading exists off the two poles -/

open Classical in
/-- The **canonical reading**: the forced value on the unique decomposition. -/
noncomputable def canonicalReading (w : ℂ) (f : ℝ → ℂ) : ℂ :=
  if hf : Readable f then forcedValue w hf.choose else 0

theorem canonicalReading_eq {w : ℂ} {f : ℝ → ℂ} {p : Decomp}
    (hp : ∀ z, MellinConvergent p.bulk z) (hf : f = p.fn) :
    canonicalReading w f = forcedValue w p := by
  have hr : Readable f := ⟨p, hp, hf⟩
  unfold canonicalReading
  rw [dif_pos hr, decomposition_unique hr.choose_spec.1 hp (hr.choose_spec.2.symm.trans hf)]

/-- **F — THE CANONICAL READING IS A READING**, at every exponent off the two poles. -/
theorem the_canonical_reading_is_a_reading {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1 / 2) :
    IsSpectralReading w (canonicalReading w) where
  agrees := by
    rintro f ⟨p, hp, hf⟩ hfw
    rw [canonicalReading_eq hp hf]
    have hG : MellinConvergent (f - p.bulk) w := mc_sub hfw (hp w)
    have hfun : f - p.bulk = fun x => p.sink * sinkEnd x + p.source * sourceEnd x + p.bedrock := by
      funext x; rw [hf]; simp only [Pi.sub_apply, Decomp.fn_apply]; ring
    have hsplit : f = p.bulk + (f - p.bulk) := by funext x; simp
    rw [hsplit, mellin_add' (hp w) hG, hfun, three_terms_mellin (hfun ▸ hG)]
    unfold forcedValue
    ring
  additive := by
    rintro f g ⟨p, hp, hf⟩ ⟨q, hq, hg⟩
    have hsum : f + g = (⟨p.bulk + q.bulk, p.sink + q.sink, p.source + q.source,
        p.bedrock + q.bedrock⟩ : Decomp).fn := by
      rw [hf, hg]; funext x; simp only [Pi.add_apply, Decomp.fn_apply]; ring
    rw [canonicalReading_eq (fun z => mc_add (hp z) (hq z)) hsum, canonicalReading_eq hp hf,
      canonicalReading_eq hq hg]
    unfold forcedValue
    simp only
    rw [mellin_add' (hp w) (hq w)]
    ring
  homogeneous := by
    rintro c f ⟨p, hp, hf⟩
    have hsc : c • f = (⟨c • p.bulk, c * p.sink, c * p.source, c * p.bedrock⟩ : Decomp).fn := by
      rw [hf]; funext x; simp only [Pi.smul_apply, smul_eq_mul, Decomp.fn_apply]; ring
    rw [canonicalReading_eq (fun z => mc_smul (hp z) c) hsc, canonicalReading_eq hp hf]
    unfold forcedValue
    simp only
    rw [mellin_smul']
    ring
  covariant := by
    rintro f ⟨p, hp, hf⟩ a ha
    set c := (a : ℂ) ^ (-(1 / 2 : ℂ))
    set q : Decomp := ⟨(fun x => p.bulk (a * x)) + p.sink • sinkMove a
      + (p.source * c) • sourceMove a, p.sink, p.source * c, p.bedrock⟩
    have c1 : ∀ z, MellinConvergent (fun x => p.bulk (a * x)) z :=
      fun z => (MellinConvergent.comp_mul_left ha).mpr (hp z)
    have c2 : ∀ z, MellinConvergent (p.sink • sinkMove a) z :=
      fun z => mc_smul (sinkMove_reading ha z).1 _
    have c3 : ∀ z, MellinConvergent ((p.source * c) • sourceMove a) z :=
      fun z => mc_smul (sourceMove_reading ha z).1 _
    have hq : ∀ z, MellinConvergent q.bulk z := fun z => mc_add (mc_add (c1 z) (c2 z)) (c3 z)
    have hfq : (fun x => f (a * x)) = q.fn := by
      funext x
      rw [hf]
      simp only [q, Decomp.fn_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sinkMove,
        sourceMove]
      linear_combination (-(p.source * sourceEnd (a * x))) * cpow_half_cancel ha
    rw [canonicalReading_eq hq hfq, canonicalReading_eq hp hf]
    unfold forcedValue
    simp only [q]
    rw [mellin_add' (mc_add (c1 w) (c2 w)) (c3 w), mellin_add' (c1 w) (c2 w),
      mellin_comp_mul_left _ _ ha, mellin_smul', mellin_smul', sinkMove_mellin ha hw0,
      sourceMove_mellin ha hw1, smul_eq_mul, cpow_split ha w]
    have hw1' : w - 1 / 2 ≠ 0 := sub_ne_zero.mpr hw1
    field_simp
    ring

/-! ## §10 — at the two poles no reading exists -/

theorem log_integral {u v : ℝ} (hu : 0 < u) (hv : 0 < v) {r : ℂ}
    (hr : ∀ t : ℝ, 0 < t → (t : ℂ) ^ r = ((t⁻¹ : ℝ) : ℂ)) :
    ∫ t in u..v, (t : ℂ) ^ r = ((Real.log (v / u) : ℝ) : ℂ) := by
  have hcongr : EqOn (fun t : ℝ => (t : ℂ) ^ r) (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) (uIcc u v) := by
    intro t ht
    rw [mem_uIcc] at ht
    have htp : 0 < t := by rcases ht with h | h <;> linarith [h.1]
    exact hr t htp
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_ofReal,
    integral_inv_of_pos hu hv]

/-- **F — NO READING EXISTS AT `w = 0`**, the sink end's pole. -/
theorem no_reading_at_the_sink_pole : ¬ ∃ R, IsSpectralReading 0 R := by
  rintro ⟨R, hR⟩
  have ha : 0 < Real.exp 1 := Real.exp_pos 1
  have hconv : ∀ z, MellinConvergent (sinkMove (Real.exp 1)) z :=
    fun z => (sinkMove_reading ha z).1
  have hmove := hR.covariant sinkEnd readable_sinkEnd _ ha
  rw [sink_split, hR.additive _ _ readable_sinkEnd (readable_of_convergent hconv),
    hR.agrees _ (readable_of_convergent hconv) (hconv 0), (sinkMove_reading ha 0).2,
    log_integral (inv_pos.mpr ha) one_pos (fun t ht => by
      rw [zero_sub, Complex.cpow_neg_one, Complex.ofReal_inv]),
    one_div, inv_inv, Real.log_exp, Complex.ofReal_one, neg_zero, Complex.cpow_zero,
    one_mul] at hmove
  have h10 : (1 : ℂ) = 0 := by linear_combination hmove
  exact one_ne_zero h10

/-- **F — NO READING EXISTS AT `w = ½`**, the source end's pole. -/
theorem no_reading_at_the_source_pole : ¬ ∃ R, IsSpectralReading (1 / 2) R := by
  rintro ⟨R, hR⟩
  have ha : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hconv : ∀ z, MellinConvergent (sourceMove (Real.exp (-1))) z :=
    fun z => (sourceMove_reading ha z).1
  have hTE : Readable (sourceEnd + sourceMove (Real.exp (-1))) :=
    readable_add readable_sourceEnd (readable_of_convergent hconv)
  have hmove := hR.covariant sourceEnd readable_sourceEnd _ ha
  have hint : ∫ t in (1 : ℝ)..(Real.exp (-1))⁻¹,
      (t : ℂ) ^ ((1 / 2 : ℂ) - 1) * (t : ℂ) ^ (-(1 / 2 : ℂ)) = 1 := by
    have hcongr : EqOn (fun t : ℝ => (t : ℂ) ^ ((1 / 2 : ℂ) - 1) * (t : ℂ) ^ (-(1 / 2 : ℂ)))
        (fun t : ℝ => (t : ℂ) ^ (-1 : ℂ)) (uIcc 1 (Real.exp (-1))⁻¹) := by
      intro t ht
      rw [mem_uIcc] at ht
      have htp : 0 < t := by
        rcases ht with h | h <;> linarith [h.1, inv_pos.mpr ha]
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast htp.ne'
      simp only
      rw [← Complex.cpow_add _ _ ht0]; congr 1; ring
    rw [intervalIntegral.integral_congr hcongr,
      log_integral one_pos (inv_pos.mpr ha) (fun t ht => by
        rw [Complex.cpow_neg_one, Complex.ofReal_inv]),
      div_one, ← Real.exp_neg, neg_neg, Real.log_exp, Complex.ofReal_one]
  rw [source_split ha, hR.homogeneous _ _ hTE,
    hR.additive _ _ readable_sourceEnd (readable_of_convergent hconv),
    hR.agrees _ (readable_of_convergent hconv) (hconv (1 / 2)), (sourceMove_reading ha _).2,
    hint] at hmove
  have h2 := mul_left_cancel₀ (half_pow_ne_zero ha) hmove
  have h10 : (1 : ℂ) = 0 := by linear_combination h2
  exact one_ne_zero h10

/-- **F — A READING EXISTS EXACTLY OFF THE TWO POLES.** -/
theorem a_reading_exists_iff (w : ℂ) : (∃ R, IsSpectralReading w R) ↔ w ≠ 0 ∧ w ≠ 1 / 2 := by
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨fun h => no_reading_at_the_sink_pole ⟨R, h ▸ hR⟩,
      fun h => no_reading_at_the_source_pole ⟨R, h ▸ hR⟩⟩
  · rintro ⟨h0, h1⟩
    exact ⟨_, the_canonical_reading_is_a_reading h0 h1⟩

/-! ## §11 — the heat trace and the covers' trace, and the completed zeta -/

/-- The heat trace, as a complex-valued function. -/
noncomputable def heatTraceC (x : ℝ) : ℂ := ((heatTrace x : ℝ) : ℂ)

/-- The heat trace with the two ends' terms taken off. -/
noncomputable def bulk (x : ℝ) : ℂ := heatTraceC x - sinkEnd x - sourceEnd x

/-- **F — off the joint node the bulk is `endsRemoved`.** -/
theorem bulk_ae : bulk =ᵐ[volume.restrict (Ioi 0)] endsRemoved := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with x hx0 hx1
  have hx0' : (0 : ℝ) < x := hx0
  unfold bulk heatTraceC endsRemoved
  rcases lt_or_gt_of_ne hx1 with h | h
  · have hm : x ∈ Ioo (0 : ℝ) 1 := ⟨hx0', h⟩
    rw [sinkEnd_off (not_lt.mpr h.le), (sourceEnd_on_Ioo hm).2,
      indicator_of_notMem (show x ∉ Ioi (1 : ℝ) from not_lt.mpr h.le), indicator_of_mem hm,
      Complex.ofReal_cpow hx0'.le]
    push_cast; ring
  · have hm : x ∉ Ioo (0 : ℝ) 1 := fun hm => by linarith [hm.2]
    rw [(sinkEnd_on_Ioi h).1, (sinkEnd_on_Ioi h).2,
      indicator_of_mem (show x ∈ Ioi (1 : ℝ) from h), indicator_of_notMem hm]
    ring

theorem endsRemoved_convergent (z : ℂ) : MellinConvergent endsRemoved z := by
  rw [← endsRemoved_eq_f_modif]
  exact ((HurwitzZeta.hurwitzEvenFEPair 0).toStrongFEPair.hasMellin z).1

/-- **F — the bulk's reading converges on the whole plane.** -/
theorem bulk_convergent (z : ℂ) : MellinConvergent bulk z := by
  have h := endsRemoved_convergent z
  unfold MellinConvergent at *
  exact h.congr (bulk_ae.mono fun x hx => by simp only; rw [hx])

theorem bulk_mellin (z : ℂ) : mellin bulk z = mellin endsRemoved z :=
  integral_congr_ae (bulk_ae.mono fun x hx => by simp only; rw [hx])

/-- **F — the heat trace is its bulk plus the two ends' terms.** -/
theorem heat_decomposition : heatTraceC = (⟨bulk, 1, 1, 0⟩ : Decomp).fn := by
  funext x; simp only [Decomp.fn_apply, bulk]; ring

/-- **F — every reading of the heat trace is forced.** -/
theorem every_reading_of_the_heat_trace {w : ℂ} {R : (ℝ → ℂ) → ℂ} (hR : IsSpectralReading w R)
    (hw0 : w ≠ 0) (hw1 : w ≠ 1 / 2) :
    R heatTraceC = mellin endsRemoved w - 1 / w + 1 / (w - 1 / 2) := by
  rw [every_reading_is_forced hR hw0 hw1 bulk_convergent heat_decomposition]
  unfold forcedValue
  simp only
  rw [bulk_mellin]

open RET.Convergence.TheFoldAtTheJointNode (omega omega_hasSum)

/-- The **covers' trace**: every self-cover's winding read at scale `x`, `∑_{n ≥ 1} e^{−π n² x}`. -/
noncomputable def coverTraceC (x : ℝ) : ℂ := ((omega x : ℝ) : ℂ)

/-- **F — the covers' trace is the sum over the covers `n ≥ 1`.** -/
theorem coverTrace_is_the_sum_over_the_covers {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * x)) (omega x) :=
  omega_hasSum hx

/-- **F — the deck counts each cover twice, and the bedrock winding once.** The deck's windings
are `0` and `±n`; the covers are `n ≥ 1`. -/
theorem the_deck_is_the_bedrock_and_each_cover_twice (x : ℝ) : heatTrace x = 1 + 2 * omega x := by
  unfold omega; ring

/-- **F — the covers' trace is half the bulk, half each end, less half the bedrock.** -/
theorem cover_decomposition :
    coverTraceC = (⟨(1 / 2 : ℂ) • bulk, 1 / 2, 1 / 2, -(1 / 2)⟩ : Decomp).fn := by
  funext x
  simp only [Decomp.fn_apply, Pi.smul_apply, smul_eq_mul, coverTraceC, omega, bulk, heatTraceC]
  push_cast
  ring

/-- **F — EVERY READING OF THE COVERS' TRACE IS FORCED.** -/
theorem every_reading_of_the_cover_trace {w : ℂ} {R : (ℝ → ℂ) → ℂ} (hR : IsSpectralReading w R)
    (hw0 : w ≠ 0) (hw1 : w ≠ 1 / 2) :
    R coverTraceC = mellin endsRemoved w / 2 - 1 / 2 / w + 1 / 2 / (w - 1 / 2) := by
  rw [every_reading_is_forced hR hw0 hw1 (fun z => mc_smul (bulk_convergent z) _)
    cover_decomposition]
  unfold forcedValue
  simp only
  rw [mellin_smul', bulk_mellin]
  ring

/-- The **source end's constant**: `1` on `0 < x ≤ 1`. -/
noncomputable def sourceConstant : ℝ → ℂ := (Ioc (0 : ℝ) 1).indicator (fun _ => 1)

/-- **F — THE SOURCE END'S CONSTANT READS `1/w`.** It is the bedrock term less the sink end's term,
up to a piece on `x ≤ 0`, so its reading is `0 − (−1/w)`. -/
theorem the_source_constant_reading_is_forced {w : ℂ} {R : (ℝ → ℂ) → ℂ}
    (hR : IsSpectralReading w R) (hw0 : w ≠ 0) (hw1 : w ≠ 1 / 2) :
    R sourceConstant = 1 / w := by
  set g : ℝ → ℂ := -(Iic (0 : ℝ)).indicator (fun _ => 1)
  have hoff : ∀ t : ℝ, 0 < t → g t = 0 := by
    intro t ht
    have : t ∉ Iic (0 : ℝ) := fun h => absurd (show t ≤ 0 from h) (not_le.mpr ht)
    simp [g, indicator_of_notMem this]
  have hg : ∀ z, MellinConvergent g z := by
    intro z
    unfold MellinConvergent
    refine (integrableOn_zero).congr_fun (fun t ht => ?_) measurableSet_Ioi
    rw [hoff t ht, smul_zero]
  have hgm : mellin g w = 0 := by
    unfold mellin
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℂ))
      (fun t ht => by simp only; rw [hoff t ht, smul_zero])]
    simp
  have hdec : sourceConstant = (⟨g, -1, 0, 1⟩ : Decomp).fn := by
    funext x
    rw [Decomp.fn_apply]
    unfold sourceConstant
    simp only [g, Pi.neg_apply, indicator_apply, mem_Ioc, mem_Iic, sinkEnd, mem_Ioi]
    rcases le_or_gt x 0 with hx | hx
    · have h1 : ¬ 0 < x := not_lt.mpr hx
      have h2 : ¬ 1 < x := by intro h; linarith
      simp [hx, h1, h2]
    · rcases le_or_gt x 1 with hx1 | hx1
      · simp [hx, hx1, not_le.mpr hx, not_lt.mpr hx1]
      · simp [hx, hx1, not_le.mpr hx1, not_le.mpr hx]
  rw [every_reading_is_forced hR hw0 hw1 hg hdec]
  unfold forcedValue
  simp only
  rw [hgm]
  ring

open Classical in
/-- The **reading at the spectral pole** at `s`: the covers' trace, read at the exponent `s/2` by any
reading that exists there. -/
noncomputable def spectralPoleReading (s : ℂ) : ℂ :=
  if h : ∃ R, IsSpectralReading (s / 2) R then h.choose coverTraceC else 0

theorem half_ne_zero' {s : ℂ} (hs0 : s ≠ 0) : s / 2 ≠ 0 := div_ne_zero hs0 two_ne_zero

theorem half_ne_half {s : ℂ} (hs1 : s ≠ 1) : s / 2 ≠ 1 / 2 := fun h => hs1 (by linear_combination 2 * h)

/-- **F — the reading at the spectral pole, computed from the forcing.** -/
theorem spectralPoleReading_eq_ends {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    spectralPoleReading s = mellin endsRemoved (s / 2) / 2 - 1 / s - 1 / (1 - s) := by
  have hex : ∃ R, IsSpectralReading (s / 2) R :=
    ⟨_, the_canonical_reading_is_a_reading (half_ne_zero' hs0) (half_ne_half hs1)⟩
  unfold spectralPoleReading
  rw [dif_pos hex,
    every_reading_of_the_cover_trace hex.choose_spec (half_ne_zero' hs0) (half_ne_half hs1)]
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h2 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp
  ring

/-- **F — THE READING AT THE SPECTRAL POLE IS THE COMPLETED ZETA**, at every `s` off the two
poles. -/
theorem spectralPoleReading_eq_completedRiemannZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    spectralPoleReading s = completedRiemannZeta s := by
  rw [spectralPoleReading_eq_ends hs0 hs1, completedRiemannZeta_eq]
  unfold completedRiemannZeta₀ HurwitzZeta.completedHurwitzZetaEven₀ WeakFEPair.Λ₀
  rw [endsRemoved_eq_f_modif]

/-- **F — the reading is carried to itself by `s ↦ 1 − s`.** -/
theorem spectralPoleReading_one_sub {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    spectralPoleReading (1 - s) = spectralPoleReading s := by
  have h0 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have h1 : 1 - s ≠ 1 := fun h => hs0 (by linear_combination -h)
  rw [spectralPoleReading_eq_completedRiemannZeta h0 h1,
    spectralPoleReading_eq_completedRiemannZeta hs0 hs1, completedRiemannZeta_one_sub]

/-! ## §12 — the two poles are the ends of the exponent ruler, and the ends' exchange pairs them -/

open RET.Convergence.TheArrowsEndsForceTheReflection (EndsExchange endsExchange_iff endsExchange_fixed_iff)

/-- **F — the exchange of the two poles is `σ ↦ ½ − σ`, with weld `¼`.** `TheArrowsEndsForceTheReflection`'s
exchange of two ends, placed at the sink end's pole `0` and the source end's pole `½`. -/
theorem the_poles_exchange (e : ℝ → ℝ) (he : EndsExchange 0 (1 / 2) e) :
    (∀ σ, e σ = 1 / 2 - σ) ∧ (∀ σ, e σ = σ ↔ σ = 1 / 4) :=
  ⟨fun σ => by rw [(endsExchange_iff 0 (1 / 2) e).mp he σ]; ring,
   fun σ => by rw [endsExchange_fixed_iff he σ]; norm_num⟩

/-- **F — the exchange carries the source end's forced value to the sink end's.** At the exchanged
exponent `½ − w` the sink end reads what the source end reads at `w`. -/
theorem the_end_values_are_exchanged (w : ℂ) : -1 / (1 / 2 - w) = 1 / (w - 1 / 2) := by
  rw [show (1 : ℂ) / 2 - w = -(w - 1 / 2) by ring, div_neg, neg_div, neg_neg]

/-! ## §13 — capstone -/

/-- **F (capstone) — THE SPECTRAL POLE'S READING IS UNIQUE, AND ITS READING OF THE COVERS IS THE
COMPLETED ZETA.**

(i) At every exponent off `0` and `½`, a reading of the readable functions — agreeing with the Mellin
integral wherever it converges, linear, and covariant under the ruler's moves — reads the sink end as
`−1/w`, the source end as `1/(w − ½)`, the bedrock term as `0`, and the source end's constant as
`1/w`; so it is forced on everything readable.
(ii) Where the ends' own Mellin integrals converge, those are their values.
(iii) Such a reading exists exactly off `0` and `½`.
(iv) The deck is the bedrock winding and each cover twice: `heatTrace = 1 + 2·ω`, with `ω` the sum over
the covers `n ≥ 1`.
(v) Every reading reads the covers' trace as `mellin endsRemoved w / 2 − ½/w + ½/(w − ½)`, and at `s/2`
that is `completedRiemannZeta s`, off `s = 0, 1`, carried to itself by `s ↦ 1 − s`.
(vi) The source end is the exchange image of the sink end, and the exchange of the two poles carries
one end's value to the other's. -/
theorem the_spectral_pole_reading_is_unique :
    (∀ (w : ℂ) (R : (ℝ → ℂ) → ℂ), IsSpectralReading w R → w ≠ 0 → w ≠ 1 / 2 →
      R sinkEnd = -1 / w ∧ R sourceEnd = 1 / (w - 1 / 2) ∧ R bedrockTerm = 0 ∧
      R sourceConstant = 1 / w) ∧
    (∀ w : ℂ, MellinConvergent sinkEnd w → mellin sinkEnd w = -1 / w) ∧
    (∀ w : ℂ, MellinConvergent sourceEnd w → mellin sourceEnd w = 1 / (w - 1 / 2)) ∧
    (∀ w : ℂ, (∃ R, IsSpectralReading w R) ↔ w ≠ 0 ∧ w ≠ 1 / 2) ∧
    (∀ x : ℝ, heatTrace x = 1 + 2 * omega x) ∧
    (∀ x : ℝ, 0 < x →
      HasSum (fun n : ℕ => Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * x)) (omega x)) ∧
    (∀ (w : ℂ) (R : (ℝ → ℂ) → ℂ), IsSpectralReading w R → w ≠ 0 → w ≠ 1 / 2 →
      R coverTraceC = mellin endsRemoved w / 2 - 1 / 2 / w + 1 / 2 / (w - 1 / 2)) ∧
    (∀ s : ℂ, s ≠ 0 → s ≠ 1 → spectralPoleReading s = completedRiemannZeta s) ∧
    (∀ s : ℂ, s ≠ 0 → s ≠ 1 → spectralPoleReading (1 - s) = spectralPoleReading s) ∧
    (∀ x : ℝ, 0 < x → sourceEnd x = (x : ℂ) ^ (-(1 / 2 : ℂ)) * sinkEnd x⁻¹) ∧
    (∀ w : ℂ, -1 / (1 / 2 - w) = 1 / (w - 1 / 2)) :=
  ⟨fun _ _ hR h0 h1 => ⟨the_sink_end_reading_is_forced hR h0, the_source_end_reading_is_forced hR h1,
     the_bedrock_reading_is_forced hR h0, the_source_constant_reading_is_forced hR h0 h1⟩,
   fun _ h => sinkEnd_mellin_of_convergent h,
   fun _ h => sourceEnd_mellin_of_convergent h,
   a_reading_exists_iff,
   the_deck_is_the_bedrock_and_each_cover_twice,
   fun _ hx => coverTrace_is_the_sum_over_the_covers hx,
   fun _ _ hR h0 h1 => every_reading_of_the_cover_trace hR h0 h1,
   fun _ h0 h1 => spectralPoleReading_eq_completedRiemannZeta h0 h1,
   fun _ h0 h1 => spectralPoleReading_one_sub h0 h1,
   fun _ hx => sourceEnd_is_the_exchange_image hx,
   the_end_values_are_exchanged⟩

/-! ## Axiom footprint -/

#print axioms exists_move
#print axioms sinkMove_mellin
#print axioms sourceMove_mellin
#print axioms the_sink_end_reading_is_forced
#print axioms the_source_end_reading_is_forced
#print axioms every_reading_is_forced
#print axioms decomposition_unique
#print axioms source_coeff_forces
#print axioms ioo_part
#print axioms three_terms_mellin
#print axioms the_bedrock_reading_is_forced
#print axioms the_source_constant_reading_is_forced
#print axioms every_reading_of_the_cover_trace
#print axioms sinkEnd_mellin_of_convergent
#print axioms sourceEnd_mellin_of_convergent
#print axioms the_canonical_reading_is_a_reading
#print axioms no_reading_at_the_sink_pole
#print axioms no_reading_at_the_source_pole
#print axioms a_reading_exists_iff
#print axioms every_reading_of_the_heat_trace
#print axioms cover_decomposition
#print axioms spectralPoleReading_eq_ends
#print axioms spectralPoleReading_eq_completedRiemannZeta
#print axioms spectralPoleReading_one_sub
#print axioms the_poles_exchange
#print axioms the_spectral_pole_reading_is_unique

end RET.Convergence.TheSpectralPoleReadingIsUnique
