/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheAveragedRulerRecursion — the heat trace's average of the length-weighted stage is the channels'
  lengths applied to the stage averages at the dilated heat kernels; at each end the channel's
  reading is absorbed exactly into the dilation

## The dilated heat reading

`heatC c w y := e^{−π c y} y^{w − 1}`: the heat reading at dilation `c` (`c = 1` is the heat trace's own
Gaussian). Its tail above `b` is `tailC c w b := ∫_{y > b} heatC c w y dy`.

## The swap, for any weights and any dilation

For weights `a` growing at most polynomially and any dilation `c ≥ 1`
(`weights_against_tails_average_the_stage`):

  > `∑_{n ≥ 1} a(n) · tailC c w (n²) = ∫_{y > 1} heatC c w y · ∑_{n ≥ 1, n² < y} a(n) dy`

## The rescaling

A composite `d · m` at the undilated kernel is the factor `m` at the kernel dilated by `d²`
(`tail_rescales`):

  > `tailC 1 w ((d m)²) = (d²)^w · tailC (d²) w (m²)`

## The rearrangement

`log n = ∑_{d m = n} Λ(d)`: summing over the covers `n` with their lengths is summing over all pairs of a
channel `d` and a cover `m` (`the_rearrangement`, through `_root_.sigmaAntidiagonalEquivProd`), and the
double sum converges absolutely (`summable_pairs`).

## The averaged ruler recursion

  > `∫_{y > 1} heatC 1 w y · lengthStage s y dy
  >    = ∑_{d ≥ 1} Λ(d) · d^{−s} · (d²)^w · ∫_{x > 1} heatC (d²) w x · stage s x dx`
  > (`the_averaged_ruler_recursion`)

At the source end `w = s/2`, `d^{−s} · (d²)^{s/2} = 1`: each channel's reading is absorbed into its
dilation (`source_end`):

  > `∫_{y > 1} e^{−πy} y^{s/2 − 1} · lengthStage s y dy = ∑_{d ≥ 1} Λ(d) · ∫_{x > 1} e^{−π d² x} x^{s/2 − 1} · stage s x dx`

At the sink end `w = (1−s)/2`, the same holds with `1 − s` in place of `s` (`sink_end`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheStageIsBuiltByComposition
import RET.Convergence.TheFoldPerCover
import Mathlib

namespace RET.Convergence.TheAveragedRulerRecursion

open Complex Real MeasureTheory ArithmeticFunction
open RET.Convergence.TheStageIsBuiltByComposition (coverSet mem_coverSet stage lengthStage)
open RET.Convergence.TheFoldPerCover (cpow_continuousOn sq_cpow_half)

/-! ## §1 — the dilated heat reading and the generic swap -/

/-- The **heat reading at dilation `c`**. -/
noncomputable def heatC (c : ℝ) (w : ℂ) (y : ℝ) : ℂ :=
  ((Real.exp (-π * c * y) : ℝ) : ℂ) * (y : ℂ) ^ (w - 1)

/-- Its **tail** above the scale `b`. -/
noncomputable def tailC (c : ℝ) (w : ℂ) (b : ℝ) : ℂ := ∫ y in Set.Ioi b, heatC c w y

/-- The **weighted stage** at scale `y`: the weights of the covers `n ≥ 1` with `n² < y`. -/
noncomputable def wStage (a : ℕ → ℂ) (y : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (Nat.ceil y), if ((((n + 1 : ℕ)) : ℝ)) ^ 2 < y then a (n + 1) else 0

noncomputable def cW (w : ℂ) : ℝ := |w.re| + 1

noncomputable def halfProfile (w : ℂ) (y : ℝ) : ℝ := y ^ cW w * Real.exp (-(π / 2) * y)

theorem halfProfile_nonneg (w : ℂ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ halfProfile w y :=
  mul_nonneg (Real.rpow_nonneg hy _) (Real.exp_pos _).le

theorem halfProfile_integrableOn (w : ℂ) : IntegrableOn (halfProfile w) (Set.Ioi 1) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := cW w) (p := 1) (b := π / 2)
    (by unfold cW; have := abs_nonneg w.re; linarith) le_rfl (by positivity)
  refine IntegrableOn.congr_fun (h.mono_set (Set.Ioi_subset_Ioi zero_le_one)) (fun x _ => ?_)
    measurableSet_Ioi
  simp only [Real.rpow_one, halfProfile]

theorem heatC_norm_le {c : ℝ} (hc : 1 ≤ c) (w : ℂ) {y : ℝ} (hy : 1 ≤ y) :
    ‖heatC c w y‖ ≤ Real.exp (-π * y) * y ^ cW w := by
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
  unfold heatC
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos hy0]
  apply mul_le_mul
  · apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hy0.le) (sub_nonneg.mpr hc)]
  · refine Real.rpow_le_rpow_of_exponent_le hy ?_
    unfold cW; simp only [Complex.sub_re, Complex.one_re]
    have := le_abs_self w.re; linarith
  · exact Real.rpow_nonneg hy0.le _
  · exact (Real.exp_pos _).le

theorem heatC_integrableOn {c : ℝ} (hc : 1 ≤ c) (w : ℂ) : IntegrableOn (heatC c w) (Set.Ioi 1) := by
  have hmeas : AEStronglyMeasurable (heatC c w) (volume.restrict (Set.Ioi (1 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have h1 : ContinuousOn (fun x : ℝ => ((Real.exp (-π * c * x) : ℝ) : ℂ)) (Set.Ioi 1) :=
      (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn
    exact h1.mul ((cpow_continuousOn (w - 1)).mono (Set.Ioi_subset_Ioi zero_le_one))
  refine Integrable.mono' ((halfProfile_integrableOn w).const_mul (Real.exp (-(π / 2)))) hmeas ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun y hy => ?_)
  have hy1 : 1 ≤ y := le_of_lt hy
  refine (heatC_norm_le hc w hy1).trans ?_
  unfold halfProfile
  have : Real.exp (-π * y) ≤ Real.exp (-(π / 2)) * Real.exp (-(π / 2) * y) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [Real.pi_pos]
  have hp : 0 ≤ y ^ cW w := Real.rpow_nonneg (le_of_lt (lt_trans one_pos hy)) _
  nlinarith [Real.exp_pos (-(π / 2) * y), Real.exp_pos (-π * y)]

/-- The weighted term of the cover `n + 1`. -/
noncomputable def termC (a : ℕ → ℂ) (c : ℝ) (w : ℂ) (n : ℕ) (y : ℝ) : ℂ :=
  a (n + 1) * (Set.Ioi ((((n + 1 : ℕ)) : ℝ) ^ 2)).indicator (heatC c w) y

theorem sq_ge_one (n : ℕ) : (1 : ℝ) ≤ ((((n + 1 : ℕ)) : ℝ)) ^ 2 := by
  have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  nlinarith

theorem termC_integrable (a : ℕ → ℂ) {c : ℝ} (hc : 1 ≤ c) (w : ℂ) (n : ℕ) :
    Integrable (termC a c w n) := by
  have hsub : Set.Ioi ((((n + 1 : ℕ)) : ℝ) ^ 2) ⊆ Set.Ioi 1 := Set.Ioi_subset_Ioi (sq_ge_one n)
  have h := ((heatC_integrableOn hc w).mono_set hsub).integrable_indicator measurableSet_Ioi
  exact h.const_mul _

theorem termC_norm_le (a : ℕ → ℂ) {k : ℕ} (ha : ∀ m : ℕ, 1 ≤ m → ‖a m‖ ≤ (m : ℝ) ^ k)
    {c : ℝ} (hc : 1 ≤ c) (w : ℂ) (n : ℕ) (y : ℝ) :
    ‖termC a c w n y‖ ≤ ((((n + 1 : ℕ)) : ℝ)) ^ k * Real.exp (-(π / 2) * (((n + 1 : ℕ)) : ℝ) ^ 2)
      * (Set.Ioi 1).indicator (halfProfile w) y := by
  unfold termC
  rw [norm_mul]
  have han := ha (n + 1) (Nat.succ_pos n)
  by_cases hy : y ∈ Set.Ioi ((((n + 1 : ℕ)) : ℝ) ^ 2)
  · have hy1 : y ∈ Set.Ioi (1 : ℝ) := lt_of_le_of_lt (sq_ge_one n) hy
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy1]
    have hb := heatC_norm_le hc w (le_of_lt hy1)
    have he : Real.exp (-π * y) ≤ Real.exp (-(π / 2) * (((n + 1 : ℕ)) : ℝ) ^ 2)
        * Real.exp (-(π / 2) * y) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have : (((n + 1 : ℕ)) : ℝ) ^ 2 < y := hy
      nlinarith [Real.pi_pos]
    have hp : 0 ≤ y ^ cW w := Real.rpow_nonneg (le_of_lt (lt_trans one_pos hy1)) _
    unfold halfProfile
    calc ‖a (n + 1)‖ * ‖heatC c w y‖
        ≤ ((((n + 1 : ℕ)) : ℝ)) ^ k * (Real.exp (-π * y) * y ^ cW w) :=
          mul_le_mul han hb (norm_nonneg _) (by positivity)
      _ ≤ ((((n + 1 : ℕ)) : ℝ)) ^ k * ((Real.exp (-(π / 2) * (((n + 1 : ℕ)) : ℝ) ^ 2)
            * Real.exp (-(π / 2) * y)) * y ^ cW w) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hp) (by positivity)
      _ = _ := by ring
  · rw [Set.indicator_of_notMem hy, norm_zero, mul_zero]
    have : 0 ≤ (Set.Ioi 1).indicator (halfProfile w) y :=
      Set.indicator_nonneg (fun x hx => halfProfile_nonneg w (le_of_lt (lt_trans one_pos hx))) y
    positivity

theorem summable_termC_norms (a : ℕ → ℂ) {k : ℕ} (ha : ∀ m : ℕ, 1 ≤ m → ‖a m‖ ≤ (m : ℝ) ^ k)
    {c : ℝ} (hc : 1 ≤ c) (w : ℂ) :
    Summable (fun n : ℕ => ∫ y, ‖termC a c w n y‖) := by
  set C := ∫ y, (Set.Ioi 1).indicator (halfProfile w) y
  have hI : Integrable ((Set.Ioi 1).indicator (halfProfile w)) :=
    (halfProfile_integrableOn w).integrable_indicator measurableSet_Ioi
  have hbound : ∀ n : ℕ, (∫ y, ‖termC a c w n y‖)
      ≤ (((n + 1 : ℕ) : ℝ)) ^ k * Real.exp (-1 * (((n + 1 : ℕ) : ℝ))) * C := by
    intro n
    have hle := integral_mono (termC_integrable a hc w n).norm (hI.const_mul
      (((((n + 1 : ℕ)) : ℝ)) ^ k * Real.exp (-(π / 2) * (((n + 1 : ℕ)) : ℝ) ^ 2)))
      (fun y => termC_norm_le a ha hc w n y)
    rw [integral_const_mul] at hle
    refine hle.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun y =>
      Set.indicator_nonneg (fun x hx => halfProfile_nonneg w (le_of_lt (lt_trans one_pos hx))) y))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hm1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have := Real.pi_gt_three
    nlinarith
  refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun y => norm_nonneg _) hbound ?_
  refine Summable.mul_right C ?_
  have h := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul k one_pos)
  refine h.congr fun n => ?_
  push_cast; ring_nf

theorem termC_sum_pointwise (a : ℕ → ℂ) (c : ℝ) (w : ℂ) (y : ℝ) :
    ∑' n : ℕ, termC a c w n y = heatC c w y * wStage a y := by
  unfold wStage termC
  rw [Finset.mul_sum, tsum_eq_sum (s := Finset.range (Nat.ceil y))]
  · refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : ((((n + 1 : ℕ)) : ℝ)) ^ 2 < y
    · rw [Set.indicator_of_mem (show y ∈ Set.Ioi ((((n + 1 : ℕ)) : ℝ) ^ 2) from h), if_pos h]; ring
    · rw [Set.indicator_of_notMem (show y ∉ Set.Ioi ((((n + 1 : ℕ)) : ℝ) ^ 2) from h), if_neg h]
      ring
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hny : y ≤ ((n + 1 : ℕ) : ℝ) := by
      have := Nat.le_ceil y
      have : (Nat.ceil y : ℝ) ≤ n := by exact_mod_cast hn
      push_cast; linarith
    have hge : y ≤ ((((n + 1 : ℕ)) : ℝ)) ^ 2 := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    rw [Set.indicator_of_notMem (show y ∉ Set.Ioi ((((n + 1 : ℕ)) : ℝ) ^ 2) from not_lt.mpr hge),
      mul_zero]

theorem wStage_below_one (a : ℕ → ℂ) {y : ℝ} (hy : y ≤ 1) : wStage a y = 0 := by
  unfold wStage
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [if_neg (by have := sq_ge_one n; linarith)]

/-- **F — THE SWAP, for any weights of polynomial growth and any dilation `c ≥ 1`.** -/
theorem weights_against_tails_average_the_stage (a : ℕ → ℂ) {k : ℕ}
    (ha : ∀ m : ℕ, 1 ≤ m → ‖a m‖ ≤ (m : ℝ) ^ k) {c : ℝ} (hc : 1 ≤ c) (w : ℂ) :
    HasSum (fun n : ℕ => a (n + 1) * tailC c w ((((n + 1 : ℕ)) : ℝ) ^ 2))
      (∫ y in Set.Ioi (1 : ℝ), heatC c w y * wStage a y) := by
  have h := hasSum_integral_of_summable_integral_norm (fun n => termC_integrable a hc w n)
    (summable_termC_norms a ha hc w)
  have hterm : ∀ n : ℕ, (∫ y, termC a c w n y) = a (n + 1) * tailC c w ((((n + 1 : ℕ)) : ℝ) ^ 2) := by
    intro n
    unfold termC tailC
    have hcm : (∫ y, a (n + 1) * (Set.Ioi ((((n + 1 : ℕ)) : ℝ) ^ 2)).indicator (heatC c w) y)
        = a (n + 1) * ∫ y, (Set.Ioi ((((n + 1 : ℕ)) : ℝ) ^ 2)).indicator (heatC c w) y :=
      integral_const_mul _ _
    rw [hcm, integral_indicator measurableSet_Ioi]
  have hlim : (∫ y, ∑' n : ℕ, termC a c w n y) = ∫ y in Set.Ioi (1 : ℝ), heatC c w y * wStage a y := by
    simp_rw [termC_sum_pointwise]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy
    rw [wStage_below_one a (not_lt.mp hy), mul_zero]
  rw [← hlim]
  exact h.congr_fun fun n => (hterm n).symm

/-! ## §2 — the weighted stage over the cover set -/

theorem wStage_eq_coverSet (a : ℕ → ℂ) (y : ℝ) : wStage a y = ∑ n ∈ coverSet y, a n := by
  unfold wStage
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun n => n + 1) (fun n => n - 1) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter] at hn
    rw [mem_coverSet]
    dsimp only
    exact ⟨by omega, by exact_mod_cast hn.2⟩
  · intro n hn
    rw [mem_coverSet] at hn
    rw [Finset.mem_filter, Finset.mem_range]
    dsimp only
    have hn1 : n - 1 + 1 = n := by omega
    refine ⟨?_, by rw [hn1]; exact hn.2⟩
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
    have hle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hcl := Nat.le_ceil y
    have : (n : ℝ) < (Nat.ceil y : ℝ) + 1 := by linarith [hn.2]
    have : n < Nat.ceil y + 1 := by exact_mod_cast this
    omega
  · intro n _; simp
  · intro n hn
    rw [mem_coverSet] at hn
    simp only; omega
  · intro n _; rfl

/-- The cover readings, `n ↦ n^{−s}`. -/
noncomputable def readings (s : ℂ) (n : ℕ) : ℂ := (n : ℂ) ^ (-s)

/-- The length-weighted cover readings, `n ↦ log n · n^{−s}`. -/
noncomputable def lengthReadings (s : ℂ) (n : ℕ) : ℂ := ((Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s)

theorem stage_eq_wStage (s : ℂ) (y : ℝ) : stage s y = wStage (readings s) y := by
  rw [wStage_eq_coverSet]; rfl

theorem lengthStage_eq_wStage (s : ℂ) (y : ℝ) : lengthStage s y = wStage (lengthReadings s) y := by
  rw [wStage_eq_coverSet]; rfl

theorem readings_bound (s : ℂ) : ∀ m : ℕ, 1 ≤ m → ‖readings s m‖ ≤ (m : ℝ) ^ (Nat.ceil |s.re|) := by
  intro m hm
  unfold readings
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hm1
    (by have := neg_le_abs s.re; have := Nat.le_ceil |s.re|; linarith)

theorem lengthReadings_bound (s : ℂ) :
    ∀ m : ℕ, 1 ≤ m → ‖lengthReadings s m‖ ≤ (m : ℝ) ^ (Nat.ceil |s.re| + 1) := by
  intro m hm
  unfold lengthReadings
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hm1), pow_succ]
  have hr := readings_bound s m hm
  unfold readings at hr
  have hl : Real.log m ≤ m := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h0 : 0 ≤ ‖(m : ℂ) ^ (-s)‖ := norm_nonneg _
  have h1 : 0 ≤ (m : ℝ) ^ (Nat.ceil |s.re|) := by positivity
  nlinarith [Real.log_nonneg hm1]

/-! ## §3 — the rescaling -/

/-- **F — THE RESCALING.** `tailC 1 w ((d m)²) = (d²)^w · tailC (d²) w (m²)`. -/
theorem tail_rescales (w : ℂ) {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    tailC 1 w ((((d * m : ℕ)) : ℝ) ^ 2)
      = ((((d : ℝ) ^ 2 : ℝ)) : ℂ) ^ w * tailC ((d : ℝ) ^ 2) w (((m : ℕ) : ℝ) ^ 2) := by
  set b : ℝ := (d : ℝ) ^ 2 with hbdef
  have hb : 0 < b := by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                        rw [hbdef]; positivity
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold tailC
  have hcomp := integral_comp_mul_left_Ioi (heatC 1 w) (((m : ℕ) : ℝ) ^ 2) hb
  have hba : b * (((m : ℕ) : ℝ) ^ 2) = (((d * m : ℕ)) : ℝ) ^ 2 := by rw [hbdef]; push_cast; ring
  rw [hba] at hcomp
  have hpt : ∀ x : ℝ, 0 < x → heatC 1 w (b * x) = (b : ℂ) ^ (w - 1) * heatC b w x := by
    intro x hx
    unfold heatC
    rw [show -π * 1 * (b * x) = -π * b * x by ring, show ((b * x : ℝ) : ℂ) = (b : ℂ) * (x : ℂ) by
      push_cast; ring]
    rw [show ((b : ℂ) * (x : ℂ)) ^ (w - 1) = (b : ℂ) ^ (w - 1) * (x : ℂ) ^ (w - 1) from
      Complex.mul_cpow_ofReal_nonneg hb.le hx.le _]
    ring
  have hleft : (∫ x in Set.Ioi (((m : ℕ) : ℝ) ^ 2), heatC 1 w (b * x))
      = (b : ℂ) ^ (w - 1) * ∫ x in Set.Ioi (((m : ℕ) : ℝ) ^ 2), heatC b w x := by
    have hc : (∫ x in Set.Ioi (((m : ℕ) : ℝ) ^ 2), (b : ℂ) ^ (w - 1) * heatC b w x)
        = (b : ℂ) ^ (w - 1) * ∫ x in Set.Ioi (((m : ℕ) : ℝ) ^ 2), heatC b w x := integral_const_mul _ _
    rw [← hc]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => hpt x ?_
    exact lt_of_le_of_lt (by positivity) hx
  rw [hleft] at hcomp
  have hcomp' := hcomp.trans Complex.real_smul
  have hsplit : (b : ℂ) ^ w = (b : ℂ) * (b : ℂ) ^ (w - 1) := by
    have e : (b : ℂ) ^ w = (b : ℂ) ^ ((1 : ℂ) + (w - 1)) := by congr 1; ring
    rw [e, Complex.cpow_add _ _ hbC, Complex.cpow_one]
  rw [hsplit, mul_assoc, hcomp']
  push_cast
  field_simp

/-! ## §4 — the rearrangement over channels and covers -/

/-- The pair term: channel `d`, cover `m`, at the composite `d m`. -/
noncomputable def pairTerm (s w : ℂ) (p : ℕ+ × ℕ+) : ℂ :=
  ((Λ (p.1 : ℕ) : ℝ) : ℂ) * ((((p.1 : ℕ) * (p.2 : ℕ) : ℕ)) : ℂ) ^ (-s)
    * tailC 1 w (((((p.1 : ℕ) * (p.2 : ℕ) : ℕ)) : ℝ) ^ 2)

theorem tailC_norm_le (w : ℂ) {b : ℝ} (hb : 1 ≤ b) :
    ‖tailC 1 w b‖ ≤ Real.exp (-(π / 2) * b) * ∫ y in Set.Ioi (1 : ℝ), halfProfile w y := by
  unfold tailC
  have hsub : Set.Ioi b ⊆ Set.Ioi 1 := Set.Ioi_subset_Ioi hb
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint : IntegrableOn (fun y => Real.exp (-(π / 2) * b) * halfProfile w y) (Set.Ioi b) :=
    ((halfProfile_integrableOn w).mono_set hsub).const_mul _
  refine (setIntegral_mono_on ((heatC_integrableOn le_rfl w).mono_set hsub).norm hint
    measurableSet_Ioi fun y hy => ?_).trans ?_
  · have hy1 : 1 ≤ y := le_of_lt (lt_of_le_of_lt hb hy)
    refine (heatC_norm_le le_rfl w hy1).trans ?_
    unfold halfProfile
    have : Real.exp (-π * y) ≤ Real.exp (-(π / 2) * b) * Real.exp (-(π / 2) * y) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have : b < y := hy
      nlinarith [Real.pi_pos]
    have hp : 0 ≤ y ^ cW w := Real.rpow_nonneg (by linarith) _
    nlinarith [Real.exp_pos (-(π / 2) * y), Real.exp_pos (-π * y), Real.exp_pos (-(π / 2) * b)]
  · rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact setIntegral_mono_set (halfProfile_integrableOn w)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun y hy =>
        halfProfile_nonneg w (le_of_lt (lt_trans one_pos hy))))
      hsub.eventuallyLE

theorem pnat_bound (k : ℕ) : Summable (fun d : ℕ+ => ((d : ℕ) : ℝ) ^ k * Real.exp (-(π / 4) * ((d : ℕ) : ℝ) ^ 2)) := by
  rw [summable_pnat_iff_summable_succ
    (f := fun n : ℕ => (n : ℝ) ^ k * Real.exp (-(π / 4) * (n : ℝ) ^ 2))]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul k (r := 1 / 2) (by norm_num)))
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have := Real.pi_gt_three
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  nlinarith [mul_le_mul h1 h1 zero_le_one (by linarith)]

/-- **F — the pair terms are absolutely summable.** -/
theorem summable_pairs (s w : ℂ) : Summable (fun p : ℕ+ × ℕ+ => ‖pairTerm s w p‖) := by
  set C := ∫ y in Set.Ioi (1 : ℝ), halfProfile w y
  set k := Nat.ceil |s.re|
  have hC : 0 ≤ C := setIntegral_nonneg measurableSet_Ioi fun y hy =>
    halfProfile_nonneg w (le_of_lt (lt_trans one_pos hy))
  have hprod := (pnat_bound (k + 1)).mul_of_nonneg (pnat_bound k) (fun _ => by positivity)
    (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) (hprod.mul_right C)
  obtain ⟨d, m⟩ := p
  have hd1 : (1 : ℝ) ≤ ((d : ℕ) : ℝ) := by exact_mod_cast d.pos
  have hm1 : (1 : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast m.pos
  unfold pairTerm
  simp only
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
  have hΛ : Λ (d : ℕ) ≤ ((d : ℕ) : ℝ) :=
    (vonMangoldt_le_log).trans ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  have hr := readings_bound s ((d : ℕ) * (m : ℕ)) (Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero d.ne_zero m.ne_zero))
  unfold readings at hr
  have hdm : (1 : ℝ) ≤ ((d : ℕ) : ℝ) * ((m : ℕ) : ℝ) := by nlinarith
  have hdm1 : (1 : ℝ) ≤ ((((d : ℕ) * (m : ℕ) : ℕ)) : ℝ) ^ 2 := by push_cast; nlinarith
  have ht := tailC_norm_le w hdm1
  have hexp : Real.exp (-(π / 2) * ((((d : ℕ) * (m : ℕ) : ℕ)) : ℝ) ^ 2)
      ≤ Real.exp (-(π / 4) * ((d : ℕ) : ℝ) ^ 2) * Real.exp (-(π / 4) * ((m : ℕ) : ℝ) ^ 2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    push_cast
    have := Real.pi_pos
    have hm2 : (1 : ℝ) ≤ ((m : ℕ) : ℝ) ^ 2 := by nlinarith
    have hd2 : (1 : ℝ) ≤ ((d : ℕ) : ℝ) ^ 2 := by nlinarith
    have h1 : ((d : ℕ) : ℝ) ^ 2 ≤ (((d : ℕ) : ℝ) * ((m : ℕ) : ℝ)) ^ 2 := by
      rw [mul_pow]; nlinarith [mul_nonneg (sq_nonneg ((d : ℕ) : ℝ)) (sub_nonneg.mpr hm2)]
    have h2 : ((m : ℕ) : ℝ) ^ 2 ≤ (((d : ℕ) : ℝ) * ((m : ℕ) : ℝ)) ^ 2 := by
      rw [mul_pow]; nlinarith [mul_nonneg (sq_nonneg ((m : ℕ) : ℝ)) (sub_nonneg.mpr hd2)]
    nlinarith
  push_cast at hr ht hexp ⊢
  have hpow : (((d : ℕ) : ℝ) * ((m : ℕ) : ℝ)) ^ k = ((d : ℕ) : ℝ) ^ k * ((m : ℕ) : ℝ) ^ k := mul_pow _ _ _
  rw [hpow] at hr
  have e1 : 0 ≤ Real.exp (-(π / 4) * ((d : ℕ) : ℝ) ^ 2) := (Real.exp_pos _).le
  have e2 : 0 ≤ Real.exp (-(π / 4) * ((m : ℕ) : ℝ) ^ 2) := (Real.exp_pos _).le
  have hdk : 0 ≤ ((d : ℕ) : ℝ) ^ k := by positivity
  have hmk : 0 ≤ ((m : ℕ) : ℝ) ^ k := by positivity
  calc Λ (d : ℕ) * ‖(((d : ℕ) : ℂ) * ((m : ℕ) : ℂ)) ^ (-s)‖
        * ‖tailC 1 w ((((d : ℕ) : ℝ) * ((m : ℕ) : ℝ)) ^ 2)‖
      ≤ ((d : ℕ) : ℝ) * (((d : ℕ) : ℝ) ^ k * ((m : ℕ) : ℝ) ^ k)
        * (Real.exp (-(π / 4) * ((d : ℕ) : ℝ) ^ 2) * Real.exp (-(π / 4) * ((m : ℕ) : ℝ) ^ 2) * C) := by
        apply mul_le_mul (mul_le_mul hΛ hr (norm_nonneg _) (by linarith))
          (ht.trans (mul_le_mul_of_nonneg_right hexp hC)) (norm_nonneg _) (by positivity)
    _ = ((d : ℕ) : ℝ) ^ (k + 1) * Real.exp (-(π / 4) * ((d : ℕ) : ℝ) ^ 2)
        * (((m : ℕ) : ℝ) ^ k * Real.exp (-(π / 4) * ((m : ℕ) : ℝ) ^ 2)) * C := by ring

/-- **F — THE REARRANGEMENT.** Summing the covers with their lengths is summing all pairs of a channel
and a cover. -/
theorem the_rearrangement (s w : ℂ) :
    ∑' n : ℕ+, lengthReadings s n * tailC 1 w ((((n : ℕ)) : ℝ) ^ 2)
      = ∑' d : ℕ+, ∑' m : ℕ+, pairTerm s w (d, m) := by
  rw [← (summable_pairs s w).of_norm.tsum_prod]
  rw [← _root_.sigmaAntidiagonalEquivProd.tsum_eq]
  have hsig : Summable (fun x : (Σ n : ℕ+, Nat.divisorsAntidiagonal n) =>
      pairTerm s w (_root_.sigmaAntidiagonalEquivProd x)) :=
    (_root_.sigmaAntidiagonalEquivProd.summable_iff.mpr (summable_pairs s w).of_norm)
  rw [hsig.tsum_sigma' (fun n => (hasSum_fintype _).summable)]
  congr 1; funext n
  rw [tsum_fintype, Finset.univ_eq_attach]
  have hval : ∀ x ∈ (Nat.divisorsAntidiagonal n).attach,
      pairTerm s w (_root_.sigmaAntidiagonalEquivProd ⟨n, x⟩)
        = ((Λ x.1.1 : ℝ) : ℂ) * (((n : ℕ) : ℂ)) ^ (-s) * tailC 1 w ((((n : ℕ)) : ℝ) ^ 2) := by
    intro x _
    have hx := (Nat.mem_divisorsAntidiagonal.mp x.2).1
    simp only [pairTerm, _root_.sigmaAntidiagonalEquivProd, _root_.divisorsAntidiagonalFactors,
      Equiv.coe_fn_mk, PNat.mk_coe]
    rw [hx]
  rw [Finset.sum_congr rfl hval, ← Finset.sum_mul, ← Finset.sum_mul]
  have hΛ : ∑ x ∈ (Nat.divisorsAntidiagonal n).attach, ((Λ x.1.1 : ℝ) : ℂ) = ((Real.log n : ℝ) : ℂ) := by
    rw [Finset.sum_attach (Nat.divisorsAntidiagonal n) (fun x => ((Λ x.1 : ℝ) : ℂ)),
      Nat.sum_divisorsAntidiagonal (fun a _ => ((Λ a : ℝ) : ℂ)), ← vonMangoldt_sum]
    push_cast; rfl
  rw [hΛ]
  unfold lengthReadings
  ring

/-! ## §5 — the averaged ruler recursion -/

theorem d_sq_ge_one (d : ℕ+) : (1 : ℝ) ≤ ((d : ℕ) : ℝ) ^ 2 := by
  have : (1 : ℝ) ≤ ((d : ℕ) : ℝ) := by exact_mod_cast d.pos
  nlinarith

/-- For each channel `d`, its pair terms sum to the stage average at the kernel dilated by `d²`. -/
theorem channel_sum (s w : ℂ) (d : ℕ+) :
    ∑' m : ℕ+, pairTerm s w (d, m)
      = ((Λ (d : ℕ) : ℝ) : ℂ) * (((d : ℕ) : ℂ)) ^ (-s) * ((((d : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ w
        * ∫ x in Set.Ioi (1 : ℝ), heatC (((d : ℕ) : ℝ) ^ 2) w x * stage s x := by
  have hd1 : 1 ≤ (d : ℕ) := d.pos
  have hpt : ∀ m : ℕ+, pairTerm s w (d, m)
      = (((Λ (d : ℕ) : ℝ) : ℂ) * (((d : ℕ) : ℂ)) ^ (-s) * ((((d : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ w)
        * (readings s (m : ℕ) * tailC (((d : ℕ) : ℝ) ^ 2) w ((((m : ℕ)) : ℝ) ^ 2)) := by
    intro m
    unfold pairTerm readings
    simp only
    rw [tail_rescales w hd1 (m : ℕ), Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring
  simp_rw [hpt]
  rw [tsum_mul_left]
  congr 1
  have h := weights_against_tails_average_the_stage (readings s) (readings_bound s) (d_sq_ge_one d) w
  have hM : (∑' m : ℕ+, readings s (m : ℕ) * tailC (((d : ℕ) : ℝ) ^ 2) w ((((m : ℕ)) : ℝ) ^ 2))
      = ∑' m : ℕ, readings s (m + 1) * tailC (((d : ℕ) : ℝ) ^ 2) w ((((m + 1 : ℕ)) : ℝ) ^ 2) :=
    tsum_pnat_eq_tsum_succ (f := fun m : ℕ => readings s m * tailC (((d : ℕ) : ℝ) ^ 2) w (((m : ℕ) : ℝ) ^ 2))
  rw [hM, h.tsum_eq]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  rw [stage_eq_wStage]

/-- **F — THE AVERAGED RULER RECURSION.** -/
theorem the_averaged_ruler_recursion (s w : ℂ) :
    (∫ y in Set.Ioi (1 : ℝ), heatC 1 w y * lengthStage s y)
      = ∑' d : ℕ+, ((Λ (d : ℕ) : ℝ) : ℂ) * (((d : ℕ) : ℂ)) ^ (-s)
          * ((((d : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ w
          * ∫ x in Set.Ioi (1 : ℝ), heatC (((d : ℕ) : ℝ) ^ 2) w x * stage s x := by
  have h := weights_against_tails_average_the_stage (lengthReadings s) (lengthReadings_bound s)
    le_rfl w
  have hL : (∑' n : ℕ+, lengthReadings s (n : ℕ) * tailC 1 w ((((n : ℕ)) : ℝ) ^ 2))
      = ∑' n : ℕ, lengthReadings s (n + 1) * tailC 1 w ((((n + 1 : ℕ)) : ℝ) ^ 2) :=
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ => lengthReadings s n * tailC 1 w (((n : ℕ) : ℝ) ^ 2))
  have hint : (∫ y in Set.Ioi (1 : ℝ), heatC 1 w y * lengthStage s y)
      = ∫ y in Set.Ioi (1 : ℝ), heatC 1 w y * wStage (lengthReadings s) y :=
    setIntegral_congr_fun measurableSet_Ioi fun y _ => by rw [lengthStage_eq_wStage]
  rw [hint, ← h.tsum_eq, ← hL, the_rearrangement]
  congr 1; funext d
  exact channel_sum s w d

/-- **F — THE SOURCE END.** At `w = s/2` each channel's reading is absorbed into its dilation. -/
theorem source_end (s : ℂ) :
    (∫ y in Set.Ioi (1 : ℝ), heatC 1 (s / 2) y * lengthStage s y)
      = ∑' d : ℕ+, ((Λ (d : ℕ) : ℝ) : ℂ)
          * ∫ x in Set.Ioi (1 : ℝ), heatC (((d : ℕ) : ℝ) ^ 2) (s / 2) x * stage s x := by
  rw [the_averaged_ruler_recursion]
  congr 1; funext d
  have hd1 : 1 ≤ (d : ℕ) := d.pos
  have hd0 : (((d : ℕ) : ℂ)) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => by exact_mod_cast (Nat.pos_iff_ne_zero.mp hd1) (by exact_mod_cast h.1)
  rw [sq_cpow_half hd1, Complex.cpow_neg]
  field_simp

/-- **F — THE SINK END.** At `w = (1 − s)/2` the same absorption, with `1 − s` in place of `s`. -/
theorem sink_end (s : ℂ) :
    (∫ y in Set.Ioi (1 : ℝ), heatC 1 ((1 - s) / 2) y * lengthStage (1 - s) y)
      = ∑' d : ℕ+, ((Λ (d : ℕ) : ℝ) : ℂ)
          * ∫ x in Set.Ioi (1 : ℝ), heatC (((d : ℕ) : ℝ) ^ 2) ((1 - s) / 2) x * stage (1 - s) x :=
  source_end (1 - s)

/-! ## Axiom footprint -/

#print axioms weights_against_tails_average_the_stage
#print axioms wStage_eq_coverSet
#print axioms tail_rescales
#print axioms summable_pairs
#print axioms the_rearrangement
#print axioms channel_sum
#print axioms the_averaged_ruler_recursion
#print axioms source_end
#print axioms sink_end

end RET.Convergence.TheAveragedRulerRecursion
