/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheFoldAveragesTheTruncations — summed over the covers, the tails become the size-truncated stages,
  and each end of the fold is the spectral pole's heat-weighted reading of those stages over every
  truncation scale at once

## The size-truncated stage at scale `y`

At the scale `y`, the covers whose doubled scale lies below it, `n² < y`, form the stage

  > `sizeStage s y := ∑_{n ≥ 1, n² < y} n^{−s}` — the covers up to `√y`, each read at `s`.

These are the size truncations of `TheLiteralPresentationIsCompositionClosed`: not closed under
composition (`size_truncation_not_closed`).

## The swap

Each tail is the spectral pole's reading above the cover's doubled scale, `T(w, n²) = ∫_{y > n²} e^{−πy}
y^{w−1} dy` (`TheFoldPerCover.tail`). Summing the covers' readings against their tails and exchanging the
sum with the reading over the scale:

  > `∑_{n ≥ 1} n^{−s} · T(w, n²) = ∫_{y > 1} e^{−π y} y^{w − 1} · sizeStage s y dy`
  > (`covers_against_tails_average_the_stages`)

for every `s` and `w`. The exchange is controlled by `e^{−π y} ≤ e^{−π n²/2} e^{−π y/2}` on `y > n²`, which
makes the covers' contributions summable against one integrable profile.

## The node equation as the two ends' averages

With `w = s/2` at the source end and `w = (1−s)/2` at the sink end (`TheFoldPerCover.the_node_equation_per_cover`):

  > `Λ(s) = ∫_{y > 1} e^{−π y} (y^{s/2 − 1} · sizeStage s y + y^{(1−s)/2 − 1} · sizeStage (1−s) y) dy − 1/s − 1/(1−s)`
  > (`the_node_equation_as_averaged_truncations`)

Each end reads every size truncation, weighted by the heat trace's Gaussian, over the whole continuum of
truncation scales. No single truncation is closed under composition; the family over all scales is the
whole cover monoid.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheFoldPerCover
import RET.Convergence.TheLiteralPresentationIsCompositionClosed
import Mathlib

namespace RET.Convergence.TheFoldAveragesTheTruncations

open Complex Real MeasureTheory
open RET.Convergence.TheFoldPerCover (tail cpow_continuousOn the_node_equation_per_cover)

/-! ## §1 — the size-truncated stage -/

/-- The **size-truncated stage** at scale `y`: every cover `n ≥ 1` with `n² < y`, read at `s`. -/
noncomputable def sizeStage (s : ℂ) (y : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (Nat.ceil y), if ((((n + 1 : ℕ)) : ℝ)) ^ 2 < y then (((n + 1 : ℕ)) : ℂ) ^ (-s) else 0

/-- The heat-weighted reading `e^{−πy} y^{w−1}` of the scale. -/
noncomputable def heatReading (w : ℂ) (y : ℝ) : ℂ := ((Real.exp (-π * y) : ℝ) : ℂ) * (y : ℂ) ^ (w - 1)

/-- The cover `n + 1`'s term: its reading at `s` against the heat reading above its doubled scale. -/
noncomputable def stageTerm (s w : ℂ) (n : ℕ) (y : ℝ) : ℂ :=
  (((n + 1 : ℕ)) : ℂ) ^ (-s) * (Set.Ioi ((((n + 1 : ℕ)) : ℝ) ^ 2)).indicator (heatReading w) y

/-! ## §2 — bounds -/

noncomputable def cW (w : ℂ) : ℝ := |w.re| + 1

theorem heatReading_norm_le (w : ℂ) {y : ℝ} (hy : 1 ≤ y) :
    ‖heatReading w y‖ ≤ Real.exp (-π * y) * y ^ cW w := by
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
  unfold heatReading
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos hy0]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy ?_) (Real.exp_pos _).le
  unfold cW
  simp only [Complex.sub_re, Complex.one_re]
  have := le_abs_self w.re; linarith

/-- The profile dominating every cover's term, on `y > 1`. -/
noncomputable def halfProfile (w : ℂ) (y : ℝ) : ℝ := y ^ cW w * Real.exp (-(π / 2) * y)

theorem halfProfile_integrableOn (w : ℂ) : IntegrableOn (halfProfile w) (Set.Ioi 1) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := cW w) (p := 1) (b := π / 2)
    (by unfold cW; have := abs_nonneg w.re; linarith) le_rfl (by positivity)
  refine IntegrableOn.congr_fun (h.mono_set (Set.Ioi_subset_Ioi zero_le_one)) (fun x _ => ?_)
    measurableSet_Ioi
  simp only [Real.rpow_one, halfProfile]

theorem heatReading_integrableOn (w : ℂ) : IntegrableOn (heatReading w) (Set.Ioi 1) := by
  have hmeas : AEStronglyMeasurable (heatReading w) (volume.restrict (Set.Ioi (1 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have hc : ContinuousOn (fun x : ℝ => ((Real.exp (-π * x) : ℝ) : ℂ)) (Set.Ioi 1) :=
      (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn
    exact hc.mul ((cpow_continuousOn (w - 1)).mono (Set.Ioi_subset_Ioi zero_le_one))
  refine Integrable.mono' ((halfProfile_integrableOn w).const_mul (Real.exp (-(π / 2)))) hmeas ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun y hy => ?_)
  have hy1 : 1 ≤ y := le_of_lt hy
  refine (heatReading_norm_le w hy1).trans ?_
  unfold halfProfile
  have : Real.exp (-π * y) ≤ Real.exp (-(π / 2)) * Real.exp (-(π / 2) * y) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [Real.pi_pos]
  have hp : 0 ≤ y ^ cW w := Real.rpow_nonneg (le_of_lt (lt_trans one_pos hy)) _
  nlinarith [Real.exp_pos (-(π / 2) * y), Real.exp_pos (-π * y)]

theorem stageTerm_integrable (s w : ℂ) (n : ℕ) : Integrable (stageTerm s w n) := by
  have hsub : Set.Ioi ((((n + 1 : ℕ)) : ℝ) ^ 2) ⊆ Set.Ioi 1 := by
    apply Set.Ioi_subset_Ioi
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith
  have h := ((heatReading_integrableOn w).mono_set hsub).integrable_indicator measurableSet_Ioi
  exact h.const_mul _

theorem stageTerm_norm_le (s w : ℂ) (n : ℕ) (y : ℝ) :
    ‖stageTerm s w n y‖ ≤ ((((n + 1 : ℕ)) : ℝ)) ^ (-s.re) * Real.exp (-(π / 2) * (((n + 1 : ℕ)) : ℝ) ^ 2)
      * (Set.Ioi 1).indicator (halfProfile w) y := by
  unfold stageTerm
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), Complex.neg_re]
  by_cases hy : y ∈ Set.Ioi ((((n + 1 : ℕ)) : ℝ) ^ 2)
  · have hm1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hsq : (1 : ℝ) ≤ ((((n + 1 : ℕ)) : ℝ)) ^ 2 := by nlinarith
    have hy1 : y ∈ Set.Ioi (1 : ℝ) := lt_of_le_of_lt hsq hy
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy1]
    have hb := heatReading_norm_le w (le_of_lt hy1)
    have he : Real.exp (-π * y) ≤ Real.exp (-(π / 2) * (((n + 1 : ℕ)) : ℝ) ^ 2)
        * Real.exp (-(π / 2) * y) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have : (((n + 1 : ℕ)) : ℝ) ^ 2 < y := hy
      nlinarith [Real.pi_pos]
    have hp : 0 ≤ y ^ cW w := Real.rpow_nonneg (le_of_lt (lt_trans one_pos hy1)) _
    have hn0 : 0 ≤ ((((n + 1 : ℕ)) : ℝ)) ^ (-s.re) := Real.rpow_nonneg (by positivity) _
    unfold halfProfile
    calc ((((n + 1 : ℕ)) : ℝ)) ^ (-s.re) * ‖heatReading w y‖
        ≤ ((((n + 1 : ℕ)) : ℝ)) ^ (-s.re) * (Real.exp (-π * y) * y ^ cW w) :=
          mul_le_mul_of_nonneg_left hb hn0
      _ ≤ ((((n + 1 : ℕ)) : ℝ)) ^ (-s.re) * ((Real.exp (-(π / 2) * (((n + 1 : ℕ)) : ℝ) ^ 2)
            * Real.exp (-(π / 2) * y)) * y ^ cW w) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hp) hn0
      _ = _ := by ring
  · rw [Set.indicator_of_notMem hy, norm_zero, mul_zero]
    have : 0 ≤ (Set.Ioi 1).indicator (halfProfile w) y := by
      apply Set.indicator_nonneg; intro x hx
      unfold halfProfile
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt (lt_trans one_pos hx)) _) (Real.exp_pos _).le
    have hn0 : 0 ≤ ((((n + 1 : ℕ)) : ℝ)) ^ (-s.re) := Real.rpow_nonneg (by positivity) _
    positivity

theorem summable_stage_norms (s w : ℂ) :
    Summable (fun n : ℕ => ∫ y, ‖stageTerm s w n y‖) := by
  set C := ∫ y, (Set.Ioi 1).indicator (halfProfile w) y
  set k := Nat.ceil |s.re|
  have hbound : ∀ n : ℕ, (∫ y, ‖stageTerm s w n y‖)
      ≤ (((n + 1 : ℕ) : ℝ)) ^ k * Real.exp (-1 * (((n + 1 : ℕ) : ℝ))) * C := by
    intro n
    have hI : Integrable ((Set.Ioi 1).indicator (halfProfile w)) :=
      (halfProfile_integrableOn w).integrable_indicator measurableSet_Ioi
    have hle := integral_mono (stageTerm_integrable s w n).norm (hI.const_mul
      (((((n + 1 : ℕ)) : ℝ)) ^ (-s.re) * Real.exp (-(π / 2) * (((n + 1 : ℕ)) : ℝ) ^ 2)))
      (fun y => stageTerm_norm_le s w n y)
    rw [integral_const_mul] at hle
    refine hle.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun y => ?_))
    · have hm1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      apply mul_le_mul
      · calc ((((n + 1 : ℕ)) : ℝ)) ^ (-s.re) ≤ ((((n + 1 : ℕ)) : ℝ)) ^ ((k : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hm1
                (by have := neg_le_abs s.re; have := Nat.le_ceil |s.re|; linarith)
          _ = _ := Real.rpow_natCast _ _
      · apply Real.exp_le_exp.mpr
        have := Real.pi_gt_three
        nlinarith
      · exact (Real.exp_pos _).le
      · positivity
    · apply Set.indicator_nonneg; intro x hx
      unfold halfProfile
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt (lt_trans one_pos hx)) _) (Real.exp_pos _).le
  refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun y => norm_nonneg _) hbound ?_
  refine Summable.mul_right C ?_
  have h := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul k one_pos)
  refine h.congr fun n => ?_
  push_cast; ring_nf

/-! ## §3 — the swap -/

theorem stage_sum_pointwise (s w : ℂ) (y : ℝ) :
    ∑' n : ℕ, stageTerm s w n y = heatReading w y * sizeStage s y := by
  unfold sizeStage stageTerm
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

theorem sizeStage_below_one (s : ℂ) {y : ℝ} (hy : y ≤ 1) : sizeStage s y = 0 := by
  unfold sizeStage
  refine Finset.sum_eq_zero fun n _ => ?_
  have : (1 : ℝ) ≤ ((((n + 1 : ℕ)) : ℝ)) ^ 2 := by
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith
  rw [if_neg (by linarith)]

/-- **F — THE COVERS AGAINST THEIR TAILS AVERAGE THE SIZE-TRUNCATED STAGES.** -/
theorem covers_against_tails_average_the_stages (s w : ℂ) :
    HasSum (fun n : ℕ => (((n + 1 : ℕ)) : ℂ) ^ (-s) * tail w ((((n + 1 : ℕ)) : ℝ) ^ 2))
      (∫ y in Set.Ioi (1 : ℝ), heatReading w y * sizeStage s y) := by
  have h := hasSum_integral_of_summable_integral_norm (fun n => stageTerm_integrable s w n)
    (summable_stage_norms s w)
  have hterm : ∀ n : ℕ, (∫ y, stageTerm s w n y)
      = (((n + 1 : ℕ)) : ℂ) ^ (-s) * tail w ((((n + 1 : ℕ)) : ℝ) ^ 2) := by
    intro n
    unfold stageTerm tail
    have hc : (∫ y, (((n + 1 : ℕ)) : ℂ) ^ (-s) *
        (Set.Ioi ((((n + 1 : ℕ)) : ℝ) ^ 2)).indicator (heatReading w) y)
        = (((n + 1 : ℕ)) : ℂ) ^ (-s) *
          ∫ y, (Set.Ioi ((((n + 1 : ℕ)) : ℝ) ^ 2)).indicator (heatReading w) y :=
      integral_const_mul _ _
    rw [hc, integral_indicator measurableSet_Ioi]
    rfl
  have hlim : (∫ y, ∑' n : ℕ, stageTerm s w n y)
      = ∫ y in Set.Ioi (1 : ℝ), heatReading w y * sizeStage s y := by
    simp_rw [stage_sum_pointwise]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy
    rw [sizeStage_below_one s (not_lt.mp hy), mul_zero]
  rw [← hlim]
  exact h.congr_fun fun n => (hterm n).symm

/-! ## §4 — the node equation as the two ends' averages -/

/-- **F — THE NODE EQUATION AS THE TWO ENDS' AVERAGES OF THE SIZE-TRUNCATED STAGES.** -/
theorem the_node_equation_as_averaged_truncations (s : ℂ) :
    completedRiemannZeta s =
      (∫ y in Set.Ioi (1 : ℝ), heatReading (s / 2) y * sizeStage s y)
        + (∫ y in Set.Ioi (1 : ℝ), heatReading ((1 - s) / 2) y * sizeStage (1 - s) y)
        - 1 / s - 1 / (1 - s) := by
  rw [the_node_equation_per_cover]
  have h1 := covers_against_tails_average_the_stages s (s / 2)
  have h2 := covers_against_tails_average_the_stages (1 - s) ((1 - s) / 2)
  rw [(h1.add h2).tsum_eq]

/-! ## Axiom footprint -/

#print axioms heatReading_norm_le
#print axioms halfProfile_integrableOn
#print axioms heatReading_integrableOn
#print axioms stageTerm_integrable
#print axioms stageTerm_norm_le
#print axioms summable_stage_norms
#print axioms stage_sum_pointwise
#print axioms sizeStage_below_one
#print axioms covers_against_tails_average_the_stages
#print axioms the_node_equation_as_averaged_truncations

end RET.Convergence.TheFoldAveragesTheTruncations
