/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheFoldAtTheJointNode — the exchange law folds the scale at the joint node `x = 1`, so the spectral
  pole's reading is the sink half's heat trace read by both ends at once

## The sink half

On the sink side `x > 1` the heat trace less its bedrock winding is `θ(x) − 1 = 2 ω(x)`, where

  > `ω(x) := (heatTrace x − 1) / 2 = ∑_{n ≥ 1} e^{−π n² x}` (`omega_hasSum`)

is the sink half's heat trace: the windings `n` and `−n` taken together. It is positive
(`omega_pos`).

## The fold

The exchange law `heatTrace (1/x) = x^{½} · heatTrace x` carries the source half `0 < x < 1` onto the sink
half: `endsRemoved x = sinkHalf x + x^{−½} · sinkHalf (1/x)` for `x > 0` (`endsRemoved_folds`). Read at the
spectral pole, the source half becomes the sink half read at the exchanged exponent
(`mellin_endsRemoved_folds`), and

  > `completedRiemannZeta₀ s = ∫_{x > 1} ω(x) · (x^{s/2 − 1} + x^{(1−s)/2 − 1}) dx` (`the_fold`)

  > `completedRiemannZeta s = ∫_{x > 1} ω(x) · (x^{s/2 − 1} + x^{(1−s)/2 − 1}) dx − 1/s − 1/(1−s)`
  > (`the_fold_completed`)

for every `s ∈ ℂ`. The factor `x^{s/2}` is the source end's reading and `x^{(1−s)/2}` the sink end's; both
act on the one positive weight `ω`, over the sink half alone.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheLoopsHeatTraceIsTheCompletedZeta
import Mathlib

namespace RET.Convergence.TheFoldAtTheJointNode

open Complex Real HurwitzZeta MeasureTheory
open RET.Convergence.TheLoopsHeatTraceIsTheCompletedZeta
  (heatTrace heatTrace_eq_evenKernel the_exchange_law endsRemoved endsRemoved_eq_f_modif)

/-! ## §1 — the sink half -/

/-- The **sink half's heat trace**: the windings `±n`, `n ≥ 1`, taken together. -/
noncomputable def omega (x : ℝ) : ℝ := (heatTrace x - 1) / 2

/-- **F — `ω` is the sum over the windings `n ≥ 1`.** -/
theorem omega_hasSum {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => Real.exp (-π * ((n : ℝ) + 1) ^ 2 * x)) (omega x) := by
  have h := hasSum_nat_cosKernel₀ 0 hx
  simp only [QuotientAddGroup.mk_zero, mul_zero, zero_mul, Real.cos_zero, mul_one] at h
  rw [← evenKernel_eq_cosKernel_of_zero] at h
  have h2 := h.div_const 2
  unfold omega
  rw [← heatTrace_eq_evenKernel hx] at h2
  refine h2.congr_fun fun n => ?_
  ring

/-- **F — `ω` is positive.** -/
theorem omega_pos {x : ℝ} (hx : 0 < x) : 0 < omega x := by
  have h := le_hasSum (omega_hasSum hx) 0 (fun j _ => (Real.exp_pos _).le)
  exact lt_of_lt_of_le (Real.exp_pos _) h

/-- The **sink half** of the ends-removed trace: `θ(x) − 1` on `x > 1`. -/
noncomputable def sinkHalf (x : ℝ) : ℂ :=
  (Set.Ioi 1).indicator (fun x : ℝ => ((heatTrace x : ℝ) : ℂ) - 1) x

/-- The **source half**: `θ(x) − x^{−½}` on `0 < x < 1`. -/
noncomputable def sourceHalf (x : ℝ) : ℂ :=
  (Set.Ioo 0 1).indicator
    (fun x : ℝ => ((heatTrace x : ℝ) : ℂ) - ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) x

theorem endsRemoved_eq_halves : endsRemoved = fun x => sinkHalf x + sourceHalf x := rfl

/-! ## §2 — the exchange law folds the source half onto the sink half -/

/-- **F — THE FOLD, POINTWISE.** For `x > 0` the source half is the sink half at `1/x`, weighted by
`x^{−½}`. -/
theorem sourceHalf_folds {x : ℝ} (hx : 0 < x) :
    sourceHalf x = (x : ℂ) ^ (-(1 / 2 : ℂ)) • sinkHalf x⁻¹ := by
  unfold sourceHalf sinkHalf
  have hcp : (x : ℂ) ^ (-(1 / 2 : ℂ)) = ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hx.le]; push_cast; ring_nf
  rw [hcp, smul_eq_mul]
  rcases lt_trichotomy x 1 with h | h | h
  · have h1 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx, h⟩
    have h2 : x⁻¹ ∈ Set.Ioi (1 : ℝ) := by
      show 1 < x⁻¹; rw [lt_inv_comm₀ one_pos hx, inv_one]; exact h
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    have hfe := the_exchange_law hx
    rw [one_div] at hfe
    rw [hfe]
    have hsq : x ^ (-(1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hx]; norm_num
    have hc : ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, hsq, Complex.ofReal_one]
    push_cast
    linear_combination (-((heatTrace x : ℝ) : ℂ)) * hc
  · subst h
    have h1 : (1 : ℝ) ∉ Set.Ioo (0 : ℝ) 1 := fun hm => lt_irrefl _ hm.2
    have h2 : (1 : ℝ)⁻¹ ∉ Set.Ioi (1 : ℝ) := by rw [inv_one]; exact lt_irrefl (1 : ℝ)
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, mul_zero]
  · have h1 : x ∉ Set.Ioo (0 : ℝ) 1 := fun hm => absurd hm.2 (not_lt.mpr h.le)
    have h2 : x⁻¹ ∉ Set.Ioi (1 : ℝ) := by
      show ¬ 1 < x⁻¹; rw [lt_inv_comm₀ one_pos hx, inv_one]; exact not_lt.mpr h.le
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, mul_zero]

/-! ## §3 — convergence of the two halves at the spectral pole -/

theorem endsRemoved_mellinConvergent (z : ℂ) : MellinConvergent endsRemoved z := by
  rw [← endsRemoved_eq_f_modif]
  exact ((hurwitzEvenFEPair 0).toStrongFEPair.hasMellin z).1

theorem sinkHalf_mellinConvergent (z : ℂ) : MellinConvergent sinkHalf z := by
  have hc := endsRemoved_mellinConvergent z
  unfold MellinConvergent at hc ⊢
  have hi := hc.indicator (measurableSet_Ioi : MeasurableSet (Set.Ioi (1 : ℝ)))
  refine hi.congr_fun (fun t ht => ?_) measurableSet_Ioi
  by_cases h1 : t ∈ Set.Ioi (1 : ℝ)
  · rw [Set.indicator_of_mem h1]
    have h2 : t ∉ Set.Ioo (0 : ℝ) 1 := fun hm => absurd hm.2 (not_lt.mpr (le_of_lt h1))
    rw [endsRemoved_eq_halves]
    simp only [sourceHalf, Set.indicator_of_notMem h2, add_zero]
  · rw [Set.indicator_of_notMem h1]
    simp only [sinkHalf, Set.indicator_of_notMem h1, smul_zero]

theorem sourceHalf_mellinConvergent (z : ℂ) : MellinConvergent sourceHalf z := by
  have h := (endsRemoved_mellinConvergent z).sub (sinkHalf_mellinConvergent z)
  unfold MellinConvergent at h ⊢
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  rw [endsRemoved_eq_halves]
  simp only [Pi.sub_apply, smul_add, add_sub_cancel_left]

/-! ## §4 — the fold at the spectral pole -/

/-- **F — at the spectral pole the source half is the sink half at the exchanged exponent.** -/
theorem mellin_sourceHalf (z : ℂ) : mellin sourceHalf z = mellin sinkHalf (1 / 2 - z) := by
  have h1 : mellin sourceHalf z = mellin (fun t : ℝ => (t : ℂ) ^ (-(1 / 2 : ℂ)) • sinkHalf t⁻¹) z :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => by
      simp only
      rw [sourceHalf_folds ht]
  rw [h1, mellin_cpow_smul, mellin_comp_inv]
  congr 1
  ring

/-- **F — the Mellin transform of the whole splits into the two halves.** -/
theorem mellin_endsRemoved_folds (z : ℂ) :
    mellin endsRemoved z = mellin sinkHalf z + mellin sinkHalf (1 / 2 - z) := by
  rw [← mellin_sourceHalf]
  unfold mellin
  rw [← integral_add (sinkHalf_mellinConvergent z) (sourceHalf_mellinConvergent z)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [endsRemoved_eq_halves]
  simp only [smul_add]

/-- The sink half's Mellin transform, as an integral over `x > 1`. -/
theorem mellin_sinkHalf (w : ℂ) :
    mellin sinkHalf w = ∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (w - 1) * (2 * (omega x : ℂ)) := by
  unfold mellin sinkHalf
  have h : (fun t : ℝ => (t : ℂ) ^ (w - 1) •
      (Set.Ioi 1).indicator (fun x : ℝ => ((heatTrace x : ℝ) : ℂ) - 1) t)
      = (Set.Ioi 1).indicator (fun t : ℝ => (t : ℂ) ^ (w - 1) * (2 * (omega t : ℂ))) := by
    funext t
    by_cases ht : t ∈ Set.Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul]
      unfold omega; push_cast; ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]
  rw [h, setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right zero_le_one]

theorem sinkHalf_integrableOn (w : ℂ) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (w - 1) * (2 * (omega x : ℂ))) (Set.Ioi 1) := by
  have h := (sinkHalf_mellinConvergent w).mono_set (Set.Ioi_subset_Ioi zero_le_one)
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp only [sinkHalf, Set.indicator_of_mem ht, smul_eq_mul]
  unfold omega; push_cast; ring

/-- **F — THE FOLD.** `completedRiemannZeta₀ s` is the sink half's heat trace read by both ends at once. -/
theorem the_fold (s : ℂ) :
    completedRiemannZeta₀ s =
      ∫ x in Set.Ioi (1 : ℝ), (omega x : ℂ) * ((x : ℂ) ^ (s / 2 - 1) + (x : ℂ) ^ ((1 - s) / 2 - 1)) := by
  unfold completedRiemannZeta₀ completedHurwitzZetaEven₀ WeakFEPair.Λ₀
  rw [endsRemoved_eq_f_modif, mellin_endsRemoved_folds, mellin_sinkHalf, mellin_sinkHalf,
    show (1 / 2 - s / 2 : ℂ) = (1 - s) / 2 by ring,
    ← integral_add (sinkHalf_integrableOn _) (sinkHalf_integrableOn _)]
  refine (integral_div _ _).symm.trans ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  ring

/-- **F — THE FOLD, COMPLETED.** -/
theorem the_fold_completed (s : ℂ) :
    completedRiemannZeta s =
      (∫ x in Set.Ioi (1 : ℝ), (omega x : ℂ) * ((x : ℂ) ^ (s / 2 - 1) + (x : ℂ) ^ ((1 - s) / 2 - 1)))
        - 1 / s - 1 / (1 - s) := by
  rw [completedRiemannZeta_eq, the_fold]

/-! ## Axiom footprint -/

#print axioms omega_hasSum
#print axioms omega_pos
#print axioms sourceHalf_folds
#print axioms mellin_sourceHalf
#print axioms mellin_endsRemoved_folds
#print axioms mellin_sinkHalf
#print axioms the_fold
#print axioms the_fold_completed

end RET.Convergence.TheFoldAtTheJointNode
