/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheFoldWeightsArePhaseReadingsOfPositivePairMeasures — halving the height of the forced reading is
  doubling the depth of its kernel; each fold-depth weight is the phase reading of a nonnegative density
  on the pairs' separations; and at depth `0` that density is the kernel composed with its reversal,
  whose phase reading is the reading's norm

## §1 — halving the height is doubling the depth

`heatFamily 0 (z/2)` is the cosine transform of `w ↦ 2 · K(2w)` at `z`
(`halving_the_height_is_doubling_the_depth`): the separation `z · v` is read either at half the height or
on the kernel at twice the depth.

## §2 — the fold weights as phase readings of a nonnegative density

`pairDensity n u v := K u · K v · (u + v)^(2n)/(2n)!` is nonnegative, since `K < 0` everywhere
(`pairDensity_nonneg`). `separationDensity n b := ∫ u, pairDensity n u (u − b)` is nonnegative
(`separationDensity_nonneg`), and

  > `foldWeight n t = ∫ b, separationDensity n b · cos(t b)` (`foldWeight_eq_phaseReading`).

## §3 — depth `0`

`separationDensity 0 b = ∫ u, K u · K (u − b)`: the kernel composed with its reversal; its phase reading
is `‖Ξ t‖²` (`foldWeight_zero_is_the_kernels_norm`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheLeadingFoldIsASquareAndTheBedrockFibreCarries
import RET.Convergence.TheHeatFlowIsTheIteratedBridge
import Mathlib

namespace RET.Convergence.TheFoldWeightsArePhaseReadingsOfPositivePairMeasures

open Complex MeasureTheory Filter
open RET.Convergence.TheEndsClearedWeldKernel (endsClearedKernel endsClearedKernel_even)
open RET.Convergence.TheHeatFamilyOfTheTotal (heatFamily endsClearedKernel_continuous)
open RET.Convergence.TheHeatFamilyIsAProduct (cosTransform heatProfileFn)
open RET.Convergence.TheFibreMagnitudeIsTheBridgeAtTheMediator (foldWeight foldWeight_zero
  kernel_weight_integrable)
open RET.Convergence.TheLeadingFoldIsASquareAndTheBedrockFibreCarries (endsClearedKernel_neg)

/-! ## §1 — halving the height is doubling the depth -/

/-- **F — HALVING THE HEIGHT IS DOUBLING THE DEPTH.** -/
theorem halving_the_height_is_doubling_the_depth (z : ℂ) :
    heatFamily 0 (z / 2) = cosTransform (fun w => 2 * heatProfileFn 0 (2 * w)) z := by
  set g : ℝ → ℂ := fun v => ((heatProfileFn 0 v : ℝ) : ℂ) * Complex.cos (z / 2 * v)
  have h := Measure.integral_comp_mul_left g 2
  have hlhs : heatFamily 0 (z / 2) = ∫ v : ℝ, g v := rfl
  have hrhs : cosTransform (fun w => 2 * heatProfileFn 0 (2 * w)) z = 2 * ∫ x : ℝ, g (2 * x) := by
    unfold cosTransform
    refine Eq.trans ?_ (integral_const_mul (2 : ℂ) _)
    congr 1; funext w
    simp only [g]
    push_cast
    ring_nf
  rw [hlhs, hrhs, h, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  show ∫ v : ℝ, g v = 2 * (((2 : ℝ)⁻¹ : ℝ) • ∫ y : ℝ, g y)
  rw [Complex.real_smul]
  push_cast
  ring

/-! ## §2 — the fold weights as phase readings of a nonnegative density -/

/-- The density of the pair `(u, v)` at fold depth `n`. -/
noncomputable def pairDensity (n : ℕ) (u v : ℝ) : ℝ :=
  endsClearedKernel u * endsClearedKernel v * ((u + v) ^ (2 * n) / ((2 * n).factorial : ℝ))

/-- **F — the pair density is nonnegative.** -/
theorem pairDensity_nonneg (n : ℕ) (u v : ℝ) : 0 ≤ pairDensity n u v := by
  unfold pairDensity
  refine mul_nonneg (mul_pos_of_neg_of_neg (endsClearedKernel_neg u) (endsClearedKernel_neg v)).le
    (div_nonneg ((even_two_mul n).pow_nonneg _) (Nat.cast_nonneg _))

/-- The density on the pairs' separations `b = u − v` at fold depth `n`. -/
noncomputable def separationDensity (n : ℕ) (b : ℝ) : ℝ := ∫ u : ℝ, pairDensity n u (u - b)

/-- **F — the separation density is nonnegative.** -/
theorem separationDensity_nonneg (n : ℕ) (b : ℝ) : 0 ≤ separationDensity n b :=
  integral_nonneg fun u => pairDensity_nonneg n u (u - b)

/-- The exponential weight of the kernel. -/
noncomputable def kernelWeight (v : ℝ) : ℝ := Real.exp (1 * |v|) * |endsClearedKernel v|

theorem kernelWeight_integrable : Integrable kernelWeight := kernel_weight_integrable 1

/-- The integrand on the pairs, in the coordinates (pair's first member, separation). -/
theorem pair_integrable (n : ℕ) (t : ℝ) :
    Integrable (fun p : ℝ × ℝ => pairDensity n p.1 (p.1 - p.2) * Real.cos (t * p.2))
      (volume.prod volume) := by
  have hconv := (kernelWeight_integrable).convolution_integrand
    (ContinuousLinearMap.mul ℝ ℝ) kernelWeight_integrable (μ := volume) (ν := volume)
  have hsw := hconv.swap
  refine hsw.mono' (Continuous.aestronglyMeasurable (by
    unfold pairDensity; have := endsClearedKernel_continuous; fun_prop)) (Eventually.of_forall ?_)
  rintro ⟨u, b⟩
  simp only [Function.comp, Prod.swap, ContinuousLinearMap.mul_apply']
  have heven : endsClearedKernel (u - b) = endsClearedKernel (b - u) := by
    rw [show u - b = -(b - u) by ring, endsClearedKernel_even]
  unfold pairDensity kernelWeight
  rw [heven, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    show u + (u - b) = 2 * u - b by ring]
  have hcos : |Real.cos (t * b)| ≤ 1 := Real.abs_cos_le_one _
  have hpow : |(2 * u - b) ^ (2 * n) / ((2 * n).factorial : ℝ)| ≤ Real.exp |u| * Real.exp |b - u| := by
    rw [abs_div, Nat.abs_cast, abs_pow, ← Real.exp_add]
    refine (Real.pow_div_factorial_le_exp _ (abs_nonneg _) _).trans (Real.exp_le_exp.mpr ?_)
    calc |2 * u - b| = |u - (b - u)| := by ring_nf
      _ ≤ |u| + |b - u| := abs_sub _ _
  have h1 := abs_nonneg (endsClearedKernel u)
  have h2 := abs_nonneg (endsClearedKernel (b - u))
  calc |endsClearedKernel u| * |endsClearedKernel (b - u)| *
        |(2 * u - b) ^ (2 * n) / ((2 * n).factorial : ℝ)| * |Real.cos (t * b)|
      ≤ |endsClearedKernel u| * |endsClearedKernel (b - u)| *
        (Real.exp |u| * Real.exp |b - u|) * 1 := by gcongr
    _ = Real.exp (1 * |u|) * |endsClearedKernel u| *
        (Real.exp (1 * |b - u|) * |endsClearedKernel (b - u)|) := by ring_nf

/-- **F — THE FOLD WEIGHT IS THE PHASE READING OF THE SEPARATION DENSITY.** -/
theorem foldWeight_eq_phaseReading (n : ℕ) (t : ℝ) :
    foldWeight n t = ∫ b : ℝ, separationDensity n b * Real.cos (t * b) := by
  have hinner : ∀ u : ℝ, (∫ v : ℝ, endsClearedKernel u * endsClearedKernel v *
      Real.cos (t * (u - v)) * ((u + v) ^ (2 * n) / ((2 * n).factorial : ℝ))) =
      ∫ b : ℝ, pairDensity n u (u - b) * Real.cos (t * b) := by
    intro u
    rw [← integral_sub_left_eq_self _ volume u]
    congr 1; funext b
    unfold pairDensity
    rw [show u - (u - b) = b by ring]
    ring
  unfold foldWeight
  simp_rw [hinner]
  rw [integral_integral_swap (pair_integrable n t)]
  congr 1; funext b
  rw [integral_mul_const]
  rfl

/-! ## §3 — depth `0` -/

/-- **F — at depth `0` the separation density is the kernel composed with its reversal, and its phase
reading is the reading's norm.** -/
theorem foldWeight_zero_is_the_kernels_norm :
    (∀ b : ℝ, separationDensity 0 b = ∫ u : ℝ, endsClearedKernel u * endsClearedKernel (u - b)) ∧
    (∀ t : ℝ, ∫ b : ℝ, separationDensity 0 b * Real.cos (t * b) = ‖heatFamily 0 (t : ℂ)‖ ^ 2) := by
  refine ⟨fun b => ?_, fun t => ?_⟩
  · unfold separationDensity pairDensity
    simp
  · rw [← foldWeight_eq_phaseReading, foldWeight_zero]

/-! ## §4 — capstone -/

/-- **Capstone.** Halving the height is doubling the depth; each fold-depth weight is the phase reading
of a nonnegative density on the pairs' separations; at depth `0` that density is the kernel composed
with its reversal, and its phase reading is `‖Ξ t‖²`. -/
theorem the_fold_weights_are_phase_readings_of_positive_pair_measures :
    (∀ z : ℂ, heatFamily 0 (z / 2) = cosTransform (fun w => 2 * heatProfileFn 0 (2 * w)) z) ∧
    (∀ (n : ℕ) (u v : ℝ), 0 ≤ pairDensity n u v) ∧
    (∀ (n : ℕ) (b : ℝ), 0 ≤ separationDensity n b) ∧
    (∀ (n : ℕ) (t : ℝ), foldWeight n t = ∫ b : ℝ, separationDensity n b * Real.cos (t * b)) ∧
    (∀ b : ℝ, separationDensity 0 b = ∫ u : ℝ, endsClearedKernel u * endsClearedKernel (u - b)) ∧
    (∀ t : ℝ, ∫ b : ℝ, separationDensity 0 b * Real.cos (t * b) = ‖heatFamily 0 (t : ℂ)‖ ^ 2) :=
  ⟨halving_the_height_is_doubling_the_depth, pairDensity_nonneg, separationDensity_nonneg,
    foldWeight_eq_phaseReading, foldWeight_zero_is_the_kernels_norm.1,
    foldWeight_zero_is_the_kernels_norm.2⟩

/-! ## Axiom footprint -/

#print axioms halving_the_height_is_doubling_the_depth
#print axioms pairDensity_nonneg
#print axioms separationDensity_nonneg
#print axioms foldWeight_eq_phaseReading
#print axioms foldWeight_zero_is_the_kernels_norm
#print axioms the_fold_weights_are_phase_readings_of_positive_pair_measures

end RET.Convergence.TheFoldWeightsArePhaseReadingsOfPositivePairMeasures
