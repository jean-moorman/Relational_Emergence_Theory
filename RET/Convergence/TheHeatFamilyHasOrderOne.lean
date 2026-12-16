/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheHeatFamilyHasOrderOne — the heat family has order at most one: the cosine transform of a
  profile with the kernel's decay, and so every member of the heat family, grows at most like
  `e^{B |z| log(|z| + 2)}`

## §1 — the exponent

For `y, s ≥ 0`, half of `e^{2s}/4` absorbs `(a + 1) s² + b s` up to `K₀ = b²/2 + 3(|a| + 3/2)²`
(`quadratic_absorbed`, from `exp_two_mul_ge`), and the other half absorbs `y s` up to
`6 y log(y + 2)` (`linear_absorbed`), so

  > `a s² + b s + y s − e^{2s}/4 ≤ K₀ + 6 y log(y + 2) − s²` (`exponent_split`).

## §2 — the growth of a cosine transform

If `|f v| ≤ C e^{a v² + b|v| − e^{2|v|}/4}` for all `v`, then, with `‖cos(z v)‖ ≤ e^{|Im z| |v|}` and
the Gaussian integral,

  > `‖∫ f v · cos(z v)‖ ≤ |C| e^{K₀} √π · e^{6 |Im z| log(|Im z| + 2)}` (`cosTransform_bound`),

hence `∃ A B, ‖∫ f v · cos(z v)‖ ≤ A e^{B |Im z| log(|Im z| + 2)}` (`cosTransform_growth`).

## §3 — the heat family

`e^{t v²} · endsClearedKernel v` has that decay with `C = decayConst`, `a = t`, `b = 0`
(`heatProfile_decay`, from `kernel_decay`), and `|Im z| ≤ ‖z‖`, so

  > `∃ A B, ‖heatFamily t z‖ ≤ A e^{B ‖z‖ log(‖z‖ + 2)}` (`heatFamily_growth`).

The capstone `the_heat_family_has_order_at_most_one` is the conjunction of `cosTransform_growth` and
`heatFamily_growth`.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheHeatFamilyOfTheTotal
import Mathlib

namespace RET.Convergence.TheHeatFamilyHasOrderOne

open Complex MeasureTheory Filter Topology Set
open RET.Convergence.TheEndsClearedWeldKernel (endsClearedKernel)
open RET.Convergence.TheHeatFamilyOfTheTotal

/-! ## §1 — the exponent -/

/-- Half of `e^{2s}/4` absorbs every quadratic-plus-linear term. -/
theorem quadratic_absorbed (a b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (a + 1) * s ^ 2 + b * s - Real.exp (2 * s) / 8 ≤ b ^ 2 / 2 + 3 * (|a| + 3 / 2) ^ 2 := by
  have hE := exp_two_mul_ge hs
  have h1 : (a + 3 / 2) * s ^ 2 ≤ (|a| + 3 / 2) * s ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self a]) (sq_nonneg s)
  have h2 : b * s ≤ (b ^ 2 + s ^ 2) / 2 := by nlinarith [sq_nonneg (b - s)]
  have h3 : (|a| + 3 / 2) * s ^ 2 ≤ s ^ 4 / 12 + 3 * (|a| + 3 / 2) ^ 2 := by
    nlinarith [sq_nonneg (s ^ 2 - 6 * (|a| + 3 / 2))]
  nlinarith

/-- The other half absorbs `y s` up to `6 y log (y + 2)`. -/
theorem linear_absorbed {y s : ℝ} (hy : 0 ≤ y) (hs : 0 ≤ s) :
    y * s - Real.exp (2 * s) / 8 ≤ 6 * y * Real.log (y + 2) := by
  have hL2 : Real.log 2 ≤ Real.log (y + 2) := Real.log_le_log (by norm_num) (by linarith)
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hE0 : 0 ≤ Real.exp (2 * s) := (Real.exp_pos _).le
  rcases le_or_gt s (Real.log (y + 2) + 3) with h | h
  · have : y * s ≤ y * (Real.log (y + 2) + 3) := mul_le_mul_of_nonneg_left h hy
    nlinarith
  · -- `e^s > (y + 2) e³ ≥ 8 (y + 2)` and `e^s ≥ s`
    have he1 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have he3 : 8 ≤ Real.exp 3 := by
      have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) he1 3
      norm_num at this; linarith
    have hes : (y + 2) * Real.exp 3 < Real.exp s := by
      rw [← Real.exp_log (by linarith : (0 : ℝ) < y + 2), ← Real.exp_add]
      exact Real.exp_lt_exp.mpr h
    have hss : s ≤ Real.exp s := by have := Real.add_one_le_exp s; linarith
    have h2s : Real.exp (2 * s) = Real.exp s * Real.exp s := by rw [← Real.exp_add]; ring_nf
    have hlogpos : 0 ≤ Real.log (y + 2) := by linarith
    have : 8 * y * s ≤ Real.exp (2 * s) := by
      rw [h2s]
      have hA : 8 * y ≤ Real.exp s := by nlinarith
      calc 8 * y * s ≤ Real.exp s * s := mul_le_mul_of_nonneg_right hA hs
        _ ≤ Real.exp s * Real.exp s := mul_le_mul_of_nonneg_left hss (Real.exp_pos _).le
    nlinarith [mul_nonneg hy hlogpos]

/-- **The exponent of the weighted cosine integrand is at most `K₀ + 6 y log(y+2) − s²`.** -/
theorem exponent_split (a b : ℝ) {y s : ℝ} (hy : 0 ≤ y) (hs : 0 ≤ s) :
    a * s ^ 2 + b * s + y * s - Real.exp (2 * s) / 4
      ≤ (b ^ 2 / 2 + 3 * (|a| + 3 / 2) ^ 2) + 6 * y * Real.log (y + 2) - s ^ 2 := by
  have h1 := quadratic_absorbed a b hs
  have h2 := linear_absorbed hy hs
  nlinarith

/-! ## §2 — the growth of a cosine transform -/

/-- The explicit form: constant `|C| · e^{K₀} · √π`, rate `6`. -/
theorem cosTransform_bound {f : ℝ → ℝ} {C a b : ℝ}
    (hdecay : ∀ v, |f v| ≤ C * Real.exp (a * v ^ 2 + b * |v| - Real.exp (2 * |v|) / 4)) (z : ℂ) :
    ‖∫ v : ℝ, (f v : ℂ) * Complex.cos (z * v)‖
      ≤ |C| * Real.exp (b ^ 2 / 2 + 3 * (|a| + 3 / 2) ^ 2) * Real.sqrt Real.pi *
          Real.exp (6 * |z.im| * Real.log (|z.im| + 2)) := by
  set y := |z.im|
  set K₀ := b ^ 2 / 2 + 3 * (|a| + 3 / 2) ^ 2
  set g : ℝ → ℝ := fun v =>
    |C| * Real.exp (K₀ + 6 * y * Real.log (y + 2)) * Real.exp (-1 * v ^ 2)
  have hg : Integrable g := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul _
  have hbound : ∀ v, ‖(f v : ℂ) * Complex.cos (z * v)‖ ≤ g v := by
    intro v
    have hcos : ‖Complex.cos (z * v)‖ ≤ Real.exp (y * |v|) := by
      have := norm_cos_le (z * v)
      rwa [im_mul_ofReal_abs] at this
    have hfv : |f v| ≤ |C| * Real.exp (a * v ^ 2 + b * |v| - Real.exp (2 * |v|) / 4) :=
      (hdecay v).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    have hex := exponent_split a b (abs_nonneg z.im) (abs_nonneg v)
    rw [sq_abs] at hex
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |f v| * ‖Complex.cos (z * v)‖
        ≤ (|C| * Real.exp (a * v ^ 2 + b * |v| - Real.exp (2 * |v|) / 4)) *
            Real.exp (y * |v|) := mul_le_mul hfv hcos (norm_nonneg _) (by positivity)
      _ = |C| * Real.exp (a * v ^ 2 + b * |v| + y * |v| - Real.exp (2 * |v|) / 4) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ |C| * Real.exp (K₀ + 6 * y * Real.log (y + 2) - v ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) (abs_nonneg _)
      _ = g v := by
          simp only [g]; rw [mul_assoc |C|, ← Real.exp_add]; ring_nf
  calc ‖∫ v : ℝ, (f v : ℂ) * Complex.cos (z * v)‖ ≤ ∫ v, g v :=
        norm_integral_le_of_norm_le hg (Eventually.of_forall hbound)
    _ = |C| * Real.exp (K₀ + 6 * y * Real.log (y + 2)) * Real.sqrt Real.pi := by
        simp only [g]
        rw [integral_const_mul, integral_gaussian]
        norm_num
    _ = |C| * Real.exp K₀ * Real.sqrt Real.pi * Real.exp (6 * y * Real.log (y + 2)) := by
        rw [Real.exp_add]; ring

/-- **A — the cosine transform of a profile with the kernel's decay grows at most like
`e^{B |Im z| log(|Im z| + 2)}`.** -/
theorem cosTransform_growth {f : ℝ → ℝ} {C a b : ℝ}
    (hdecay : ∀ v, |f v| ≤ C * Real.exp (a * v ^ 2 + b * |v| - Real.exp (2 * |v|) / 4)) :
    ∃ A B : ℝ, ∀ z : ℂ,
      ‖∫ v : ℝ, (f v : ℂ) * Complex.cos (z * v)‖
        ≤ A * Real.exp (B * |z.im| * Real.log (|z.im| + 2)) :=
  ⟨_, 6, cosTransform_bound hdecay⟩

/-! ## §3 — the heat family -/

/-- The decay of the heat profile `e^{t v²} · endsClearedKernel v`, in the form of
`cosTransform_bound` with `C = decayConst`, `a = t`, `b = 0`. -/
theorem heatProfile_decay (t v : ℝ) :
    |Real.exp (t * v ^ 2) * endsClearedKernel v|
      ≤ decayConst * Real.exp (t * v ^ 2 + 0 * |v| - Real.exp (2 * |v|) / 4) := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (t * v ^ 2) * |endsClearedKernel v|
      ≤ Real.exp (t * v ^ 2) * (decayConst * Real.exp (-(Real.exp (2 * |v|) / 4))) :=
        mul_le_mul_of_nonneg_left (kernel_decay v) (Real.exp_pos _).le
    _ = decayConst * Real.exp (t * v ^ 2 + 0 * |v| - Real.exp (2 * |v|) / 4) := by
        rw [mul_left_comm, ← Real.exp_add]; ring_nf

/-- **A — the heat family has order at most one**: `‖heatFamily t z‖ ≤ A e^{B ‖z‖ log(‖z‖ + 2)}`. -/
theorem heatFamily_growth (t : ℝ) :
    ∃ A B : ℝ, ∀ z : ℂ,
      ‖heatFamily t z‖ ≤ A * Real.exp (B * ‖z‖ * Real.log (‖z‖ + 2)) := by
  refine ⟨|decayConst| * Real.exp ((0 : ℝ) ^ 2 / 2 + 3 * (|t| + 3 / 2) ^ 2) * Real.sqrt Real.pi,
    6, fun z => ?_⟩
  have h := cosTransform_bound (heatProfile_decay t) z
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply Real.exp_le_exp.mpr
  have hy : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have hlog : Real.log (|z.im| + 2) ≤ Real.log (‖z‖ + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hl0 : 0 ≤ Real.log (|z.im| + 2) := Real.log_nonneg (by linarith [abs_nonneg z.im])
  have := mul_le_mul hy hlog hl0 (norm_nonneg z)
  nlinarith

/-- **Capstone — the heat family has order at most one.** Every cosine transform of a profile with
the kernel's decay grows at most like `e^{B |Im z| log(|Im z| + 2)}`, and every member of the heat
family at most like `e^{B ‖z‖ log(‖z‖ + 2)}`. -/
theorem the_heat_family_has_order_at_most_one :
    (∀ (f : ℝ → ℝ) (C a b : ℝ),
      (∀ v, |f v| ≤ C * Real.exp (a * v ^ 2 + b * |v| - Real.exp (2 * |v|) / 4)) →
      ∃ A B : ℝ, ∀ z : ℂ,
        ‖∫ v : ℝ, (f v : ℂ) * Complex.cos (z * v)‖
          ≤ A * Real.exp (B * |z.im| * Real.log (|z.im| + 2))) ∧
    ∀ t : ℝ, ∃ A B : ℝ, ∀ z : ℂ,
      ‖heatFamily t z‖ ≤ A * Real.exp (B * ‖z‖ * Real.log (‖z‖ + 2)) :=
  ⟨fun _ _ _ _ h => cosTransform_growth h, heatFamily_growth⟩

/-! ## Axiom footprint -/

#print axioms quadratic_absorbed
#print axioms linear_absorbed
#print axioms exponent_split
#print axioms cosTransform_bound
#print axioms cosTransform_growth
#print axioms heatProfile_decay
#print axioms heatFamily_growth
#print axioms the_heat_family_has_order_at_most_one

end RET.Convergence.TheHeatFamilyHasOrderOne
