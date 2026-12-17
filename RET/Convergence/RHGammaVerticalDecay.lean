/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHGammaVerticalDecay

**Closing the relocated residual of `RHGaussianMellinInversion` — Γ_ℝ vertical integrability.**

`RHGaussianMellinInversion` reduced Mellin/Perron inversion for the self-dual Gaussian to one named
analytic fact: `GammaR_verticalIntegrable σ` (`Γ_ℝ` integrable along `Re = σ`). This module discharges
it natively (route (a): a direct vertical decay bound), and so upgrades the inversion to an
**unconditional** theorem (`gaussian_mellin_inversion_unconditional`).

The bound does NOT need full complex Stirling. The load-bearing facts are elementary:

  * **`norm_Gamma_le`** — `‖Γ(s)‖ ≤ Γ(Re s)` for `Re s > 0`, straight from the integral
    representation: `‖∫₀^∞ uˢ⁻¹e⁻ᵘ du‖ ≤ ∫₀^∞ u^{Re s −1}e⁻ᵘ du = Γ(Re s)` (the oscillating factor
    `u^{i·Im s}` has modulus 1). This is the only "analytic" input, and it is one `norm_integral`
    inequality.
  * **the recurrence** `Γ_ℝ(s+2) = Γ_ℝ(s)·s/2/π` (Mathlib `Gammaℝ_add_two`), applied twice, gives
    `Γ_ℝ(s) = Γ_ℝ(s+4)·(2π)²/(s(s+2))`, so `‖Γ_ℝ(σ+it)‖ ≤ M/(σ²+t²)` (a uniform bound on the
    shifted-by-4 factor, divided by `‖s‖·‖s+2‖ ≥ σ²+t²`).
  * `t ↦ M/(σ²+t²)` is integrable (`integrable_inv_one_add_sq` rescaled), so dominated convergence
    (`Integrable.mono'`) gives the result.

Polynomial `O(1/t²)` decay is all integrability needs — the super-exponential Gaussian/Stirling decay
is not required. The "control is free for the self-dual Gaussian" intuition is realized: the only
genuine analytic content is `‖Γ(s)‖ ≤ Γ(Re s)`, the modulus-1 oscillation of the imaginary part.

## REAL vs RESIDUAL (honest grade)

REAL (0-sorry, new): `norm_Gamma_le`, `norm_Gammaℝ_le`, `norm_Gammaℝ_vertical_le` (the `O(1/t²)`
bound), `gammaR_verticalIntegrable` (closes the residual), **`gaussian_mellin_inversion_unconditional`**
(Mellin/Perron inversion for the Gaussian with NO remaining hypothesis). RESIDUAL: none for this leg —
the Mellin pillar of the explicit-formula assembly is now native and complete. Does NOT prove RH (this
is the machine, not the Weil-positivity sign).

**Status (2026-12):** this module builds analytic machinery (Γ, Mellin, Stirling, Hadamard) used on the routes to RH. RH is open. RET constructs the setting natively: the weld (`WeldTheorem`), ζ as the product over the indecomposable self-covers (`TheLoopsSelfRelationsAreThePrimes`), and the unique reading equal to `completedRiemannZeta` (`TheSpectralPoleReadingIsUnique`). the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved.
-/

import RET.Convergence.RHGaussianMellinInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHGammaVerticalDecay

open Real Complex MeasureTheory Filter
open RET.Convergence.RHGaussianMellin RET.Convergence.RHGaussianMellinInversion

/-! ## L1 — the elementary vertical bound `‖Γ(s)‖ ≤ Γ(Re s)` -/

/-- **REAL — `‖Γ(s)‖ ≤ Γ(Re s)` for `Re s > 0`.** From the integral representation: the imaginary
part contributes `u^{i Im s}` of modulus 1, so `‖∫₀^∞ uˢ⁻¹e⁻ᵘ‖ ≤ ∫₀^∞ u^{Re s −1}e⁻ᵘ = Γ(Re s)`. -/
theorem norm_Gamma_le {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs]
  simp only [Complex.GammaIntegral]
  calc ‖∫ x in Set.Ioi (0:ℝ), (↑(Real.exp (-x)) : ℂ) * (↑x : ℂ) ^ (s - 1)‖
      ≤ ∫ x in Set.Ioi (0:ℝ), ‖(↑(Real.exp (-x)) : ℂ) * (↑x : ℂ) ^ (s - 1)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x in Set.Ioi (0:ℝ), Real.exp (-x) * x ^ (s.re - 1) := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
        have hx0 : (0:ℝ) < x := hx
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.sub_re, Complex.one_re]
    _ = Real.Gamma s.re := (Real.Gamma_eq_integral hs).symm

/-! ## L1′ — the Γ_ℝ vertical bound -/

/-- **REAL — `‖Γ_ℝ(s)‖ ≤ π^{−Re s/2}·Γ(Re s/2)` for `Re s > 0`.** -/
theorem norm_Gammaℝ_le {s : ℂ} (hs : 0 < s.re) :
    ‖Gammaℝ s‖ ≤ Real.pi ^ (-s.re / 2) * Real.Gamma (s.re / 2) := by
  rw [Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have hre2 : ((-s / 2 : ℂ)).re = -s.re / 2 := by
    rw [Complex.div_re]
    simp only [Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.normSq_ofNat]
    ring
  have hsdiv_re : (s / 2).re = s.re / 2 := by
    rw [Complex.div_re]
    simp only [Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_ofNat]
    ring
  have hsdiv : (0:ℝ) < (s / 2).re := by rw [hsdiv_re]; linarith
  rw [hre2]
  have hG := norm_Gamma_le hsdiv
  rw [hsdiv_re] at hG
  exact mul_le_mul_of_nonneg_left hG (le_of_lt (Real.rpow_pos_of_pos Real.pi_pos _))

/-! ## The recurrence shift and the `O(1/t²)` vertical bound -/

/-- `Γ_ℝ(s) = Γ_ℝ(s+2)·(2π)/s` for `s ≠ 0` (solving the `Gammaℝ_add_two` recurrence). -/
theorem Gammaℝ_shift {s : ℂ} (hs : s ≠ 0) :
    Gammaℝ s = Gammaℝ (s + 2) * (2 * (π : ℂ)) / s := by
  have hpi : ((π : ℂ)) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Gammaℝ_add_two hs]
  field_simp

/-- **REAL — the `O(1/t²)` vertical decay bound.** For `σ > 0`,
`‖Γ_ℝ(σ+it)‖ ≤ (2π)²·(π^{−(σ+4)/2}·Γ((σ+4)/2)) / (σ²+t²)`. -/
theorem norm_Gammaℝ_vertical_le {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ‖Gammaℝ ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      ((2 * π) ^ 2 * (Real.pi ^ (-(σ + 4) / 2) * Real.Gamma ((σ + 4) / 2))) / (σ ^ 2 + t ^ 2) := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I with hs_def
  have hsre : s.re = σ := by
    rw [hs_def]
    simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
  have hs0 : s ≠ 0 := fun h => by simp [h] at hsre; linarith
  have hs20 : s + 2 ≠ 0 := by
    intro h
    have hr : (s + 2).re = 0 := by rw [h]; simp
    rw [Complex.add_re, hsre] at hr; simp at hr; linarith
  -- recurrence applied twice (numerator-first form, for gcongr-free assembly)
  have hrec : Gammaℝ s = (2 * (π : ℂ)) ^ 2 * Gammaℝ (s + 2 + 2) / ((s + 2) * s) := by
    have hpi : ((π : ℂ)) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [Gammaℝ_shift hs0, Gammaℝ_shift hs20]
    field_simp
  -- uniform bound on the shifted-by-4 factor
  have hre4 : (s + 2 + 2).re = σ + 4 := by
    simp only [Complex.add_re, Complex.re_ofNat, hsre]; ring
  have hub : ‖Gammaℝ (s + 2 + 2)‖ ≤ Real.pi ^ (-(σ + 4) / 2) * Real.Gamma ((σ + 4) / 2) := by
    have h := norm_Gammaℝ_le (s := s + 2 + 2) (by rw [hre4]; linarith)
    rwa [hre4] at h
  have hΓ : (0:ℝ) < Real.Gamma ((σ + 4) / 2) := Real.Gamma_pos_of_pos (by linarith)
  -- norm of the (2π)² factor
  have hnorm2pi : ‖(2 * (π : ℂ)) ^ 2‖ = (2 * π) ^ 2 := by
    rw [show (2 * (π : ℂ)) ^ 2 = (((2 * π) ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  -- ‖s‖, ‖s+2‖
  have hns : ‖s‖ = Real.sqrt (σ ^ 2 + t ^ 2) := by rw [hs_def]; exact Complex.norm_add_mul_I σ t
  have hns2 : ‖s + 2‖ = Real.sqrt ((σ + 2) ^ 2 + t ^ 2) := by
    have he : s + 2 = (↑(σ + 2) : ℂ) + (↑t : ℂ) * I := by rw [hs_def]; push_cast; ring
    rw [he]; exact Complex.norm_add_mul_I (σ + 2) t
  have hsle : ‖s‖ ≤ ‖s + 2‖ := by
    rw [hns, hns2]; apply Real.sqrt_le_sqrt; nlinarith [hσ, sq_nonneg t]
  have hns_sq : ‖s‖ ^ 2 = σ ^ 2 + t ^ 2 := by rw [hns, Real.sq_sqrt (by positivity)]
  have hpos : (0:ℝ) < σ ^ 2 + t ^ 2 := by have := pow_pos hσ 2; have := sq_nonneg t; linarith
  have hb : (0:ℝ) < ‖(s + 2) * s‖ := norm_pos_iff.mpr (mul_ne_zero hs20 hs0)
  have hden : σ ^ 2 + t ^ 2 ≤ ‖(s + 2) * s‖ := by
    rw [norm_mul]
    calc σ ^ 2 + t ^ 2 = ‖s‖ * ‖s‖ := by rw [← hns_sq]; ring
      _ ≤ ‖s + 2‖ * ‖s‖ := mul_le_mul_of_nonneg_right hsle (norm_nonneg _)
  -- assemble
  rw [hrec, norm_div, norm_mul, hnorm2pi, div_le_div_iff₀ hb hpos]
  have hGnn : (0:ℝ) ≤ Real.pi ^ (-(σ + 4) / 2) * Real.Gamma ((σ + 4) / 2) :=
    mul_nonneg (le_of_lt (Real.rpow_pos_of_pos Real.pi_pos _)) (le_of_lt hΓ)
  calc (2 * π) ^ 2 * ‖Gammaℝ (s + 2 + 2)‖ * (σ ^ 2 + t ^ 2)
      ≤ (2 * π) ^ 2 * (Real.pi ^ (-(σ + 4) / 2) * Real.Gamma ((σ + 4) / 2)) * ‖(s + 2) * s‖ := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hub (by positivity)) hden (le_of_lt hpos)
        positivity
    _ = (2 * π) ^ 2 * (Real.pi ^ (-(σ + 4) / 2) * Real.Gamma ((σ + 4) / 2)) * ‖(s + 2) * s‖ := rfl

/-! ## Integrability of the bound, and the residual closed -/

/-- `t ↦ M/(σ²+t²)` is integrable for `σ > 0`. -/
theorem integrable_const_div_sq_add {σ : ℝ} (hσ : 0 < σ) (M : ℝ) :
    Integrable (fun t : ℝ => M / (σ ^ 2 + t ^ 2)) := by
  have hσ0 : σ⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hσ)
  have h := (integrable_inv_one_add_sq).comp_mul_left' (R := σ⁻¹) hσ0
  have h2 : Integrable (fun t : ℝ => (M / σ ^ 2) * (1 + (σ⁻¹ * t) ^ 2)⁻¹) := h.const_mul _
  refine h2.congr ?_
  filter_upwards with t
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hσ)
  rw [mul_pow, inv_pow]
  field_simp

/-- **REAL — the relocated residual is closed: `Γ_ℝ` is integrable along `Re = σ` for `σ > 0`.** -/
theorem gammaR_verticalIntegrable {σ : ℝ} (hσ : 0 < σ) :
    GammaR_verticalIntegrable σ := by
  unfold GammaR_verticalIntegrable
  refine Integrable.mono'
    (g := fun t : ℝ => ((2 * π) ^ 2 * (Real.pi ^ (-(σ + 4) / 2) * Real.Gamma ((σ + 4) / 2)))
      / (σ ^ 2 + t ^ 2))
    (integrable_const_div_sq_add hσ _) ?_ ?_
  · -- AEStronglyMeasurable: t ↦ Γ_ℝ(σ + t i) is continuous
    apply Continuous.aestronglyMeasurable
    have heq : (fun t : ℝ => Gammaℝ ((σ : ℂ) + (t : ℂ) * I))
        = fun t : ℝ => (↑π : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I) / 2) *
            Complex.Gamma (((σ : ℂ) + (t : ℂ) * I) / 2) := by
      funext t; rw [Gammaℝ_def]
    rw [heq]
    apply Continuous.mul
    · have hd : Differentiable ℂ (fun s : ℂ => (↑π : ℂ) ^ (-s / 2)) :=
        Differentiable.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast Real.pi_ne_zero))
      exact hd.continuous.comp (by fun_prop)
    · rw [continuous_iff_continuousAt]
      intro t
      have hpoles : ∀ m : ℕ, ((σ : ℂ) + (t : ℂ) * I) / 2 ≠ -↑m := by
        intro m hcontra
        have hre : (((σ : ℂ) + (t : ℂ) * I) / 2).re = σ / 2 := by
          rw [Complex.div_re]
          simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
            Complex.im_ofNat, Complex.normSq_ofNat]
          ring
        rw [hcontra] at hre
        simp only [Complex.neg_re, Complex.natCast_re] at hre
        nlinarith [hσ, Nat.cast_nonneg (α := ℝ) m]
      have hf : ContinuousAt (fun u : ℝ => ((σ : ℂ) + (u : ℂ) * I) / 2) t := by fun_prop
      have hg : ContinuousAt Complex.Gamma (((σ : ℂ) + (t : ℂ) * I) / 2) :=
        Complex.continuousAt_Gamma _ hpoles
      exact hg.comp_of_eq hf rfl
  · filter_upwards with t
    exact norm_Gammaℝ_vertical_le hσ t

/-! ## The unconditional Gaussian Mellin/Perron inversion -/

/-- **REAL — Mellin/Perron inversion for the self-dual Gaussian, UNCONDITIONAL.** For `σ > 0` and
`x > 0`, `mellinInv σ (mellin gaussianC) x = gaussianC x`. All three hypotheses of Mathlib's
`mellinInv_mellin_eq` are now discharged natively — the Γ_ℝ vertical-decay residual is closed by
`gammaR_verticalIntegrable`. The Mellin pillar of the explicit-formula assembly is native and
complete; no estimate, no `sorry`, no hypothesis. -/
theorem gaussian_mellin_inversion_unconditional {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : 0 < x) :
    mellinInv σ (mellin gaussianC) x = gaussianC x :=
  gaussian_mellin_inversion hσ hx (gammaR_verticalIntegrable hσ)

/-! ## R-α verification

1. **REAL (0-sorry, new).** `norm_Gamma_le` (`‖Γ(s)‖ ≤ Γ(Re s)`, the one analytic input, from the
   integral rep via `norm_integral_le_integral_norm`); `norm_Gammaℝ_le`; `Gammaℝ_shift`;
   `norm_Gammaℝ_vertical_le` (the `O(1/t²)` decay); `integrable_const_div_sq_add`;
   `gammaR_verticalIntegrable` (dominated convergence closes the residual);
   `gaussian_mellin_inversion_unconditional` (the inversion, now hypothesis-free).

2. **What this establishes.** The relocated residual of `RHGaussianMellinInversion`
   (`GammaR_verticalIntegrable`) is discharged by an ELEMENTARY route (a): polynomial `O(1/t²)` decay,
   not full Stirling. The only genuine analytic content is `‖Γ(s)‖ ≤ Γ(Re s)` — the modulus-1
   oscillation of the imaginary part. The Mellin/Perron pillar of the explicit-formula assembly is
   now native and complete; the "months of analytic number theory" cost was the cost of generality.

3. **RESIDUAL.** None for this leg. The explicit-formula assembly's OTHER pillars (`N(T)` =
   phase holonomy; Hadamard = integrated local pole-residue + ℤ/2 pairing) remain. This is the
   machine (inversion), NOT the sign (Weil positivity = RH). Does NOT prove RH.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms norm_Gamma_le
#print axioms norm_Gammaℝ_vertical_le
#print axioms gammaR_verticalIntegrable
#print axioms gaussian_mellin_inversion_unconditional

end RET.Convergence.RHGammaVerticalDecay
