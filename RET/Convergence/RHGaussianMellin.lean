/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHGaussianMellin

The **Mellin half** of the archimedean construction: the archimedean Euler factor `Γ_ℝ` is the
self-dual Gaussian's zeta integral —

  `Γ_ℝ(s) = 2 · mellin (e^{−πx²}) s = 2 ∫₀^∞ x^{s−1} e^{−πx²} dx`  (`Gammaℝ_eq_two_mul_mellin_gaussian`).

The place at infinity is not a foreign Gamma function — it is the **Mellin transform of RET's
self-dual fixed point** (`RHArchimedeanSelfDuality.gaussian_pos`, `fourier_gaussian_pi`), i.e.
the Gaussian read in multiplicative-frequency coordinates `x^s` (`RHCharacterParseval`: Mellin =
A_DS on the multiplicative ℝ-cover). The proof is the change of variables `u = πx²` reducing the
Gaussian's Mellin to `½π^{−s/2}Γ(s/2) = ½Γ_ℝ(s)`, via Mathlib's Mellin machinery:
`mellin_comp_rpow` (the `x²` substitution) ∘ `mellin_comp_mul_left` (the `π` scaling) ∘
`GammaIntegral_eq_mellin` (`mellin e⁻ˣ = Γ`).

This discharges the Mellin half (residual 1's first leg). With the continuous Plancherel already
shipped (`RHContinuousPlancherelLift`), the archimedean local factor `Γ_ℝ` is now built natively
as the self-dual Gaussian's zeta integral, and its log-derivative (`RHArchimedeanFactor`) is the
archimedean Weil term. The remaining residual is the identification pairing `logDeriv Γ_ℝ` against
the test function via Plancherel to read `∫‖ĝ‖²`.

## REAL vs RESIDUAL (honest grade)

REAL (0-sorry, new): `mellin_gaussian_eq` (`mellin(e^{−πx²}) s = ½Γ_ℝ(s)`, for `Re s > 0`),
`Gammaℝ_eq_two_mul_mellin_gaussian` (`Γ_ℝ(s) = 2·mellin(gaussian) s` — the archimedean factor as
the self-dual Gaussian's zeta integral). RESIDUAL: the identification "archimedean Weil term =
`∫‖ĝ‖²`" (pairing `logDeriv Γ_ℝ` against the test function via the shipped Plancherel). Does NOT
prove RH.

**Status (2026-12):** this module builds analytic machinery (Γ, Mellin, Stirling, Hadamard) used on the routes to RH. RH is open. RET constructs the setting natively: the weld (`WeldTheorem`), ζ as the product over the indecomposable self-covers (`TheLoopsSelfRelationsAreThePrimes`), and the unique reading equal to `completedRiemannZeta` (`TheSpectralPoleReadingIsUnique`). the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved.
-/

import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.MellinTransform
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHGaussianMellin

open Real Complex MeasureTheory

/-- The Gaussian `e^{−πx²}` as a function `ℝ → ℂ` — RET's self-dual fixed point. -/
noncomputable def gaussianC (x : ℝ) : ℂ := (Real.exp (-Real.pi * x ^ 2) : ℂ)

/-! ## The Gaussian's Mellin transform is `½ Γ_ℝ` -/

/-- **REAL — the Gaussian's zeta integral.** For `Re s > 0`,
`mellin (e^{−πx²}) s = ∫₀^∞ x^{s−1} e^{−πx²} dx = ½ Γ_ℝ(s)`. The change of variables `u = πx²`
(`mellin_comp_rpow` for `x²`, `mellin_comp_mul_left` for `π`, `GammaIntegral_eq_mellin` for the
Γ core) reduces the Gaussian's Mellin to `½π^{−s/2}Γ(s/2)`. -/
theorem mellin_gaussian_eq {s : ℂ} (hs : 0 < s.re) :
    mellin gaussianC s = (1 / 2 : ℂ) * Gammaℝ s := by
  have hs2 : 0 < (s / 2).re := by
    have e : (s / 2).re = s.re / 2 := by
      rw [Complex.div_re]
      simp only [Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_ofNat]
      ring
    rw [e]; linarith
  -- the Γ core: mellin (e^{−v}) (s/2) = Γ(s/2)
  have hG : mellin (fun v : ℝ => (Real.exp (-v) : ℂ)) (s / 2) = Complex.Gamma (s / 2) := by
    have key : mellin (fun v : ℝ => (Real.exp (-v) : ℂ)) = GammaIntegral :=
      GammaIntegral_eq_mellin.symm
    rw [key]
    exact (Complex.Gamma_eq_integral hs2).symm
  -- gaussian = F ∘ (·^(2:ℝ)), F u = e^{−πu}
  have hg : gaussianC = fun x : ℝ => (fun u : ℝ => (Real.exp (-Real.pi * u) : ℂ)) (x ^ (2 : ℝ)) := by
    funext x
    simp only [gaussianC]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  -- mellin F (s/2) = π^{−(s/2)} · Γ(s/2)
  have hF : mellin (fun u : ℝ => (Real.exp (-Real.pi * u) : ℂ)) (s / 2)
      = (Real.pi : ℂ) ^ (-(s / 2)) * Complex.Gamma (s / 2) := by
    have h1 : (fun u : ℝ => (Real.exp (-Real.pi * u) : ℂ))
        = fun u : ℝ => (fun v : ℝ => (Real.exp (-v) : ℂ)) (Real.pi * u) := by
      funext u; simp [neg_mul]
    rw [h1, mellin_comp_mul_left (fun v : ℝ => (Real.exp (-v) : ℂ)) (s / 2) Real.pi_pos, hG,
      smul_eq_mul]
  rw [hg, mellin_comp_rpow (fun u : ℝ => (Real.exp (-Real.pi * u) : ℂ)) s 2]
  simp only [Complex.ofReal_ofNat]
  rw [hF, Gammaℝ_def, show ((-s) / 2 : ℂ) = -(s / 2) by ring]
  show (↑(|(2 : ℝ)|⁻¹) : ℂ) * (↑π ^ (-(s / 2)) * Complex.Gamma (s / 2))
      = (1 / 2 : ℂ) * (↑π ^ (-(s / 2)) * Complex.Gamma (s / 2))
  norm_num

/-- **REAL — the archimedean factor IS the self-dual Gaussian's zeta integral.**
`Γ_ℝ(s) = 2 · mellin(e^{−πx²}) s` for `Re s > 0`. The place at infinity is the Mellin transform
of RET's self-dual fixed point. -/
theorem Gammaℝ_eq_two_mul_mellin_gaussian {s : ℂ} (hs : 0 < s.re) :
    Gammaℝ s = 2 * mellin gaussianC s := by
  rw [mellin_gaussian_eq hs]; ring

/-! ## R-α verification

1. **REAL (0-sorry, new).** `mellin_gaussian_eq`: `mellin(e^{−πx²}) s = ½Γ_ℝ(s)` (the Gaussian's
   zeta integral, `Re s > 0`), via the change of variables `u = πx²` (`mellin_comp_rpow` ∘
   `mellin_comp_mul_left` ∘ `GammaIntegral_eq_mellin`). `Gammaℝ_eq_two_mul_mellin_gaussian`:
   `Γ_ℝ(s) = 2·mellin(gaussian) s` — the archimedean factor as the self-dual Gaussian's zeta integral.

2. **What this establishes (the Mellin half discharged).** The archimedean Euler factor `Γ_ℝ` is
   built natively as the Mellin transform of RET's self-dual Gaussian fixed point — the place at
   infinity read in multiplicative-frequency coordinates (Mellin = A_DS on the multiplicative
   ℝ-cover). With the continuous Plancherel shipped (`RHContinuousPlancherelLift`) and the
   factorization `logDeriv Γ_ℝ = logDeriv Λ − logDeriv ζ` (`RHArchimedeanFactor`), the archimedean
   construction's analytic pieces are now native.

3. **RESIDUAL (NOT proven).** The identification "archimedean Weil term = `∫‖ĝ‖²`" — pairing
   `logDeriv Γ_ℝ` against the test function via the shipped Plancherel. Does NOT prove RH.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms mellin_gaussian_eq
#print axioms Gammaℝ_eq_two_mul_mellin_gaussian

end RET.Convergence.RHGaussianMellin
