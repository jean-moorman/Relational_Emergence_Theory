/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHGaussianMellinInversion

**Mellin/Perron inversion for the self-dual Gaussian — the reframe-first reduction.**

The traditional explicit-formula assembly treats Mellin/Perron inversion as months of analytic
number theory. That cost is the **cost of generality** (arbitrary test functions ⟹ delicate
truncation estimates). Stripped to load-bearing content, Mellin inversion **IS Fourier inversion in
logarithmic (multiplicative) coordinates** (`x = eᵘ`, Mathlib `mellinInv_mellin_eq` /
`mellin_eq_fourier`), and the "quantitative control" — the error from truncating the vertical
contour at height ±T — is exactly the **decay of the transform along the vertical line**.

RET's natural test function is the **self-dual Gaussian** `e^{−πx²}`, and its Mellin transform is
the archimedean factor `½ Γ_ℝ(s)` (shipped: `RHGaussianMellin.mellin_gaussian_eq`). So the inversion's
hypotheses split sharply:

  * **`MellinConvergent`** (the integral defining `mellin gaussianC` exists) — **discharged natively**
    here (`gaussianC_mellinConvergent`), via the Gaussian's super-exponential decay at `∞`
    (`cexp_neg_quadratic_isLittleO_rpow_atTop`) and boundedness near `0`.
  * **`ContinuousAt`** — **discharged natively** (the Gaussian is everywhere continuous).
  * **`VerticalIntegrable (mellin gaussianC) σ`** = the **quantitative control** = (since
    `mellin gaussianC = ½ Γ_ℝ` on `Re = σ > 0`) the statement that **`Γ_ℝ` is integrable along the
    vertical line** (`GammaR_verticalIntegrable`). This is Γ_ℝ's super-exponential vertical decay
    (the complex-Stirling / Gaussian self-dual decay). It is classically free for the self-dual
    Gaussian, but **absent from Mathlib** (no complex-Γ vertical bound exists in mathlib4 HEAD), so it
    is carried here as the **single explicit named residual** — exactly as the A_DS chain carries its
    GPN premise as a hypothesis, never a `sorry`.

**Net (the reframe-first sharpening):** the "all of Mellin/Perron inversion" wall is dissolved to
*two natively-discharged conditions plus one named standard analytic fact* (Γ_ℝ vertical decay). The
estimates the general theory fights do not appear — for the Gaussian the only remaining content is
the vertical decay of its own (self-dual) Mellin transform.

## REAL vs RESIDUAL (honest grade)

REAL (0-sorry, new): `gaussianC_continuous`; `gaussianC_mellinConvergent` (the Mellin integral
converges, natively, `Re s > 0`); `vertical_gaussian_of_gammaR` (the vertical-control hypothesis
reduces to Γ_ℝ vertical integrability via the shipped `mellin_gaussian_eq`); **`gaussian_mellin_inversion`**
(`mellinInv σ (mellin gaussianC) x = gaussianC x`, for `x > 0`, `σ > 0`, GIVEN Γ_ℝ vertical
integrability). RESIDUAL: `GammaR_verticalIntegrable` (Γ_ℝ super-exponential vertical decay; standard,
not in Mathlib). Does NOT prove RH — this is the *machine* (inversion), not the *sign* (Weil
positivity).

**Status (2026-12):** this module builds analytic machinery (Γ, Mellin, Stirling, Hadamard) used on the routes to RH. RH is open. RET constructs the setting natively: the weld (`WeldTheorem`), ζ as the product over the indecomposable self-covers (`TheLoopsSelfRelationsAreThePrimes`), and the unique reading equal to `completedRiemannZeta` (`TheSpectralPoleReadingIsUnique`). the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved.
-/

import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import RET.Convergence.RHGaussianMellin
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHGaussianMellinInversion

open Real Complex MeasureTheory Asymptotics Filter Topology
open RET.Convergence.RHGaussianMellin

/-! ## The two natively-discharged conditions -/

/-- **REAL — the Gaussian is continuous.** -/
theorem gaussianC_continuous : Continuous gaussianC := by
  unfold gaussianC
  exact Complex.continuous_ofReal.comp (by fun_prop)

/-- The Gaussian written as a complex quadratic exponential, for the decay lemma. -/
theorem gaussianC_eq_cexp :
    gaussianC = fun x : ℝ => Complex.exp ((-(π : ℂ)) * (x : ℂ) ^ 2 + 0 * (x : ℂ)) := by
  funext x
  simp only [gaussianC, zero_mul, add_zero]
  rw [Complex.ofReal_exp]
  push_cast
  ring_nf

/-- The Gaussian's super-exponential decay: `gaussianC =O[atTop] (·^(-a))` for every `a`. -/
theorem gaussianC_isBigO_atTop (a : ℝ) :
    gaussianC =O[atTop] (fun x : ℝ => x ^ (-a)) := by
  rw [gaussianC_eq_cexp]
  have hre : ((-(π : ℂ))).re < 0 := by
    simp only [Complex.neg_re, Complex.ofReal_re]
    linarith [Real.pi_pos]
  exact (cexp_neg_quadratic_isLittleO_rpow_atTop hre 0 (-a)).isBigO

/-- The Gaussian is bounded near `0`: `gaussianC =O[𝓝[>] 0] (·^(-0))`. -/
theorem gaussianC_isBigO_zero :
    gaussianC =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (-(0 : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards with x
  have hle : ‖gaussianC x‖ ≤ 1 := by
    have hnorm : ‖gaussianC x‖ = rexp (-π * x ^ 2) := by
      simp only [gaussianC, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_pos (Real.exp_pos _)
    rw [hnorm]
    exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg x])
  simpa [Real.rpow_zero] using hle

/-- **REAL — the Gaussian's Mellin integral converges natively** for `Re s > 0`. The
super-exponential decay at `∞` (`gaussianC_isBigO_atTop`) and boundedness near `0`
(`gaussianC_isBigO_zero`) discharge `MellinConvergent` with no truncation estimate. -/
theorem gaussianC_mellinConvergent {σ : ℝ} (hσ : 0 < σ) :
    MellinConvergent gaussianC (σ : ℂ) := by
  refine mellinConvergent_of_isBigO_rpow
    ((gaussianC_continuous.locallyIntegrable).locallyIntegrableOn _)
    (gaussianC_isBigO_atTop (σ + 1)) ?_ gaussianC_isBigO_zero ?_
  · rw [Complex.ofReal_re]; linarith
  · rw [Complex.ofReal_re]; exact hσ

/-! ## The relocated residual and the reduction -/

/-- **RESIDUAL (named).** `Γ_ℝ` is integrable along the vertical line `Re = σ`. This is the
quantitative control of Mellin/Perron inversion, made into a single standard analytic fact:
Γ_ℝ's super-exponential vertical decay (complex Stirling / the self-dual Gaussian's own decay).
Classically free; not yet in Mathlib. -/
def GammaR_verticalIntegrable (σ : ℝ) : Prop :=
  Integrable (fun t : ℝ => Gammaℝ ((σ : ℂ) + (t : ℂ) * Complex.I))

/-- **REAL — the vertical-control hypothesis reduces to Γ_ℝ vertical integrability.** On the line
`Re = σ > 0`, `mellin gaussianC = ½ Γ_ℝ` (shipped `mellin_gaussian_eq`), so the truncation control
is exactly `GammaR_verticalIntegrable`. -/
theorem vertical_gaussian_of_gammaR {σ : ℝ} (hσ : 0 < σ)
    (hΓ : GammaR_verticalIntegrable σ) :
    Complex.VerticalIntegrable (mellin gaussianC) σ := by
  have hfun : (fun t : ℝ => mellin gaussianC ((σ : ℂ) + (t : ℂ) * Complex.I))
      = fun t : ℝ => (1 / 2 : ℂ) * Gammaℝ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    funext t
    have hre : 0 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, add_zero]
      exact hσ
    rw [mellin_gaussian_eq hre]
  unfold Complex.VerticalIntegrable
  rw [hfun]
  exact hΓ.const_mul (1 / 2)

/-- **REAL — Mellin/Perron inversion for the self-dual Gaussian.** For `σ > 0`, `x > 0`, and given
the (relocated, standard) Γ_ℝ vertical decay, the inverse Mellin transform of the Gaussian's Mellin
transform recovers the Gaussian:

  `mellinInv σ (mellin gaussianC) x = gaussianC x`.

The `MellinConvergent` and `ContinuousAt` conditions of `mellinInv_mellin_eq` are discharged
natively; the only remaining input is `GammaR_verticalIntegrable` (the quantitative control). No
truncation estimate appears — the cost of generality is absent for the self-dual Gaussian. -/
theorem gaussian_mellin_inversion {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : 0 < x)
    (hΓ : GammaR_verticalIntegrable σ) :
    mellinInv σ (mellin gaussianC) x = gaussianC x :=
  mellinInv_mellin_eq σ gaussianC hx
    (gaussianC_mellinConvergent hσ)
    (vertical_gaussian_of_gammaR hσ hΓ)
    gaussianC_continuous.continuousAt

/-! ## R-α verification

1. **REAL (0-sorry, new).** `gaussianC_continuous`; `gaussianC_mellinConvergent` (the Mellin
   integral converges for `Re s > 0`, via `cexp_neg_quadratic_isLittleO_rpow_atTop` super-exponential
   decay + near-0 boundedness, through Mathlib's `mellinConvergent_of_isBigO_rpow`);
   `vertical_gaussian_of_gammaR` (the vertical control = Γ_ℝ vertical integrability, via the shipped
   `mellin_gaussian_eq`); `gaussian_mellin_inversion` (`mellinInv σ (mellin gaussianC) x = gaussianC x`,
   the inversion itself, an instance of Mathlib `mellinInv_mellin_eq`).

2. **What this establishes (reframe-first).** Mellin/Perron inversion = Fourier inversion in log
   coordinates (Mathlib `mellinInv_mellin_eq`/`mellin_eq_fourier`); its only non-trivial hypotheses
   for the self-dual Gaussian are two natively-discharged conditions and ONE named standard fact
   (Γ_ℝ vertical decay). The general theory's truncation estimates are the cost of generality and do
   not appear here.

3. **RESIDUAL (named, not a `sorry`).** `GammaR_verticalIntegrable σ` — Γ_ℝ is integrable along
   `Re = σ`. Standard (complex Stirling); absent from mathlib4 HEAD. Carried as an explicit
   hypothesis. This is the *machine* (inversion), not the *sign* (Weil positivity = RH). Does NOT
   prove RH.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms gaussianC_mellinConvergent
#print axioms vertical_gaussian_of_gammaR
#print axioms gaussian_mellin_inversion

end RET.Convergence.RHGaussianMellinInversion
