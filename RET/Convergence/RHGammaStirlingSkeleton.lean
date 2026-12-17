/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHGammaStirlingSkeleton

**Complex Stirling for `Γ_ℝ` — the exact recurrence skeleton, and an honest accounting of the
continuous asymptotic.**

Complex Stirling (`log Γ_ℝ(σ+iT)` as `T → ∞`, the *vertical* direction) is the analytic core behind
the N(T) main term. Mathlib's `Stirling.lean` is **factorial-only** (`n! ~ √(2πn)(n/e)ⁿ`, natural `n`
— the *real-integer* direction); there is no digamma, no Binet integral, and no complex-Γ vertical
asymptotic in mathlib4 HEAD. So the continuous asymptotic is genuinely from-scratch.

What IS exact and native — the **discrete Stirling skeleton**, the polar pair of the `Gammaℝ_add_two`
recurrence `Γ_ℝ(s+2) = Γ_ℝ(s)·s/2/π`:

  * **phase** (`RHArchimedeanPhaseClock.unitPhase_Gammaℝ_rec`): the unit phase advances by `unitPhase s`
    per shift — the density-of-states phase clock.
  * **magnitude** (`logNorm_Gammaℝ_rec`, here): the log-modulus advances by `log‖s‖ − log(2π)` per
    shift — `log‖Γ_ℝ(s+2)‖ = log‖Γ_ℝ(s)‖ + log‖s‖ − log(2π)`.

Together these are the **exact polar increments** of `log Γ_ℝ` (real and imaginary parts of the exact
functional equation). Complex Stirling is their *continuous interpolation*: solving
`F(s+2) − F(s) = log(s/2π)` gives `F(s) ≈ (s/2)log(s/2π) − s/2` — but turning the discrete recurrence
into the continuous asymptotic is **Euler–Maclaurin** (interpolate the sum by an integral with error
control), which Mathlib does not support for this direction.

## Honest accounting

Attempted: complex Stirling for the vertical direction. Shipped (0-sorry, native): the exact magnitude
increment (this module), completing the polar skeleton (phase + magnitude both exact). NOT shipped:
the continuous asymptotic `log Γ_ℝ(s) = (s/2)log(s/2π) − s/2 + O(1)` — a genuine from-scratch
Euler–Maclaurin / Binet build (no Mathlib head start; the factorial Stirling is the wrong limit
direction). It is **recorded as the standing residual, not declared closed.**

**Crucially, RET does NOT need it for the density:** the `log T` density of states is already shipped
EXACT in `RHGaussianMellinSaddle.saddle_logRe` (`Re Log z_* = ½log‖(s−1)/2π‖`), via the saddle, with
no Stirling. Complex Stirling would only upgrade the Laplace *prediction* to a rigorous asymptotic of
the true `Γ_ℝ` (the `RHGaussianMellinLaplace` residual) — it does not touch the density.

## REAL vs RESIDUAL (honest grade)

REAL (0-sorry, new): `logNorm_Gammaℝ_rec` (the exact magnitude-Stirling increment). RESIDUAL (named,
recorded, NOT closed): the continuous complex-Stirling asymptotic (Euler–Maclaurin interpolation of
the polar skeleton). Does NOT prove RH.

**Status (2026-12):** this module builds analytic machinery (Γ, Mellin, Stirling, Hadamard) used on the routes to RH. RH is open. RET constructs the setting natively: the weld (`WeldTheorem`), ζ as the product over the indecomposable self-covers (`TheLoopsSelfRelationsAreThePrimes`), and the unique reading equal to `completedRiemannZeta` (`TheSpectralPoleReadingIsUnique`). the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved.
-/

import RET.Convergence.RHArchimedeanPhaseClock
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHGammaStirlingSkeleton

open Real Complex

/-- **REAL — the magnitude-Stirling increment.** The log-modulus of `Γ_ℝ` advances by
`log‖s‖ − log(2π)` per shift-by-2 (`Re` of the exact functional equation; the polar companion of the
phase clock `unitPhase_Gammaℝ_rec`):
`log‖Γ_ℝ(s+2)‖ = log‖Γ_ℝ(s)‖ + log‖s‖ − log(2π)`, for `Re s > 0`. -/
theorem logNorm_Gammaℝ_rec {s : ℂ} (hs : 0 < s.re) :
    Real.log ‖Gammaℝ (s + 2)‖ = Real.log ‖Gammaℝ s‖ + Real.log ‖s‖ - Real.log (2 * π) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hΓ : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have hΓnorm : 0 < ‖Gammaℝ s‖ := norm_pos_iff.mpr hΓ
  have hsnorm : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hnorm : ‖Gammaℝ (s + 2)‖ = ‖Gammaℝ s‖ * ‖s‖ / (2 * π) := by
    rw [Gammaℝ_add_two hs0, div_div, norm_div, norm_mul,
      show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hnorm, Real.log_div (by positivity) (by positivity),
    Real.log_mul (ne_of_gt hΓnorm) (ne_of_gt hsnorm)]

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `logNorm_Gammaℝ_rec`: the exact magnitude-Stirling increment
   `log‖Γ_ℝ(s+2)‖ = log‖Γ_ℝ(s)‖ + log‖s‖ − log(2π)` (from `Gammaℝ_add_two` + `Real.log_mul/_div`).
   With `RHArchimedeanPhaseClock.unitPhase_Gammaℝ_rec` (phase), this is the exact **polar Stirling
   skeleton** of `log Γ_ℝ`.

2. **What this establishes (reframe-first, honest-partial).** The discrete functional equation of
   `log Γ_ℝ` is exact and native in both polar components. Complex Stirling is the *continuous
   interpolation* of this skeleton (Euler–Maclaurin), the genuinely-hard step.

3. **RESIDUAL (named, recorded, NOT declared closed).** The continuous
   complex-Stirling asymptotic `log Γ_ℝ(s) = (s/2)log(s/2π) − s/2 + O(1)` for the vertical direction.
   A from-scratch Euler–Maclaurin/Binet build; mathlib4 HEAD has only *factorial* Stirling (wrong
   limit direction), no digamma, no Binet. The route was tried (recurrence skeleton shipped); the
   continuous interpolation remains. RET does NOT need it for the density (`saddle_logRe` ships the
   `log T` density exact); it would only upgrade the Laplace prediction to a rigorous asymptotic.
   Does NOT prove RH.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms logNorm_Gammaℝ_rec

end RET.Convergence.RHGammaStirlingSkeleton
