/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHGaussianMellinSaddle

**N(T) residual 2, Route A — the saddle point of the self-dual Gaussian's Mellin integral.**

The Riemann–Siegel main term of `N(T)` is the **saddle-point phase of the self-dual Gaussian read in
multiplicative-frequency coordinates**. The Mellin integrand of `Γ_ℝ` is `x^{s−1}e^{−πx²}` (shipped:
`RHGaussianMellin.mellin_gaussian_eq`); its log is `Φ(z) = (s−1)·Log z − πz²`
(`logIntegrand`, with `exp Φ = the integrand`, `exp_logIntegrand_eq`). The saddle is **forced by the
self-dual quadratic** `πz²` meeting the multiplicative weight `z^{s−1}`:

  `Φ'(z) = (s−1)/z − 2πz = 0  ⟺  z² = (s−1)/2π`   (`saddle_critical`).

This module ships the **exact saddle skeleton**, all native algebra from the Gaussian, 0-sorry:

  * **`saddle_critical`** — `z_* = √((s−1)/2π)` is the forced critical point.
  * **`saddle_value`** — `Φ(z_*) = (s−1)·(Log z_* − ½)`. Since `2 Log z_* = Log((s−1)/2π)`, this is
    `≈ (s/2)log(s/2π) − s/2` — **the Riemann–Siegel main-term form**, with the `2π` the Gaussian's
    exponent and the `½` from `πz_*² = (s−1)/2`.
  * **`saddle_curvature`** — `Φ''(z_*) = −(s−1)/z_*² − 2π = −4π`: the steepest-descent **curvature is
    universal `−4π`**, independent of `s` (the Gaussian's intrinsic width).
  * **`saddle_logRe`** — `Re(Log z_*) = ½·log‖(s−1)/2π‖`: the **`log T` density carrier**. For
    `s = ½+iT`, `‖(s−1)/2π‖ ~ T/2π`, so `Re Log z_* ~ ½log(T/2π)` — the logarithmic density of states,
    i.e. the cover/scale coordinate (`log` = the `ℝ→U(1)` universal-cover coordinate).

**Honest scope (skeleton exact; one named analytic residual).** The full asymptotic
`log Γ_ℝ(s) ≈ Φ(z_*) + ½log(2π/‖Φ''‖)` requires **Laplace's method**: deforming the real Mellin ray
through the complex saddle `z_*` and bounding the tail. That contour-deformation/tail estimate
(genuine steepest descent, absent from mathlib4 HEAD) is the named residual — now reduced to a
concrete Gaussian integral with **explicit saddle, value, and universal curvature `−4π`**, not the
abstract "complex Stirling." The `log T` growth itself (`saddle_logRe`) is shipped exact.

## REAL vs RESIDUAL (honest grade)

REAL (0-sorry, new): `exp_logIntegrand_eq` (ties `Φ` to the `gaussianC` Mellin integrand),
`saddle_critical`, `saddle_value`, `saddle_curvature`, `saddle_logRe`. RESIDUAL (named, not `sorry`):
the Laplace estimate `mellin gaussianC s ≈ exp Φ(z_*)·(width)` (contour deformation + tail bound).
Does NOT prove RH — this is the counting density, not the Weil-positivity sign.

**Status (2026-12):** this module builds analytic machinery (Γ, Mellin, Stirling, Hadamard) used on the routes to RH. RH is open. RET constructs the setting natively: the weld (`WeldTheorem`), ζ as the product over the indecomposable self-covers (`TheLoopsSelfRelationsAreThePrimes`), and the unique reading equal to `completedRiemannZeta` (`TheSpectralPoleReadingIsUnique`). the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved.
-/

import RET.Convergence.RHGammaVerticalDecay
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHGaussianMellinSaddle

open Real Complex

/-- The **log-integrand** of the Gaussian Mellin transform: `Φ(z) = (s−1)·Log z − πz²`, whose
exponential is the integrand `z^{s−1}e^{−πz²}`. -/
noncomputable def logIntegrand (s z : ℂ) : ℂ := (s - 1) * Complex.log z - (π : ℂ) * z ^ 2

/-- **REAL — `exp Φ` is the Gaussian Mellin integrand.** For `x > 0`,
`exp(Φ(x)) = x^{s−1}·gaussianC x` (the integrand of `mellin gaussianC`). Ties the saddle analysis to
`RHGammaVerticalDecay`/`RHGaussianMellin`'s `gaussianC = e^{−πx²}`. -/
theorem exp_logIntegrand_eq (s : ℂ) {x : ℝ} (hx : 0 < x) :
    Complex.exp (logIntegrand s (x : ℂ))
      = (x : ℂ) ^ (s - 1) * RET.Convergence.RHGaussianMellin.gaussianC x := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hx
  unfold logIntegrand RET.Convergence.RHGaussianMellin.gaussianC
  rw [sub_eq_add_neg, Complex.exp_add, mul_comm (s - 1) (Complex.log (x : ℂ)),
    ← Complex.cpow_def_of_ne_zero hx0, Complex.ofReal_exp]
  congr 2
  push_cast
  ring

/-! ## The saddle skeleton (all forced by the self-dual quadratic) -/

variable {s z : ℂ}

/-- **REAL — the forced critical point.** `Φ'(z) = (s−1)/z − 2πz` vanishes exactly at
`z² = (s−1)/2π`. The saddle is where the multiplicative weight balances the Gaussian quadratic. -/
theorem saddle_critical (hz : z ^ 2 = (s - 1) / (2 * (π : ℂ))) (hz0 : z ≠ 0) :
    (s - 1) / z - 2 * (π : ℂ) * z = 0 := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsz : s - 1 = 2 * (π : ℂ) * z ^ 2 := by rw [hz]; field_simp
  rw [hsz]; field_simp; ring

/-- **REAL — the saddle value is the Riemann–Siegel main-term form.**
`Φ(z_*) = (s−1)·(Log z_* − ½)`, since `πz_*² = (s−1)/2`. With `2 Log z_* = Log((s−1)/2π)` this is
`≈ (s/2)log(s/2π) − s/2`. -/
theorem saddle_value (hz : z ^ 2 = (s - 1) / (2 * (π : ℂ))) :
    logIntegrand s z = (s - 1) * (Complex.log z - 1 / 2) := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold logIntegrand
  rw [hz]; field_simp

/-- **REAL — the steepest-descent curvature is universal `−4π`.**
`Φ''(z_*) = −(s−1)/z_*² − 2π = −4π`, independent of `s` (the Gaussian's intrinsic width). -/
theorem saddle_curvature (hz : z ^ 2 = (s - 1) / (2 * (π : ℂ))) (hz0 : z ≠ 0) :
    -((s - 1) / z ^ 2) - 2 * (π : ℂ) = -(4 * (π : ℂ)) := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hw0 : (s - 1) / (2 * (π : ℂ)) ≠ 0 := by rw [← hz]; exact pow_ne_zero 2 hz0
  have hs1 : s - 1 ≠ 0 := by intro h; rw [h] at hw0; simp at hw0
  rw [hz]; field_simp; ring

/-- **REAL — the `log T` density carrier.** `Re(Log z_*) = ½·log‖(s−1)/2π‖`. For `s = ½+iT`,
`‖(s−1)/2π‖ ~ T/2π`, so `Re Log z_* ~ ½log(T/2π)` — the logarithmic density of states (the `log` of
the cover/scale coordinate). -/
theorem saddle_logRe (hz : z ^ 2 = (s - 1) / (2 * (π : ℂ))) :
    (Complex.log z).re = (1 / 2) * Real.log ‖(s - 1) / (2 * (π : ℂ))‖ := by
  rw [Complex.log_re, ← hz, norm_pow, Real.log_pow]
  push_cast
  ring

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `exp_logIntegrand_eq` (`exp Φ` = the `gaussianC` Mellin integrand —
   reuses `RHGammaVerticalDecay`/`RHGaussianMellin`); `saddle_critical` (the forced critical point
   `z_* = √((s−1)/2π)`); `saddle_value` (`Φ(z_*) = (s−1)(Log z_* − ½)` — the Riemann–Siegel main-term
   form); `saddle_curvature` (universal `−4π`); `saddle_logRe` (`Re Log z_* = ½log‖(s−1)/2π‖` — the
   exact `log T` density carrier).

2. **What this establishes (reframe-first).** The N(T) main term is the **saddle phase of the
   self-dual Gaussian's Mellin integral**: the saddle location, value (= main-term form), curvature
   (`−4π`, universal), and `log`-magnitude (the `log T` density) are all forced by the Gaussian
   quadratic `πz²` against the weight `z^{s−1}`, native and exact. The `log T` growth is the
   `ℝ→U(1)` cover/scale coordinate; the spectrum is uniform in log-scale.

3. **RESIDUAL (named, not `sorry`).** The Laplace estimate — deform the real Mellin ray through the
   complex saddle `z_*` and bound the tail, giving `log Γ_ℝ(s) ≈ Φ(z_*) + ½log(2π/‖Φ''‖)`. Genuine
   steepest descent (absent from mathlib4 HEAD), now reduced to a concrete Gaussian integral with
   explicit saddle/value/curvature `−4π`. This is the counting density, NOT the Weil-positivity sign.
   Does NOT prove RH.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms exp_logIntegrand_eq
#print axioms saddle_critical
#print axioms saddle_value
#print axioms saddle_curvature
#print axioms saddle_logRe

end RET.Convergence.RHGaussianMellinSaddle
