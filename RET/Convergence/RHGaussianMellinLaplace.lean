/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHGaussianMellinLaplace

**N(T) residual 2, the steepest-descent assembly — the Gaussian-normalization (width) piece, and an
honest accounting of what remains.**

The Laplace estimate `log Γ_ℝ(s) ≈ Φ(z_*) + ½log(2π/‖Φ''‖)` rests on three pieces (see the residual
analysis): (a) Cauchy contour deformation, (b) localization/tail bound, (c) **Gaussian
self-integration at the peak** — the width `√(2π/‖Φ''‖)`. This module ships piece (c) natively and
exactly, so that **both terms of the Laplace right-hand side are now native**:

  * `Φ(z_*)` — the saddle value — is `RHGaussianMellinSaddle.saddle_value` (shipped exact).
  * the **width** `√(2π/‖Φ''‖) = √(2π/4π) = √(1/2)` is shipped here from the **self-dual Gaussian's
    own normalization** `∫ e^{−2πx²} = √(π/2π) = √(1/2)` (`gaussian_width_integral`, via Mathlib
    `integral_gaussian`), using the **universal curvature** `Φ''(z_*) = −4π`
    (`RHGaussianMellinSaddle.saddle_curvature`). The width is the self-dual fixed point integrating to
    itself.

So the Laplace *prediction* `laplacePrediction = e^{Φ(z_*)}·√(1/2)` (`laplacePrediction_saddle`) is
fully native: saddle value × Gaussian width.

## Honest accounting of the residual (NOT fabricated)

The assembly was attempted in full. What ships (0-sorry, native): the width piece (c) and the native
prediction. What does NOT ship: the rigorous comparison

  `mellin gaussianC s = laplacePrediction s z_* · (1 + o(1))`,

i.e. that the TRUE integral equals the prediction. That is pieces (a)+(b) — **complex Stirling /
steepest descent** — and `#print`-confirmed **absent from mathlib4 HEAD** (no `Complex.Gamma`
asymptotic / Stirling series exists). It is
**recorded as the standing residual, not declared closed** — its ingredients decompose as Mathlib
rectangle-Cauchy (a) + the shipped `RHGammaVerticalDecay` decay bound (b) + this module's width (c),
but assembling a rigorous steepest-descent proof is a genuine large analysis not completed here.
**Crucially: this residual does NOT affect the `T log T` density or the `−½log T` subleading term —
those are shipped exact in `saddle_value`/`saddle_logRe`; the residual contributes only the
s-independent constant and the vanishing error.**

## REAL vs RESIDUAL (honest grade)

REAL (0-sorry, new): `gaussian_width_integral` (the self-dual Gaussian normalization = the Laplace
width), `curvature_norm` (`‖Φ''‖ = 4π`), `laplace_width_eq` (`√(2π/‖Φ''‖) = √(1/2)`),
`laplacePrediction` + `laplacePrediction_saddle` (the fully-native Laplace prediction). RESIDUAL
(named, not `sorry`, NOT declared closed): `mellin gaussianC s = laplacePrediction · (1+o(1))` —
complex Stirling. Does NOT prove RH (counting density, not the Weil-positivity sign).

**Status (2026-12):** this module builds analytic machinery (Γ, Mellin, Stirling, Hadamard) used on the routes to RH. RH is open. RET constructs the setting natively: the weld (`WeldTheorem`), ζ as the product over the indecomposable self-covers (`TheLoopsSelfRelationsAreThePrimes`), and the unique reading equal to `completedRiemannZeta` (`TheSpectralPoleReadingIsUnique`). the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved.
-/

import RET.Convergence.RHGaussianMellinSaddle
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHGaussianMellinLaplace

open Real Complex MeasureTheory
open RET.Convergence.RHGaussianMellinSaddle

/-! ## Piece (c): the self-dual Gaussian's normalization is the Laplace width -/

/-- **REAL — the self-dual Gaussian normalization = the Laplace width.** `∫ e^{−2πx²} = √(1/2)`.
The quadratic model at the saddle is `e^{½Φ''(z_*)u²} = e^{−2πu²}` (universal curvature `−4π`), and
its integral is the steepest-descent width `√(2π/‖Φ''‖) = √(1/2)` — the self-dual fixed point
integrating to itself. -/
theorem gaussian_width_integral : ∫ x : ℝ, Real.exp (-(2 * π) * x ^ 2) = Real.sqrt (1 / 2) := by
  rw [integral_gaussian]
  congr 1
  rw [div_eq_iff (ne_of_gt (by positivity : (0:ℝ) < 2 * π))]
  ring

/-- **REAL — the curvature norm `‖Φ''(z_*)‖ = 4π`** (`Φ''(z_*) = −4π`, universal). -/
theorem curvature_norm : ‖(-(4 * (π : ℂ)))‖ = 4 * π := by
  rw [norm_neg, show (4 * (π : ℂ)) = ((4 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- **REAL — the Laplace width from the universal curvature**: `√(2π/‖Φ''‖) = √(1/2)`. -/
theorem laplace_width_eq : Real.sqrt (2 * π / (4 * π)) = Real.sqrt (1 / 2) := by
  congr 1
  rw [div_eq_iff (ne_of_gt (by positivity : (0:ℝ) < 4 * π))]
  ring

/-! ## The native Laplace prediction (saddle value × Gaussian width) -/

/-- The **Laplace prediction** for `mellin gaussianC s`: `e^{Φ(z)}·√(1/2)` (saddle value × width). -/
noncomputable def laplacePrediction (s z : ℂ) : ℂ :=
  Complex.exp (logIntegrand s z) * (Real.sqrt (1 / 2) : ℂ)

/-- **REAL — the Laplace prediction is fully native**: at the saddle `z_*` it is
`e^{(s−1)(Log z_* − ½)}·√(1/2)` — `RHGaussianMellinSaddle.saddle_value` (the Riemann–Siegel main-term
form) times the self-dual Gaussian width. Both factors native; only the comparison
`mellin gaussianC s = laplacePrediction·(1+o(1))` (complex Stirling) remains. -/
theorem laplacePrediction_saddle {s z : ℂ} (hz : z ^ 2 = (s - 1) / (2 * (π : ℂ))) :
    laplacePrediction s z
      = Complex.exp ((s - 1) * (Complex.log z - 1 / 2)) * (Real.sqrt (1 / 2) : ℂ) := by
  unfold laplacePrediction
  rw [saddle_value hz]

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `gaussian_width_integral` (the self-dual Gaussian normalization
   `∫e^{−2πx²} = √(1/2)` = piece (c), the steepest-descent width, via Mathlib `integral_gaussian`);
   `curvature_norm` (`‖Φ''(z_*)‖ = 4π` from the universal curvature `−4π`); `laplace_width_eq`
   (`√(2π/‖Φ''‖) = √(1/2)`); `laplacePrediction` + `laplacePrediction_saddle` (the Laplace prediction
   `e^{Φ(z_*)}·√(1/2)` is fully native — saddle value × Gaussian width).

2. **What this establishes (reframe-first, honest-partial).** Both terms of the Laplace right-hand
   side `Φ(z_*) + ½log(2π/‖Φ''‖)` are now native: `Φ(z_*)` (`saddle_value`) and the width `√(1/2)`
   (the self-dual Gaussian's own integral). The width piece (c) is the Gaussian self-integrating; the
   universal curvature `−4π` makes the width an s-independent constant, so the residual cannot affect
   the density.

3. **RESIDUAL (named, recorded, NOT declared closed).** The comparison
   `mellin gaussianC s = laplacePrediction s z_* · (1+o(1))` — the rigorous steepest descent (Cauchy
   deformation (a) + tail bound (b), gluing to the native width (c)). Complex Stirling; absent from
   mathlib4 HEAD; a genuine large analysis NOT completed here. It does NOT touch the `T log T` density
   or the `−½log T` term (shipped exact in `saddle_value`/`saddle_logRe`); it contributes only the
   s-independent constant and the `o(1)`. This is the counting density, NOT the Weil-positivity sign.
   Does NOT prove RH.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms gaussian_width_integral
#print axioms curvature_norm
#print axioms laplace_width_eq
#print axioms laplacePrediction_saddle

end RET.Convergence.RHGaussianMellinLaplace
