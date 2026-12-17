/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHArchimedeanWeilTerm

Closes the loop on the archimedean term: the archimedean Weil term `logDeriv Γ_ℝ` is the
log-derivative of the **now-native Gaussian Mellin** —

  `logDeriv Γ_ℝ(s) = logDeriv (mellin e^{−πx²}) (s)`  (`logDeriv_Gammaℝ_eq_logDeriv_mellin_gaussian`),

for `Re s > 0`. Since `Γ_ℝ = 2·mellin(gaussian)` (`RHGaussianMellin`) and `logDeriv` kills the
constant `2`, the archimedean term is exactly the log-derivative of the self-dual Gaussian's zeta
integral. So all three faces of the archimedean Weil term are now native:
  `logDeriv Γ_ℝ = logDeriv Λ − logDeriv ζ` (`RHArchimedeanFactor`, the missing summand)
              `= logDeriv (mellin gaussian)` (this module, the self-dual Gaussian's zeta integral).

## What remains (the deep frontier, stated precisely)

The final identification — that pairing `logDeriv Γ_ℝ` against the test function on the critical
line (= the Mellin-unitary axis) and applying Plancherel yields the Fourier self-relation energy
`∫‖ĝ‖²` — is the **archimedean term of the Riemann–Weil explicit formula** proper. It requires the
full explicit-formula apparatus (contour integration over `Re s = 1/2`, residue calculus, the
digamma `Γ'/Γ`), which is NOT in Mathlib and is genuine analytic number theory. It is NOT
irreducible: this is the archimedean LOCAL FACE (the place `v = ∞`) of the global explicit-formula
self-closure — one factor in the product over all places (`∏_v |x|_v = 1`,
`RHGlobalSelfClosureProductFormula`), where the single-place contribution is one summand, not a
terminal wall. The remaining work is the reachable Mellin/Plancherel identity at the ∞-place, with the
positivity it serves already shipped (next paragraph).

Crucially, the POSITIVITY that RH needs is already shipped: on the critical line the Weil term is a
self-relation `‖ĝ‖² ≥ 0` (`RHWeilTermSelfRelation`), and `∫‖ĝ‖² ≥ 0` at L² grade
(`RHContinuousPlancherelLift`). What the explicit-formula identity adds is that the archimedean
functional EQUALS this energy — the analytic content, distinct from the (shipped) positivity.

## REAL vs RESIDUAL (honest grade)

REAL (0-sorry, new): `logDeriv_Gammaℝ_eq_logDeriv_mellin_gaussian` — the archimedean Weil term is
the log-derivative of the native Gaussian Mellin (closing the loop with `RHGaussianMellin`).
RESIDUAL (deep, NOT proven; the analytic frontier): the explicit-formula identity "paired
`logDeriv Γ_ℝ` = `∫‖ĝ‖²`" (contour integration / digamma / the Riemann–Weil explicit formula, not
in Mathlib). The positivity is shipped; the identity is the frontier. Does NOT prove RH.

**Status (2026-12):** this module builds analytic machinery (Γ, Mellin, Stirling, Hadamard) used on the routes to RH. RH is open. RET constructs the setting natively: the weld (`WeldTheorem`), ζ as the product over the indecomposable self-covers (`TheLoopsSelfRelationsAreThePrimes`), and the unique reading equal to `completedRiemannZeta` (`TheSpectralPoleReadingIsUnique`). the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved.
-/

import RET.Convergence.RHGaussianMellin
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHArchimedeanWeilTerm

open Complex MeasureTheory RET.Convergence.RHGaussianMellin

/-! ## The archimedean Weil term is the log-derivative of the native Gaussian Mellin -/

/-- **REAL — the archimedean Weil term = `logDeriv` of the Gaussian's zeta integral.** For
`Re s > 0`, `logDeriv Γ_ℝ(s) = logDeriv (mellin e^{−πx²}) (s)`. Since `Γ_ℝ = 2·mellin(gaussian)`
(`RHGaussianMellin.Gammaℝ_eq_two_mul_mellin_gaussian`) and `logDeriv` annihilates the constant `2`,
the archimedean Euler factor's log-derivative — the archimedean Weil term — is exactly the
log-derivative of the self-dual Gaussian's Mellin transform. The archimedean term is fully native. -/
theorem logDeriv_Gammaℝ_eq_logDeriv_mellin_gaussian {s : ℂ} (hs : 0 < s.re) :
    logDeriv Gammaℝ s = logDeriv (mellin gaussianC) s := by
  -- Γ_ℝ =ᶠ 2 · mellin gaussian near s (the half-plane Re > 0 is open)
  have hev : Gammaℝ =ᶠ[nhds s] fun z => 2 * mellin gaussianC z := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact Gammaℝ_eq_two_mul_mellin_gaussian hz
  -- logDeriv respects the eventual equality, then kills the constant 2
  have e1 : logDeriv Gammaℝ s = logDeriv (fun z => 2 * mellin gaussianC z) s := by
    rw [logDeriv_apply, logDeriv_apply, hev.eq_of_nhds, hev.deriv_eq]
  rw [e1]
  exact logDeriv_const_mul s 2 (by norm_num)

/-! ## R-α verification

1. **REAL (0-sorry, new).** `logDeriv_Gammaℝ_eq_logDeriv_mellin_gaussian`: the archimedean Weil
   term `logDeriv Γ_ℝ` equals `logDeriv (mellin gaussian)` (`Re s > 0`), via the eventual equality
   `Γ_ℝ = 2·mellin(gaussian)` on the open half-plane and `logDeriv_const_mul` killing the `2`.

2. **What this establishes.** The archimedean Weil term is fully native — three native faces:
   `logDeriv Γ_ℝ = logDeriv Λ − logDeriv ζ` (the missing summand, `RHArchimedeanFactor`)
   `= logDeriv (mellin gaussian)` (the self-dual Gaussian's zeta integral, here + `RHGaussianMellin`).
   With the continuous Plancherel (`RHContinuousPlancherelLift`) and the self-relation positivity
   (`RHWeilTermSelfRelation`, `RHCrossRelationDefiniteness`), every archimedean ingredient is shipped.

3. **RESIDUAL (the analytic frontier, NOT proven).** The explicit-formula identity that pairing
   `logDeriv Γ_ℝ` against the test function (on `Re s = 1/2`, via Plancherel) equals `∫‖ĝ‖²` — the
   Riemann–Weil explicit formula's archimedean term (contour integration / digamma `Γ'/Γ`), not in
   Mathlib, genuine deep analytic number theory. The POSITIVITY RH needs is shipped; the IDENTITY is
   the frontier. Does NOT prove RH.
-/

#print axioms logDeriv_Gammaℝ_eq_logDeriv_mellin_gaussian

end RET.Convergence.RHArchimedeanWeilTerm
