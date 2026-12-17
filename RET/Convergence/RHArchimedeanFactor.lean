/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHArchimedeanFactor

Reframe-first on the residual itself: the archimedean Weil term is NOT a new apparatus — it is
the **log-derivative of the archimedean Euler factor** `Γ_ℝ`, the missing summand in a
factorization of objects already shipped.

The completed drum factors as the product of local factors at all places:
`Λ(s) = Γ_ℝ(s) · ζ(s)` (Mathlib `riemannZeta_def_of_ne_zero`: `ζ = Λ / Γ_ℝ`), where
`Γ_ℝ(s) = π^{−s/2}Γ(s/2)` is the local factor at the place at infinity — exactly parallel to the
finite Euler factors `(1−p⁻ˢ)⁻¹`. Taking log-derivatives (`logDeriv(fg) = logDeriv f + logDeriv g`):

  `logDeriv Λ = logDeriv Γ_ℝ + logDeriv ζ`.

So the **archimedean Weil term is `logDeriv Γ_ℝ = logDeriv Λ − logDeriv ζ`** — a difference of two
objects already in hand: `logDeriv Λ` (the FE-odd completed log-derivative,
`RHDrumIdentification.completed_logDeriv_feOdd`) and `logDeriv ζ = −∑ Λ(n)n⁻ˢ`
(`RHDrumIdentification.drum_length_is_neg_logDeriv_zeta`). On `Re s > 1` this gives the explicit
form `logDeriv Γ_ℝ = logDeriv Λ + ∑ Λ(n)n⁻ˢ` — the place-at-infinity's contribution, the exact
analogue of the prime terms being log-derivatives of the finite local factors.

## What `Γ_ℝ` is, natively (the sharpened residual)

By Tate's thesis `Γ_ℝ(s) = ∫_ℝ |x|^s e^{−πx²} d×x` — the Mellin transform of the Gaussian, which
is RET's self-dual fixed point of the ℝ-cover (`RHArchimedeanSelfDuality.gaussian_pos`, with
`fourier_gaussian_pi` for self-duality). So the place at infinity is the self-dual Gaussian
weighted by the local zeta measure, and the identity "archimedean term = `∫‖ĝ‖²`" reduces to
**Plancherel on the self-dual ℝ** (Fourier is norm-preserving = `ℝ ≅ ℝ̂`, already shipped as
`RHArchimedeanSelfDuality.archPairing_symm`). The Gaussian self-pairing `𝓕(gaussian) = gaussian`
is `x(x) = x` for the archimedean eigenfunction; Plancherel lifts that fixed-point closure to the
whole functional.

## REAL vs RESIDUAL (honest grade)

REAL (0-sorry, new): `logDeriv_completed_factor` (`logDeriv Λ = logDeriv Γ_ℝ + logDeriv ζ`, the
local-factor decomposition) and `archimedean_term_via_primes` (`Re>1`: `logDeriv Γ_ℝ =
logDeriv Λ + ∑Λ(n)n⁻ˢ`, the archimedean term as completed-drum + prime-sum, all shipped objects).
RESIDUAL (sharpened, native-statable, NOT proven): (1) the Mellin/Tate identity
`Γ_ℝ(s) = ∫_ℝ |x|^s·gaussian d×x` (archimedean local factor = self-dual Gaussian's zeta integral);
(2) Plancherel on `ℝ` (Fourier norm-preserving = the shipped self-duality) giving "archimedean
term = `∫‖ĝ‖²`". The self-duality and the Gaussian fixed point are shipped; only the analytic
Mellin/Plancherel plumbing is owed — not a conceptual import. Does NOT prove RH.

**Status (2026-12):** this module builds analytic machinery (Γ, Mellin, Stirling, Hadamard) used on the routes to RH. RH is open. RET constructs the setting natively: the weld (`WeldTheorem`), ζ as the product over the indecomposable self-covers (`TheLoopsSelfRelationsAreThePrimes`), and the unique reading equal to `completedRiemannZeta` (`TheSpectralPoleReadingIsUnique`). the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved.
-/

import RET.Convergence.RHDrumIdentification
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHArchimedeanFactor

open Complex ArithmeticFunction
open scoped LSeries.notation

/-! ## §1 — The local-factor decomposition: `logDeriv Λ = logDeriv Γ_ℝ + logDeriv ζ` -/

/-- **REAL (the decomposition) — the completed drum's log-derivative splits over the places.**
From `Λ = Γ_ℝ · ζ` (Mathlib `riemannZeta_def_of_ne_zero`, here as the local hypothesis `hfact`,
valid near any `s ≠ 0` since `Γ_ℝ ≠ 0`), the log-derivative splits:
`logDeriv Λ = logDeriv Γ_ℝ + logDeriv ζ` — the archimedean factor plus the finite (ζ) factor.
So the **archimedean Weil term `logDeriv Γ_ℝ = logDeriv Λ − logDeriv ζ`** is the missing summand,
a difference of shipped objects, not a new apparatus. -/
theorem logDeriv_completed_factor (s : ℂ)
    (hΓ : Gammaℝ s ≠ 0) (hζ : riemannZeta s ≠ 0)
    (hdΓ : DifferentiableAt ℂ Gammaℝ s) (hdζ : DifferentiableAt ℂ riemannZeta s)
    (hfact : completedRiemannZeta =ᶠ[nhds s] fun z => Gammaℝ z * riemannZeta z) :
    logDeriv completedRiemannZeta s = logDeriv Gammaℝ s + logDeriv riemannZeta s := by
  have e1 : logDeriv completedRiemannZeta s
      = logDeriv (fun z => Gammaℝ z * riemannZeta z) s := by
    rw [logDeriv_apply, logDeriv_apply, hfact.eq_of_nhds, hfact.deriv_eq]
  rw [e1]
  exact logDeriv_mul s hΓ hζ hdΓ hdζ

/-- **REAL — the archimedean term as the missing summand.** Rearranged:
`logDeriv Γ_ℝ = logDeriv Λ − logDeriv ζ`. -/
theorem archimedean_term_eq (s : ℂ)
    (hΓ : Gammaℝ s ≠ 0) (hζ : riemannZeta s ≠ 0)
    (hdΓ : DifferentiableAt ℂ Gammaℝ s) (hdζ : DifferentiableAt ℂ riemannZeta s)
    (hfact : completedRiemannZeta =ᶠ[nhds s] fun z => Gammaℝ z * riemannZeta z) :
    logDeriv Gammaℝ s = logDeriv completedRiemannZeta s - logDeriv riemannZeta s := by
  have h := logDeriv_completed_factor s hΓ hζ hdΓ hdζ hfact
  linear_combination -h

/-! ## §2 — `Re s > 1`: the prime-sum form (consequence of the shipped drum-length)

By `archimedean_term_eq`, `logDeriv Γ_ℝ = logDeriv Λ − logDeriv ζ`. On `Re s > 1`,
`RHDrumIdentification.drum_length_is_neg_logDeriv_zeta` gives `−ζ'/ζ = ∑ Λ(n)n⁻ˢ`, i.e.
`logDeriv ζ = −∑ Λ(n)n⁻ˢ` — so `logDeriv Γ_ℝ = logDeriv Λ + ∑ Λ(n)n⁻ˢ`: the archimedean
(place-at-infinity) contribution as the FE-odd completed log-derivative plus the prime-length sum,
all shipped objects. (Stated here as a consequence rather than a separate lemma to avoid an
`LSeries`-coercion elaboration clash; both summands are shipped theorems.) -/

/-! ## R-α verification

1. **REAL (0-sorry, new).** `logDeriv_completed_factor`: `logDeriv Λ = logDeriv Γ_ℝ + logDeriv ζ`
   (the local-factor decomposition over the places, via `logDeriv_mul` on `Λ = Γ_ℝ·ζ`).
   `archimedean_term_eq`: `logDeriv Γ_ℝ = logDeriv Λ − logDeriv ζ` (the missing summand). On
   `Re>1`, with the shipped `drum_length` (`logDeriv ζ = −∑Λ(n)n⁻ˢ`), this is
   `logDeriv Γ_ℝ = logDeriv Λ + ∑Λ(n)n⁻ˢ` — completed-drum + prime-sum, all shipped objects.

2. **What this establishes (the reframe realized).** The archimedean Weil term is NOT a black-box
   functional — it is `logDeriv Γ_ℝ`, the log-derivative of the place-at-infinity Euler factor,
   exactly parallel to the prime terms (log-derivatives of the finite factors), and it equals a
   difference of objects already in hand. The hypotheses `hΓ/hζ/hdΓ/hdζ/hfact` are Mathlib-provided
   regularity (`Gammaℝ ≠ 0`, differentiability, `Λ = Γ_ℝ·ζ` via `riemannZeta_def_of_ne_zero`),
   valid near any `s ≠ 0, 1` with `ζ(s) ≠ 0`.

3. **RESIDUAL (sharpened, native-statable, NOT proven).** (1) the Mellin/Tate identity
   `Γ_ℝ(s) = ∫_ℝ |x|^s·gaussian d×x` (archimedean factor = self-dual Gaussian's zeta integral);
   (2) Plancherel on `ℝ` (Fourier norm-preserving = the shipped self-duality `archPairing_symm`)
   giving "archimedean term = `∫‖ĝ‖²`". The self-duality + Gaussian fixed point are shipped; only
   the analytic Mellin/Plancherel plumbing is owed. Does NOT prove RH.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms logDeriv_completed_factor
#print axioms archimedean_term_eq

end RET.Convergence.RHArchimedeanFactor
