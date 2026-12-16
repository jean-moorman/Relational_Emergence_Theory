/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.HadamardPoleSum — the pole-sum: `logDeriv ∏_ρ (1−z/ρ)e^{z/ρ}
  = ∑_ρ [1/(s−ρ) + 1/ρ]`.

The summation step of the R4.a closure. The genus-1 Hadamard product of the
completed ζ is `Λ₀(s) = e^{a+bs} ∏_ρ (1 − s/ρ) e^{s/ρ}` (genus exactly 1 —
`RHHadamardOrderExactlyOne`). Its logarithmic derivative — the drum `ζ′/ζ` — is
the **pole-sum** `b + ∑_ρ [1/(s−ρ) + 1/ρ]`: each zero contributes the simple pole
`1/(s−ρ)` (the local explicit formula, `GlobalExplicitFormulaPoleZero`) plus the
genus-1 convergence term `1/ρ` (from the factor `e^{s/ρ}`, the archimedean "+1").

This module ships that identity for the **Hadamard product over any finite set of
zeros** (`hadamard_poleSum`): the log-derivative of the genus-1 partial product is
exactly the pole-sum. The per-factor computation `logDeriv_hadamardFactor`
(`logDeriv (1 − z/ρ)e^{z/ρ} = 1/(s−ρ) + 1/ρ`) is the genus-1 building block; the
finite-product sum is `logDeriv_prod`. This is "the pole-sum is −ζ′/ζ" at the
structural level — each zero's pole + convergence term, assembled.

## What this gives, and the named residual

The pole-sum identity itself is now a theorem (0-sorry): the drum of any genus-1
canonical product is the sum of its zeros' simple poles plus the genus-1 terms. To
land it on the actual `−ζ′/ζ`, three classical analytic inputs remain (each named,
none in Mathlib, all RET-native in framing — realization, not import):
  · the **Hadamard factorization** `Λ₀ = e^{a+bs} ∏_ρ (1−s/ρ)e^{s/ρ}` (entire
    order-1 ⟹ canonical product; needs the zero-density input below);
  · the **density** `N(T) ∼ T log T` (the Γ_ℝ Stirling winding,
    `RHZeroCountingWinding` skeleton) — fixes genus exactly 1
    (`RHHadamardOrderExactlyOne`);
  · **Weil's criterion** (positivity of the explicit-formula form ⟹ no off-line
    zeros), whose structural forcing is shipped (`RHGlobalWeilPositivity`:
    off-line ⟹ energy > 0, energy 0 ⟹ on-line) against the automatic positivity
    (`weilFormGNS_nonneg`).

The pole-sum (this module) is the bridge between the per-zero poles
(`GlobalExplicitFormulaPoleZero`) and the summed drum that the Weil functional
controls.

## R-α verification: see §R-alpha subsection at module bottom
-/

import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.HadamardPoleSum

open Complex

/-! ## §1 — The genus-1 Hadamard factor and its log-derivative -/

/-- The **genus-1 Hadamard factor** at a zero `ρ`: `(1 − z/ρ) · e^{z/ρ}`. The
canonical product `∏_ρ (1 − z/ρ)e^{z/ρ}` is the genus-1 (order-1) entire function
with these zeros — the form `RHHadamardOrderExactlyOne` fixes for `Λ₀`. -/
noncomputable def hadamardFactor (ρ : ℂ) : ℂ → ℂ :=
  fun z => (1 - z / ρ) * Complex.exp (z / ρ)

/-- **REAL — the per-factor pole.** The log-derivative of the genus-1 Hadamard
factor is the simple pole plus the genus-1 convergence term:
`logDeriv ((1 − z/ρ)e^{z/ρ}) s = 1/(s − ρ) + 1/ρ`. The `1/(s−ρ)` is the zero's
simple pole (cf. `GlobalExplicitFormulaPoleZero`); the `1/ρ` is the `e^{z/ρ}`
convergence factor (the archimedean "+1"). -/
theorem logDeriv_hadamardFactor (ρ s : ℂ) (hρ : ρ ≠ 0) (hsρ : s ≠ ρ) :
    logDeriv (hadamardFactor ρ) s = 1 / (s - ρ) + 1 / ρ := by
  have hsρ' : s - ρ ≠ 0 := sub_ne_zero.mpr hsρ
  have hρs : ρ - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hsρ)
  have hsub : (1 : ℂ) - s / ρ ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    exact hsρ (by rw [eq_comm, div_eq_one_iff_eq hρ] at h; exact h)
  have he : Complex.exp (s / ρ) ≠ 0 := Complex.exp_ne_zero _
  -- derivatives of the two factors
  have hf' : HasDerivAt (fun z : ℂ => 1 - z / ρ) (-(1 / ρ)) s := by
    have h1 : HasDerivAt (fun z : ℂ => z / ρ) (1 / ρ) s := by
      simpa using (hasDerivAt_id s).div_const ρ
    simpa using (hasDerivAt_const s (1 : ℂ)).sub h1
  have hg' : HasDerivAt (fun z : ℂ => Complex.exp (z / ρ))
      ((1 / ρ) * Complex.exp (s / ρ)) s := by
    have h1 : HasDerivAt (fun z : ℂ => z / ρ) (1 / ρ) s := by
      simpa using (hasDerivAt_id s).div_const ρ
    simpa [mul_comm] using (Complex.hasDerivAt_exp (s / ρ)).comp s h1
  -- the product's derivative
  have hHD : HasDerivAt (fun z : ℂ => (1 - z / ρ) * Complex.exp (z / ρ))
      (-(1 / ρ) * Complex.exp (s / ρ) + (1 - s / ρ) * ((1 / ρ) * Complex.exp (s / ρ))) s :=
    hf'.mul hg'
  show logDeriv (fun z : ℂ => (1 - z / ρ) * Complex.exp (z / ρ)) s = 1 / (s - ρ) + 1 / ρ
  rw [logDeriv_apply, hHD.deriv]
  show (-(1 / ρ) * Complex.exp (s / ρ) + (1 - s / ρ) * ((1 / ρ) * Complex.exp (s / ρ)))
      / ((1 - s / ρ) * Complex.exp (s / ρ)) = 1 / (s - ρ) + 1 / ρ
  field_simp
  ring

/-! ## §2 — The pole-sum over a finite set of zeros -/

/-- **REAL — THE POLE-SUM.** The log-derivative (the drum) of the genus-1 Hadamard
product over any finite set `S` of zeros is the sum of the per-zero poles plus the
genus-1 convergence terms:
  `logDeriv (∏_{ρ∈S} (1 − z/ρ)e^{z/ρ}) s = ∑_{ρ∈S} [1/(s − ρ) + 1/ρ]`.
This is "the pole-sum is −ζ′/ζ" structurally: the drum of the canonical product is
the sum over its zeros of simple poles (the frequency face,
`GlobalExplicitFormulaPoleZero`) plus the order-1 terms. -/
theorem hadamard_poleSum (S : Finset ℂ) (s : ℂ)
    (hρ : ∀ ρ ∈ S, ρ ≠ 0) (hsρ : ∀ ρ ∈ S, s ≠ ρ) :
    logDeriv (fun z => ∏ ρ ∈ S, hadamardFactor ρ z) s
      = ∑ ρ ∈ S, (1 / (s - ρ) + 1 / ρ) := by
  have hne : ∀ ρ ∈ S, hadamardFactor ρ s ≠ 0 := by
    intro ρ hρS
    simp only [hadamardFactor]
    have hsub : (1 : ℂ) - s / ρ ≠ 0 := by
      rw [sub_ne_zero]; intro h
      exact (hsρ ρ hρS) (by rw [eq_comm, div_eq_one_iff_eq (hρ ρ hρS)] at h; exact h)
    exact mul_ne_zero hsub (Complex.exp_ne_zero _)
  have hdiff : ∀ ρ ∈ S, DifferentiableAt ℂ (hadamardFactor ρ) s := by
    intro ρ hρS
    unfold hadamardFactor
    fun_prop
  rw [logDeriv_prod hne hdiff]
  exact Finset.sum_congr rfl (fun ρ hρS =>
    logDeriv_hadamardFactor ρ s (hρ ρ hρS) (hsρ ρ hρS))

/-! ## §R-alpha — R-α verification subsection

1. **REAL (0-sorry).** `logDeriv_hadamardFactor` (the per-factor pole:
   `logDeriv (1 − z/ρ)e^{z/ρ} = 1/(s−ρ) + 1/ρ`, via `logDeriv_mul` + the two
   `HasDerivAt` computations); `hadamard_poleSum` (the drum of the genus-1
   Hadamard product over a finite zero set is the pole-sum, via `logDeriv_prod`).

2. **What this establishes (the summation core).** "The pole-sum is −ζ′/ζ" at the
   structural level: the drum of a genus-1 canonical product is the sum over its
   zeros of simple poles (the frequency face) plus the order-1 convergence terms.
   It bridges the per-zero poles (`GlobalExplicitFormulaPoleZero`) and the summed
   drum that the Weil functional controls (`RHGlobalWeilPositivity`).

3. **RESIDUAL (named — classical analytic inputs, NOT walls).** To land the
   pole-sum on the actual `−ζ′/ζ`: the Hadamard factorization `Λ₀ = e^{a+bs}∏…`
   (entire order-1 ⟹ canonical product), the density `N(T) ∼ T log T` (the Γ_ℝ
   Stirling winding, `RHZeroCountingWinding`), and Weil's criterion (positivity ⟹
   no off-line zeros, structural forcing shipped in `RHGlobalWeilPositivity`
   against `weilFormGNS_nonneg`). None in Mathlib; RET-native in framing
   (order-1 = the trace/entropy structure); realization, not import.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** Via `logDeriv_mul`,
   `logDeriv_prod`, `HasDerivAt`, `Complex.exp_ne_zero`, `field_simp`/`ring`.
   `#print axioms` guard below.
-/

#print axioms logDeriv_hadamardFactor

#print axioms hadamard_poleSum

end RET.Convergence.HadamardPoleSum
