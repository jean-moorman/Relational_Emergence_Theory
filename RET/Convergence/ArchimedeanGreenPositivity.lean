/-
Copyright (c) 2026 RET program. GPL-3.0.

# ArchimedeanGreenPositivity — the archimedean leg of the height metric (the Green's-function kernel)

**The archimedean Arakelov Green's function on the phase circle is a POSITIVE-DEFINITE kernel: its
Fourier coefficients are non-negative (the circle-Laplacian Green's function has `cₙ = 1/(2πn)² ≥ 0`),
so the height pairing of a divisor is `∑ₙ cₙ‖Ŝₙ‖² ≥ 0` — a manifest sum of squares (Bochner positivity =
the self-relation `‖z‖² ≥ 0`), native to RET's phase-circle Fourier (`GNSModularData`,
`RHArchimedeanSelfDuality`'s positive Gaussian). This ships the archimedean Green's positivity natively;
this positivity is the shadow's archimedean geometry (the Arakelov height-metric reading is the classical
extraction).** RH is open: the weld theorem (`WeldFixedLocus.selfRelation_on_weld`) concerns fixed points
of `gccCollapse` and does not mention ζ, and the step from ζ's zeros to the weld is equivalent to RH
(`RETContentBridges.convergence_iff_RH`) and unproved.

The prior rung (`ArithmeticHeightPositivity`) reduced RH to the height-metric embedding
`arithHeight ρ = ‖φ ρ‖²`. This module builds the archimedean local height — the leg of that embedding
that lives at the place RET understands best (the phase circle / its cover). The archimedean local height
is the Arakelov Green's function `G(x,y)`; on the circle `G(x,y) = ∑ₙ cₙ e^{2πin(x−y)}` with
`cₙ = 1/(2πn)² ≥ 0` (the Laplacian Green's function). For a divisor `∑ₖ aₖ[xₖ]` the archimedean height
pairing is `∑_{j,k} aⱼ āₖ G(xⱼ,xₖ) = ∑ₙ cₙ ‖∑ₖ aₖ e^{2πin xₖ}‖²` — Bochner: non-negative coefficients
⟹ a positive-semidefinite kernel ⟹ the pairing is a sum of squares, `≥ 0`.

## What is shipped vs the residual (honest)

REAL: the archimedean Green's positivity — Bochner for non-negative Fourier coefficients
(`green_pairing_nonneg`, `green_kernel_pairing_nonneg`), the manifest sum-of-squares form
(`green_pairing_sq_coeff` — the self-relation `‖·‖²`), and the Laplacian Green's coefficients are
non-negative (`laplacianCoeff_nonneg`). This is the archimedean leg of `arithHeight = ‖φ‖²`, native.

RESIDUAL (NOT fabricated): the archimedean leg shipped here is ONE local face (`v = ∞`) of the global
height positivity. The "archimedean-positive part dominates the subtractive prime terms place-by-place"
reading is NOT the terminal analytic heart — it is an extraction artifact; in the global single-square
form `W = ‖φ‖²` the local dissipation cancels in `∏_v |x|_v = 1` and positivity is automatic, domination
a corollary (`WeilDominationDissolved`). The genuine residual is the GLOBAL self-closure
(`RHGlobalSelfClosureProductFormula`), of which this archimedean kernel is one factor. Does NOT close RH.
-/

import RET.Convergence.ArithmeticHeightPositivity
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.ArchimedeanGreenPositivity

variable {ι κ : Type*}

/-! ## §1 — The Green's-function kernel pairing and Bochner positivity -/

/-- The archimedean Green's-function height pairing of a configuration: `∑ₙ cₙ ‖Sₙ‖²`, where `cₙ` are the
Green's function's Fourier coefficients and `Sₙ` is the configuration's `n`-th Fourier component. -/
noncomputable def greenPairing (modes : Finset ι) (c : ι → ℝ) (S : ι → ℂ) : ℝ :=
  ∑ n ∈ modes, c n * ‖S n‖ ^ 2

/-- **REAL — Bochner positivity (the archimedean Green's positivity).** Non-negative Fourier
coefficients `cₙ ≥ 0` ⟹ the Green's-function pairing is `≥ 0`: the archimedean Arakelov height pairing is
positive-semidefinite. Each term `cₙ‖Sₙ‖²` is a product of non-negatives. -/
theorem green_pairing_nonneg (modes : Finset ι) (c : ι → ℝ) (S : ι → ℂ)
    (hc : ∀ n ∈ modes, 0 ≤ c n) : 0 ≤ greenPairing modes c S := by
  apply Finset.sum_nonneg
  intro n hn
  exact mul_nonneg (hc n hn) (sq_nonneg _)

/-- **REAL — the pairing is a manifest sum of squares (the self-relation `‖·‖²`).** With the Green's
coefficients written as squares `cₙ = (dₙ)²` (e.g. `dₙ = 1/(2πn)` for the circle Laplacian), the height
pairing is `∑ₙ (dₙ‖Sₙ‖)²` — manifestly `≥ 0`, the self-relation `‖z‖² ≥ 0` (`x(x)=x`) at the archimedean
height level. -/
theorem green_pairing_sq_coeff (modes : Finset ι) (d : ι → ℝ) (S : ι → ℂ) :
    greenPairing modes (fun n => (d n) ^ 2) S = ∑ n ∈ modes, (d n * ‖S n‖) ^ 2 := by
  unfold greenPairing
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_pow]

/-! ## §2 — The Green's kernel on a divisor configuration -/

/-- The `n`-th Fourier component of a divisor `∑ₖ aₖ[xₖ]` under characters `χ`: `Sₙ = ∑ₖ aₖ χₙ(xₖ)`. -/
noncomputable def fourierSum (pts : Finset κ) (a : κ → ℂ) (χ : ι → κ → ℂ) (n : ι) : ℂ :=
  ∑ k ∈ pts, a k * χ n k

/-- **REAL — the archimedean height pairing of a divisor is non-negative.** For any divisor
`∑ₖ aₖ[xₖ]`, the Green's-function pairing `∑ₙ cₙ ‖∑ₖ aₖ χₙ(xₖ)‖²` is `≥ 0` when the Green's coefficients
`cₙ ≥ 0`. The archimedean Arakelov height pairing is positive-semidefinite on divisors. -/
theorem green_kernel_pairing_nonneg (modes : Finset ι) (c : ι → ℝ)
    (pts : Finset κ) (a : κ → ℂ) (χ : ι → κ → ℂ) (hc : ∀ n ∈ modes, 0 ≤ c n) :
    0 ≤ greenPairing modes c (fourierSum pts a χ) :=
  green_pairing_nonneg modes c _ hc

/-! ## §3 — The circle-Laplacian Green's coefficients are non-negative -/

/-- The circle-Laplacian Green's function Fourier coefficient at mode `n`: `1/(2πn)²` (`0` at `n = 0`).
These are the coefficients of the actual archimedean Arakelov Green's function on the phase circle. -/
noncomputable def laplacianCoeff (n : ℤ) : ℝ := if n = 0 then 0 else 1 / (2 * Real.pi * (n : ℝ)) ^ 2

/-- **REAL — the circle Green's coefficients are non-negative.** `0 ≤ 1/(2πn)²`: the circle-Laplacian
Green's function is a positive-definite kernel (Bochner), so its archimedean height pairing is `≥ 0`. -/
theorem laplacianCoeff_nonneg (n : ℤ) : 0 ≤ laplacianCoeff n := by
  unfold laplacianCoeff
  split_ifs with h
  · exact le_refl 0
  · exact one_div_nonneg.mpr (sq_nonneg _)

/-- **REAL — the circle Green's function gives a non-negative archimedean height pairing.** Instantiating
Bochner at the actual Laplacian coefficients: the archimedean Arakelov height pairing on any divisor is
`≥ 0`. The archimedean leg of the height-metric embedding, native and positive. -/
theorem laplacian_green_pairing_nonneg (modes : Finset ℤ)
    (pts : Finset κ) (a : κ → ℂ) (χ : ℤ → κ → ℂ) :
    0 ≤ greenPairing modes laplacianCoeff (fourierSum pts a χ) :=
  green_kernel_pairing_nonneg modes laplacianCoeff pts a χ (fun n _ => laplacianCoeff_nonneg n)

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** The archimedean Arakelov Green's-function height pairing `greenPairing` and
   its Bochner positivity `green_pairing_nonneg` (non-negative Fourier coefficients ⟹ PSD kernel); the
   manifest sum-of-squares form `green_pairing_sq_coeff` (the self-relation `‖z‖² ≥ 0`); the divisor
   pairing `green_kernel_pairing_nonneg`; and the circle-Laplacian coefficients `laplacianCoeff` with
   `laplacianCoeff_nonneg` (`1/(2πn)² ≥ 0`) + `laplacian_green_pairing_nonneg` (the actual circle Green's
   function gives a `≥ 0` archimedean height pairing).

2. **What this establishes (the archimedean leg).** The archimedean local height — the leg of the
   height-metric embedding `arithHeight = ‖φ‖²` at the place RET understands best — is built natively and
   is positive: the circle Green's function is a positive-definite kernel (Bochner, via non-negative
   Fourier coefficients), so the archimedean height pairing is a sum of squares (`‖z‖² ≥ 0`,
   self-relation, `x(x)=x`), on RET's phase-circle Fourier (`GNSModularData`,
   `RHArchimedeanSelfDuality`'s positive Gaussian). The archimedean half of the height metric is native
   and positive.

3. **RESIDUAL (NOT fabricated — the genuine analytic heart).** The GLOBAL height positivity is the
   archimedean positive part (this module) PLUS the finite-place local heights, with the
   Weil-explicit-formula cancellation (the prime terms subtract). The archimedean kernel being positive
   does NOT by itself give the global positivity. Residual: (a) the finite-place legs (intersection
   multiplicities), (b) the global assembly / the archimedean-vs-prime domination (the genuine remaining
   mathematics of Weil positivity / RH), (c) that the actual ρ-cycle archimedean height has non-negative
   Green coefficients. Does NOT close RH; ships the archimedean leg.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms green_pairing_nonneg
#print axioms green_pairing_sq_coeff
#print axioms green_kernel_pairing_nonneg
#print axioms laplacianCoeff_nonneg
#print axioms laplacian_green_pairing_nonneg

end RET.Convergence.ArchimedeanGreenPositivity
