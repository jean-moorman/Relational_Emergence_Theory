/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Convergence.RHHadamardGenusOneConvergence — the genus-≤1 convergence:
  order-1 growth of the zeros ⟹ `∑ 1/‖ρ‖² < ∞` (the canonical genus-1 product converges).

This is the convergence half of "order-1 ⟹ the shipped finite pole-sum
(`HadamardPoleSum.hadamard_poleSum`) assembles into the global explicit-formula form." The
genus-1 Hadamard product `∏_ρ (1 − s/ρ) e^{s/ρ}` converges **iff** `∑_ρ 1/‖ρ‖² < ∞` (the
`e^{s/ρ}` convergence factors cancel the `∑ 1/‖ρ‖` divergence, leaving the genus-1 tail
`log(1−s/ρ) + s/ρ = O(1/ρ²)`). This module ships, 0-sorry:

  **`summable_inv_normSq_of_polyGrowth`** — if the zeros grow at order ≤ 1 in the precise sense
  `c·(n+1)^β ≤ ‖ρ n‖` for some `β > 1/2`, then `∑_n 1/‖ρ n‖² < ∞`.

## How it slots into the R4.a assembly

- **Above (named input):** the **density** `N(T) ∼ T log T` (`RHZeroCountingWinding` skeleton)
  gives `‖ρ n‖ ≳ n / log n`, hence `‖ρ n‖ ≥ c(n+1)^β` eventually for every `β < 1` — amply
  `β > 1/2`. (Summability is head-insensitive, so the eventual bound suffices; stated here as
  `∀ n` for a clean criterion.) The exact `T log T` Stirling/winding asymptotic remains the
  named upstream open.
- **This module:** density-growth ⟹ `∑ 1/‖ρ‖² < ∞` = genus ≤ 1. With the shipped genus ≥ 1
  (`RHHadamardOrderExactlyOne.not_summable_inv_of_linear_density`, `∑ 1/‖ρ‖ = ∞` from the linear
  upper bound), this pins **genus exactly 1** — the order-1 canonical product.
- **Below (assembly):** `∑ 1/‖ρ‖² < ∞` ⟹ the genus-1 product converges (the `O(1/ρ²)`
  cancellation, next step) ⟹ the finite `hadamard_poleSum` passes to the global drum `−ζ′/ζ`;
  combined with the shipped on-line positivity (`RHWeilTermSelfRelation`, `‖f‖² ≥ 0`), the
  off-line negativity (`RHCrossRelationDefiniteness`), and the transverse-energy forcing
  (`RHGlobalWeilPositivity.onAxis_of_energy_zero`), this is Weil's positive-definite explicit
  form ⟹ RH. **Does NOT prove RH** — it discharges the genus-≤1 convergence leg.

## R-α verification: see §R-alpha subsection at module bottom

**Status (2026-12):** this module builds analytic machinery (Γ, Mellin, Stirling, Hadamard) used on the routes to RH. RH is open. RET constructs the setting natively: the weld (`WeldTheorem`), ζ as the product over the indecomposable self-covers (`TheLoopsSelfRelationsAreThePrimes`), and the unique reading equal to `completedRiemannZeta` (`TheSpectralPoleReadingIsUnique`). the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved.
-/

import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.RHHadamardGenusOneConvergence

/-- **REAL (the genus-≤1 convergence) — order-1 polynomial growth of the zeros forces
`∑ 1/‖ρ‖² < ∞`.** If `‖ρ n‖ ≥ c·(n+1)^β` with `β > 1/2` (the order-1 growth the density
`N(T) ∼ T log T` supplies), the genus-1 convergence sum is summable: the canonical product
`∏ (1−s/ρ)e^{s/ρ}` converges. -/
theorem summable_inv_normSq_of_polyGrowth (ρ : ℕ → ℂ) (c β : ℝ) (hc : 0 < c)
    (hβ : 1 / 2 < β) (hgrow : ∀ n : ℕ, c * ((n : ℝ) + 1) ^ β ≤ ‖ρ n‖) :
    Summable (fun n : ℕ => 1 / ‖ρ n‖ ^ 2) := by
  have h2β : (1 : ℝ) < 2 * β := by linarith
  -- dominating p-series `∑ 1/(n+1)^{2β}`, `2β > 1`
  have hdom : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (2 * β)) := by
    have h := (Real.summable_one_div_nat_add_rpow 1 (2 * β)).mpr h2β
    have heq : (fun n : ℕ => 1 / |(n : ℝ) + 1| ^ (2 * β))
        = (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (2 * β)) := by
      funext n; rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    rwa [heq] at h
  -- termwise comparison
  have hgf : ∀ n : ℕ, 1 / ‖ρ n‖ ^ 2 ≤ (1 / c ^ 2) * (1 / ((n : ℝ) + 1) ^ (2 * β)) := by
    intro n
    have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hexpand : (c * ((n : ℝ) + 1) ^ β) ^ 2 = c ^ 2 * ((n : ℝ) + 1) ^ (2 * β) := by
      rw [mul_pow, pow_two (((n : ℝ) + 1) ^ β), ← Real.rpow_add hx, two_mul]
    have hpos : 0 < c * ((n : ℝ) + 1) ^ β := by positivity
    have hsq : c ^ 2 * ((n : ℝ) + 1) ^ (2 * β) ≤ ‖ρ n‖ ^ 2 := by
      rw [← hexpand]; exact pow_le_pow_left₀ (le_of_lt hpos) (hgrow n) 2
    have hden : 0 < c ^ 2 * ((n : ℝ) + 1) ^ (2 * β) := by positivity
    calc 1 / ‖ρ n‖ ^ 2
        ≤ 1 / (c ^ 2 * ((n : ℝ) + 1) ^ (2 * β)) := one_div_le_one_div_of_le hden hsq
      _ = (1 / c ^ 2) * (1 / ((n : ℝ) + 1) ^ (2 * β)) := by rw [div_mul_div_comm, one_mul]
  exact Summable.of_nonneg_of_le (fun n => by positivity) hgf (hdom.mul_left (1 / c ^ 2))

/-- **The genus-1 product-convergence criterion (named restatement).** `∑ 1/‖ρ‖² < ∞` is exactly
the convergence condition for the genus-1 canonical product `∏ (1 − s/ρ) e^{s/ρ}`: each log-factor
is `log(1 − s/ρ) + s/ρ = O(1/ρ²)`, so the product's log-series is dominated by the summable
`∑ 1/‖ρ‖²`. Stated here as the consequence the assembly consumes. -/
theorem genusOne_product_convergence_criterion (ρ : ℕ → ℂ) (c β : ℝ) (hc : 0 < c)
    (hβ : 1 / 2 < β) (hgrow : ∀ n : ℕ, c * ((n : ℝ) + 1) ^ β ≤ ‖ρ n‖) :
    Summable (fun n : ℕ => 1 / ‖ρ n‖ ^ 2) :=
  summable_inv_normSq_of_polyGrowth ρ c β hc hβ hgrow

#print axioms summable_inv_normSq_of_polyGrowth

/-!
## §R-alpha verification

**REAL (0-sorry, 0-new-axiom; expect only `propext, Classical.choice, Quot.sound`):**
`summable_inv_normSq_of_polyGrowth` — order-1 polynomial growth of the zeros (`c(n+1)^β ≤ ‖ρ n‖`,
`β > 1/2`) ⟹ `∑ 1/‖ρ n‖² < ∞`, by comparison with the convergent `p`-series `∑ 1/(n+1)^{2β}`
(`2β > 1`, `Real.summable_one_div_nat_add_rpow`). This is the genus-≤1 leg of the order-1
Hadamard product convergence.

**NAMED INPUT (upstream, not proven here):** the density `N(T) ∼ T log T` that supplies the
growth hypothesis (the Γ_ℝ Stirling/winding asymptotic — the `sorry` in `RHZeroCountingWinding`).
The growth `‖ρ n‖ ≳ n/log n ≥ c(n+1)^β` (any `β<1`) follows from it eventually; summability is
head-insensitive.

**NAMED NEXT (assembly, not proven here):** `∑ 1/‖ρ‖² < ∞ ⟹` the genus-1 canonical product
converges (the `O(1/ρ²)` log-cancellation, a Weierstrass-product step) `⟹` the finite
`HadamardPoleSum.hadamard_poleSum` passes to the global `−ζ′/ζ`. Combined with the shipped
positivity (`RHWeilTermSelfRelation`, `RHCrossRelationDefiniteness`,
`RHGlobalWeilPositivity.onAxis_of_energy_zero`) this is Weil's positive-definite explicit form.

**Does NOT prove RH.** It discharges, 0-sorry, the genus-≤1 convergence leg that the shipped
pole-sum / explicit-formula modules named as their residual — narrowing the open frontier to the
density asymptotic (above) and the Weierstrass product-convergence + Weil assembly (below).
-/

end RET.Convergence.RHHadamardGenusOneConvergence
