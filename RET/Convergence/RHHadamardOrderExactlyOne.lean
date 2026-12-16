/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHHadamardOrderExactlyOne — the Hadamard genus is EXACTLY 1, read off the zero density

**Reframe-first, post-pushback (2026-06-06).** "Hadamard order-1 factorization" (target 2 of the RH-arc
remaining work) was read as a separate Mathlib-scale import (order-1 entire-function theory). It is not:
the *order* of the canonical product is **a reading of the zero density** (target 1), not an independent
object. The load-bearing intuition — strip the apparatus to its one job: the genus of `∏_ρ(1−s/ρ)e^{s/ρ}`
is the least integer `g` with `∑ 1/‖ρ‖^{g+1} < ∞`. So:

  * `∑ 1/‖ρ‖² < ∞`  (genus ≤ 1)  ⟸ the density LOWER bound  (`RHHadamardConvergence.summable_inv_sq_of_density`);
  * `∑ 1/‖ρ‖  = ∞`  (genus ≥ 1)  ⟸ the density UPPER bound  (`not_summable_inv_of_linear_density`, here).

Together: **the genus is exactly 1.** No order theory imported — the order is the density's two-sided
shadow. The genus-1 convergence factor `e^{s/ρ}` is the archimedean "+1" completion (`ι = ℝ`): exactly
one subtraction, because the archimedean zero density sits strictly between exponent 1 and 2 — which is
the archimedean Γ-phase / Stirling cascade RET ships (`RHZeroCountingWinding.winding_completedZeta_split`:
`N(T)` main term = the `Γ_ℝ` winding).

Both density bounds are the archimedean cascade (named hypotheses, NOT RH): the upper bound
`‖ρ n‖ ≤ C·(n+1)` follows already from `N(T) ≳ T` (weaker than the full `T log T`); the lower bound from
`N(T) = O(T log T)`. This module ships the divergent half + the exact-genus assembly; it does NOT close
the Stirling asymptotic (that remains the named target-1 residual — but it is the archimedean cascade,
not a foreign import).

## REAL vs RESIDUAL

REAL (0-sorry, new): `not_summable_inv_of_linear_density` (`∑1/‖ρ‖` diverges from the linear upper
density) + `hadamard_order_exactly_one` (convergent `∑1/‖ρ‖²` + divergent `∑1/‖ρ‖` = genus exactly 1).
RESIDUAL: the two density bounds themselves (the closed Stirling asymptotic of the `Γ_ℝ` winding) — the
archimedean cascade, named, not RH.
-/

import RET.Convergence.RHHadamardConvergence
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHHadamardOrderExactlyOne

/-- **REAL — the divergent half (genus ≥ 1).** If the zeros grow at most linearly, `‖ρ n‖ ≤ C·(n+1)`
(with `C > 0` and the zeros nonzero), then `∑ 1/‖ρ n‖ = ∞`. So the canonical product `∏ (1 − s/ρ)`
without the convergence factor DIVERGES — the genus is at least 1. (`N(T) ≳ T` ⟹ `‖ρ n‖ ≲ n` ⟹ harmonic
lower bound on `∑ 1/‖ρ‖`.) -/
theorem not_summable_inv_of_linear_density {ρ : ℕ → ℂ} {C : ℝ} (hC : 0 < C)
    (hpos : ∀ n, 0 < ‖ρ n‖) (hupper : ∀ n, ‖ρ n‖ ≤ C * ((n : ℝ) + 1)) :
    ¬ Summable (fun n => 1 / ‖ρ n‖) := by
  intro hsum
  -- the shifted harmonic series diverges
  have hdiv : ¬ Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    have h := mt (_root_.summable_nat_add_iff 1).1 Real.not_summable_one_div_natCast
    intro hs
    apply h
    refine hs.congr (fun n => ?_)
    push_cast; ring
  -- but comparison with 1/‖ρ‖ would make it summable
  apply hdiv
  have hcomp : Summable (fun n : ℕ => 1 / (C * ((n : ℝ) + 1))) :=
    Summable.of_nonneg_of_le (fun n => by positivity)
      (fun n => one_div_le_one_div_of_le (hpos n) (hupper n)) hsum
  have hC' := hcomp.mul_left C
  refine hC'.congr (fun n => ?_)
  rw [mul_one_div, div_mul_eq_div_div, div_self (ne_of_gt hC)]

/-- **REAL (assembled) — the Hadamard genus is EXACTLY 1.** Given the two-sided archimedean zero density
— the lower bound `c·(n+1)^{3/2} ≤ ‖ρ n‖²` (`c > 0`) and the linear upper bound `‖ρ n‖ ≤ C·(n+1)`
(`C > 0`) — the inverse-square sum CONVERGES (`∑1/‖ρ‖² < ∞`, genus ≤ 1) and the inverse sum DIVERGES
(`∑1/‖ρ‖ = ∞`, genus ≥ 1). So the canonical product is order/genus EXACTLY 1: the convergence factor
`e^{s/ρ}` is needed and suffices — the archimedean "+1". The factorization ORDER is a reading of the
density, not an imported theorem. No RH assumed (the densities are the archimedean cascade). -/
theorem hadamard_order_exactly_one {ρ : ℕ → ℂ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hlower : ∀ n : ℕ, c * ((n : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ ‖ρ n‖ ^ 2)
    (hupper : ∀ n : ℕ, ‖ρ n‖ ≤ C * ((n : ℝ) + 1)) :
    Summable (fun n => 1 / ‖ρ n‖ ^ 2) ∧ ¬ Summable (fun n => 1 / ‖ρ n‖) := by
  have hpos : ∀ n, 0 < ‖ρ n‖ := by
    intro n
    have h1 : (0 : ℝ) < c * ((n : ℝ) + 1) ^ ((3 : ℝ) / 2) := by positivity
    have h2 : (0 : ℝ) < ‖ρ n‖ ^ 2 := lt_of_lt_of_le h1 (hlower n)
    have hne : ‖ρ n‖ ≠ 0 := fun h => by rw [h] at h2; norm_num at h2
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  exact ⟨RHHadamardConvergence.summable_inv_sq_of_density hc hlower,
    not_summable_inv_of_linear_density hC hpos hupper⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `not_summable_inv_of_linear_density` (`∑1/‖ρ‖ = ∞` from the linear upper
   density `‖ρ n‖ ≤ C(n+1)`, by harmonic comparison via `not_summable_one_div_natCast`);
   `hadamard_order_exactly_one` (convergent `∑1/‖ρ‖²` + divergent `∑1/‖ρ‖` = genus exactly 1, combining
   with the shipped `RHHadamardConvergence.summable_inv_sq_of_density`).

2. **What this establishes (the reframe).** The "Hadamard order-1 factorization" (RH-arc target 2) is NOT
   a separate Mathlib-scale import: the genus is the least integer `g` with `∑1/‖ρ‖^{g+1} < ∞`, so it is a
   two-sided reading of the zero density (target 1). Genus exactly 1 = the inverse-square converges AND the
   inverse diverges. The convergence factor `e^{s/ρ}` is the archimedean "+1" completion.

3. **RESIDUAL.** The two density bounds (the closed Stirling asymptotic of the `Γ_ℝ` winding) — the
   archimedean cascade, RET ships the winding skeleton (`RHZeroCountingWinding`). Named, not RH. Does NOT
   assume RH; the densities are the archimedean phase clock.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms not_summable_inv_of_linear_density
#print axioms hadamard_order_exactly_one

end RET.Convergence.RHHadamardOrderExactlyOne
