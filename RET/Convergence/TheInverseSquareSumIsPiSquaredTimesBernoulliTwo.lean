/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheInverseSquareSumIsPiSquaredTimesBernoulliTwo — the sum `∑ 1/n²` is `π²/6 = π² · B₂`, and twice
  the square root of `c` times that sum is `2π√(c/6)` for every real `c`

This module sits below `NFactorCardyEInvariant`, which defines the Cardy exponent coefficient as
`2 √(c · ∑' n : ℕ, 1/n²)`. The facts that coefficient needs about the sum live here, so the coefficient
is defined from the sum and its closed form `2π√(c/6)` is a theorem rather than a definition.

* `tsum_inv_sq` — `∑' n : ℕ, 1/n² = π²/6` (Mathlib's `hasSum_zeta_two`; the `n = 0` term is
  `1/0 = 0`);
* `zeta_two_eq_pi_sq_mul_bernoulli_two` — the same sum is `π² · B₂` (`hasSum_zeta_nat` at `k = 1`,
  which writes `∑ 1/n^{2k}` through `bernoulli (2k)`);
* `two_sqrt_mul_tsum_inv_sq` — `2 √(c · ∑ 1/n²) = 2π √(c/6)` for every real `c`;
* `two_sqrt_mul_tsum_inv_sq_24` — at `c = 24` this is `4π`.

0-sorry, standard trio, no `native_decide`.
-/

import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.TheInverseSquareSumIsPiSquaredTimesBernoulliTwo

open Real

/-- **F — the sum of the inverse squares is `π²/6`** (Mathlib's `hasSum_zeta_two`; the `n = 0` term
is `1/0 = 0`). -/
theorem tsum_inv_sq : ∑' n : ℕ, 1 / (n : ℝ) ^ 2 = π ^ 2 / 6 := hasSum_zeta_two.tsum_eq

/-- **F — and it is `π² · B₂`**, read off `hasSum_zeta_nat` at `k = 1`. -/
theorem zeta_two_eq_pi_sq_mul_bernoulli_two :
    ∑' n : ℕ, 1 / (n : ℝ) ^ 2 = π ^ 2 * (bernoulli 2 : ℝ) := by
  have h := (hasSum_zeta_nat (k := 1) one_ne_zero).tsum_eq
  simp only [mul_one] at h
  rw [h]
  norm_num [Nat.factorial]
  ring

/-- **F — twice the square root of `c` times the sum is `2π√(c/6)`**, for every real `c`. -/
theorem two_sqrt_mul_tsum_inv_sq (c : ℝ) :
    2 * Real.sqrt (c * ∑' n : ℕ, 1 / (n : ℝ) ^ 2) = 2 * π * Real.sqrt (c / 6) := by
  rw [tsum_inv_sq, show c * (π ^ 2 / 6) = π ^ 2 * (c / 6) by ring,
    Real.sqrt_mul (sq_nonneg π), Real.sqrt_sq Real.pi_pos.le]
  ring

/-- **F — at `c = 24` it is `4π`**: `24 · π²/6 = (2π)²`. -/
theorem two_sqrt_mul_tsum_inv_sq_24 :
    2 * Real.sqrt (24 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2) = 4 * π := by
  rw [tsum_inv_sq, show (24 : ℝ) * (π ^ 2 / 6) = (2 * π) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  ring

/-! ## Axiom footprint -/

#print axioms tsum_inv_sq
#print axioms zeta_two_eq_pi_sq_mul_bernoulli_two
#print axioms two_sqrt_mul_tsum_inv_sq
#print axioms two_sqrt_mul_tsum_inv_sq_24

end RET.Convergence.TheInverseSquareSumIsPiSquaredTimesBernoulliTwo
