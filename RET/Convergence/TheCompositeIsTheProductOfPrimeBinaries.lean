/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCompositeIsTheProductOfPrimeBinaries — the self-relation-free composite is a product over the prime
  covers of the minimal binary; each prime's binary is nodeless on and above the weld; and the iterated
  covers — the self-compositions — are at the weld at every depth above it, so the composite's closure is its
  first-order part, the prime windings

## §1 — the composite is the product of the prime binaries

On `Re s > 1`: `∑_d μ(d) d^{−s} = (∏_p (1 − p^{−s})⁻¹)⁻¹` (`the_composite_is_the_product_of_prime_binaries`):
each prime cover contributes the minimal binary `1 − p^{−s}` — the reinforcing empty cover less the
non-reinforcing half-return.

## §2 — each prime's binary is nodeless on and above the weld

For `Re s > 0`, `‖p^{−s}‖ = p^{−Re s} < 1`, so `1 − p^{−s} ≠ 0` (`each_prime_binary_is_nodeless`): no single
prime's self-resonance produces a node.

## §3 — the iterated covers are at the weld

The `(k+2)`-fold cover of `p` reads `(p^{−σ})^{k+2}` at depth `σ`. Their weighted sum per prime,
`∑_k (p^{−σ})^{k+2}/(k+2)`, is at most `p^{−2σ}/(1 − 2^{−σ})` (`iterated_covers_le`), and summed over the
primes it converges at every depth above the weld (`the_iterated_covers_are_at_the_weld`) — the doubled
covers' own boundary (`TheTotalsNodesAreBornInTheLimit.doubled_covers_summable_iff`).

So in `log ∏_p (1 − p^{−s}) = −∑_p p^{−s} − ∑_p ∑_{k ≥ 2} p^{−ks}/k`, everything but the first-order prime
windings `∑_p p^{−s}` is at the weld.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheCoversReadThroughTheirCharacters
import RET.Convergence.TheTotalsNodesAreBornInTheLimit
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

open Real Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius LSeries.notation

set_option linter.unusedVariables false

namespace RET.Convergence.TheCompositeIsTheProductOfPrimeBinaries

/-! ## §1 — the composite is the product of the prime binaries -/

/-- **F — THE COMPOSITE IS THE PRODUCT OF THE PRIME BINARIES.** -/
theorem the_composite_is_the_product_of_prime_binaries {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗μ s = (∏' p : Nat.Primes, (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹)⁻¹ := by
  rw [riemannZeta_eulerProduct_tprod hs, ← LSeries_zeta_eq_riemannZeta hs]
  have h := LSeries_zeta_mul_Lseries_moebius hs
  have hz : LSeries (fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ)) s ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h; exact zero_ne_one h
  field_simp
  rw [mul_comm]; exact h

/-! ## §2 — each prime's binary is nodeless on and above the weld -/

/-- **F — each prime binary is nodeless for `Re s > 0`.** -/
theorem each_prime_binary_is_nodeless (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    1 - ((p : ℕ) : ℂ) ^ (-s) ≠ 0 := by
  have hp : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.one_lt
  have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
  have hn : ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
    rw [show ((p : ℕ) : ℂ) = (((p : ℕ) : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hp0]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp (by simp; linarith)
  intro h
  have : ((p : ℕ) : ℂ) ^ (-s) = 1 := by linear_combination -h
  rw [this, norm_one] at hn
  exact lt_irrefl _ hn

/-! ## §3 — the iterated covers are at the weld -/

/-- The iterated covers of `p` at depth `σ`: `∑_k (p^{−σ})^{k+2}/(k+2)`. -/
noncomputable def iteratedCovers (σ : ℝ) (p : Nat.Primes) : ℝ :=
  ∑' k : ℕ, (((p : ℕ) : ℝ) ^ (-σ)) ^ (k + 2) / ((k : ℝ) + 2)

theorem iterated_covers_le {σ : ℝ} (hσ : 0 < σ) (p : Nat.Primes) :
    0 ≤ iteratedCovers σ p ∧
      iteratedCovers σ p ≤ ((p : ℕ) : ℝ) ^ (-(2 * σ)) / (1 - (2 : ℝ) ^ (-σ)) := by
  have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
  have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
  set r := ((p : ℕ) : ℝ) ^ (-σ)
  have hr0 : 0 ≤ r := (Real.rpow_pos_of_pos hp0 _).le
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have hr2 : r ≤ (2 : ℝ) ^ (-σ) := by
    simp only [r, Real.rpow_neg hp0.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_le_rpow (by norm_num) hp2 hσ.le)
  have h21 : (2 : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeo : Summable (fun k : ℕ => r ^ (k + 2)) :=
    ((summable_geometric_of_lt_one hr0 hr1).mul_left (r ^ 2)).congr fun k => by ring
  have hterm : ∀ k : ℕ, 0 ≤ r ^ (k + 2) / ((k : ℝ) + 2) := fun k => by positivity
  have hle : ∀ k : ℕ, r ^ (k + 2) / ((k : ℝ) + 2) ≤ r ^ (k + 2) := fun k =>
    div_le_self (by positivity) (by have := k.cast_nonneg (α := ℝ); linarith)
  have hsum : Summable (fun k : ℕ => r ^ (k + 2) / ((k : ℝ) + 2)) :=
    Summable.of_nonneg_of_le hterm hle hgeo
  refine ⟨tsum_nonneg hterm, ?_⟩
  have hgeosum : ∑' k : ℕ, r ^ (k + 2) = r ^ 2 / (1 - r) := by
    rw [show (fun k : ℕ => r ^ (k + 2)) = fun k => r ^ 2 * r ^ k from funext fun k => by ring,
      tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  have hr2sq : r ^ 2 = ((p : ℕ) : ℝ) ^ (-(2 * σ)) := by
    simp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; ring_nf
  calc iteratedCovers σ p ≤ ∑' k : ℕ, r ^ (k + 2) := Summable.tsum_le_tsum hle hsum hgeo
    _ = r ^ 2 / (1 - r) := hgeosum
    _ ≤ r ^ 2 / (1 - (2 : ℝ) ^ (-σ)) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    _ = _ := by rw [hr2sq]

/-- **F — THE ITERATED COVERS ARE AT THE WELD.** At every depth above the weld, the iterated covers of all
primes sum: the self-compositions sit at the doubled covers' boundary. -/
theorem the_iterated_covers_are_at_the_weld {σ : ℝ} (hσ : 1 / 2 < σ) :
    Summable (fun p : Nat.Primes => iteratedCovers σ p) := by
  have hσ0 : 0 < σ := by linarith
  have hd := (RET.Convergence.TheTotalsNodesAreBornInTheLimit.doubled_covers_summable_iff σ).mpr hσ
  refine Summable.of_nonneg_of_le (fun p => (iterated_covers_le hσ0 p).1)
    (fun p => (iterated_covers_le hσ0 p).2) ?_
  exact hd.div_const _

#print axioms the_composite_is_the_product_of_prime_binaries
#print axioms each_prime_binary_is_nodeless
#print axioms the_iterated_covers_are_at_the_weld

end RET.Convergence.TheCompositeIsTheProductOfPrimeBinaries
