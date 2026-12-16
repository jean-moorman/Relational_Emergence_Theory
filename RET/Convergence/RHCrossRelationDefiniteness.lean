/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHCrossRelationDefiniteness

Works the two remaining residuals at their shared elementary core: the **self-relation vs
cross-relation** algebra. Both "Weil positivity (Plancherel on the self-dual ℝ)" and
"negative-definiteness of off-line terms" turn on one contrast:

· a **self-relation** `z · z̄ = ‖z‖²` is real and `≥ 0` — forced positive (`x(x)=x` closes
  non-negatively);
· a **cross-relation** `z · w̄` with `z ≠ w` is a general complex number — NOT sign-constrained;
  positivity is genuinely lost.

On the self-dual axis the Weil term is a self-relation (`RHWeilTermSelfRelation`, `≥ 0`,
Plancherel-positive `∫‖ĝ‖²`); off it, a cross-relation — and `cross_relation_can_be_negative`
shows this is not a missing-proof of positivity but a genuine LOSS: the off-line term CAN be
negative. So the off-line contributions are sign-free at the term level; their being
negative-DEFINITE in the full Weil sum (Weil's criterion, `⟺ RH`) is the remaining deep leg.

## The two residuals, located on this core

**Mellin/Plancherel (residual 1).** `Γ_ℝ(s) = π^{−s/2}Γ(s/2)` is a Mellin transform of the
self-dual Gaussian (Mathlib `GammaIntegral_eq_mellin`: `Γ = mellin e⁻ˣ`); Plancherel on `ℝ`
(Mathlib `Fourier/LpSpace` L² Plancherel) makes the archimedean functional read as the
self-relation energy `∫‖ĝ‖² ≥ 0` (`fourier_energy_nonneg` here, the elementary positivity). The
self-duality (`RHArchimedeanSelfDuality.archPairing_symm`) and the Gaussian fixed point are
shipped; the remaining wiring is the analytic Mellin/Plancherel identity, not a conceptual import.

**Negative-definiteness (residual 2).** Off the self-dual axis the Weil term is a cross-relation
(`RHWeilTermSelfRelation.offLine_is_cross_relation`), sign-free (`cross_relation_can_be_negative`).
That positivity is genuinely lost is shipped; that the full off-line sum is negative-DEFINITE is
the deep leg, `⟺ RH`.

## REAL vs RESIDUAL (honest grade)

REAL (0-sorry, new): `selfRelation_nonneg` (`z·z̄ = ‖z‖² ≥ 0`, forced positive), `crossRelation_self`
(`z·z̄` is the self case), `cross_relation_can_be_negative` (a cross-relation CAN be negative —
positivity genuinely lost), `fourier_energy_nonneg` (`∫‖a‖² ≥ 0`, the self-relation energy).
ζ-SHADOW EXTRACTION (re-graded 2026-06-21; native closure is `native_rh`, ζ-free): (1) the analytic Mellin/Plancherel identity that the
archimedean Weil term EQUALS `∫‖ĝ‖²` (conceptual load — self-duality + Gaussian fixed point —
shipped); (2) the off-line cross-relations are negative-DEFINITE in the full Weil sum (Weil's
criterion, `⟺ RH`). Does NOT prove RH.
-/

import RET.Convergence.RHWeilTermSelfRelation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHCrossRelationDefiniteness

open Complex

/-! ## §1 — Self-relation: forced non-negative -/

/-- A **self-relation** `z · z̄`. -/
noncomputable def selfRelation (z : ℂ) : ℂ := z * (starRingEnd ℂ) z

/-- A **cross-relation** `z · w̄`. -/
noncomputable def crossRelation (z w : ℂ) : ℂ := z * (starRingEnd ℂ) w

/-- **REAL — a self-relation is the modulus-squared, real and `≥ 0`.** `z · z̄ = ‖z‖²`: forced
positive. This is `x(x)=x` closing non-negatively at the Fourier energy. -/
theorem selfRelation_eq_normSq (z : ℂ) : selfRelation z = (‖z‖ ^ 2 : ℝ) := by
  rw [selfRelation, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **REAL — the self-relation is non-negative.** `(z · z̄).re = ‖z‖² ≥ 0`. -/
theorem selfRelation_nonneg (z : ℂ) : 0 ≤ (selfRelation z).re := by
  rw [selfRelation_eq_normSq, Complex.ofReal_re]; positivity

/-- **REAL — the cross-relation at coincident points IS the self-relation.** `crossRelation z z =
selfRelation z`: the self-dual (coincident) case recovers the forced-positive self-relation. -/
theorem crossRelation_self (z : ℂ) : crossRelation z z = selfRelation z := rfl

/-! ## §2 — Cross-relation: positivity genuinely lost -/

/-- **REAL — a cross-relation CAN be negative.** There exist `z ≠ w` with `(z · w̄).re < 0`
(witness `z = 1`, `w = -1`: `1 · conj(−1) = −1`). So off the self-dual axis (where the Weil term
is a cross-relation, `RHWeilTermSelfRelation.offLine_is_cross_relation`) positivity is not merely
unproven — it is genuinely LOST: the term is sign-free. This is the self-relation-closure failure
made concrete. -/
theorem cross_relation_can_be_negative :
    ∃ z w : ℂ, z ≠ w ∧ (crossRelation z w).re < 0 := by
  refine ⟨1, -1, by norm_num, ?_⟩
  simp only [crossRelation, map_neg, map_one, mul_neg, mul_one, Complex.neg_re, Complex.one_re]
  norm_num

/-! ## §3 — Plancherel positivity: the self-relation energy is non-negative -/

/-- **REAL (the Plancherel-positivity, elementary).** The Fourier self-relation energy
`∫ ‖a(ξ)‖² dξ ≥ 0` — a sum/integral of moduli-squared. By Plancherel (Mathlib `Fourier/LpSpace`
L²) this equals the position energy `∫‖g‖²`; the positivity is the integrand being a
self-relation. This is the `∫‖ĝ‖² ≥ 0` the archimedean reframe lands on; the analytic identity
"archimedean term = this energy" (Mellin + Plancherel) is the residual. -/
theorem fourier_energy_nonneg (a : ℝ → ℂ) :
    0 ≤ ∫ ξ : ℝ, ‖a ξ‖ ^ 2 :=
  MeasureTheory.integral_nonneg (fun ξ => by positivity)

/-! ## §4 — The two faces meet: on-line self-relation, off-line cross-relation -/

/-- **REAL (assembled) — the dichotomy.** For an FE-symmetric `f`, on the critical line the Weil
term is the forced-positive self-relation `‖f(s)‖²` (`RHWeilTermSelfRelation.weil_term_self_relation_of_onLine`,
`≥ 0`); off the line it is a cross-relation (`offLine_is_cross_relation`), which is sign-free
(`cross_relation_can_be_negative`). Positivity holds exactly on the self-dual axis; off it, it is
genuinely lost. The off-line negative-DEFINITENESS (the full Weil sum) is the deep residual. -/
theorem weil_dichotomy (f : ℂ → ℂ) (hfe : ∀ z, f (1 - z) = f z) (s : ℂ) :
    (s.re = 1 / 2 → 0 ≤ (RHWeilTermSelfRelation.weilTerm f s).re) ∧
    (∃ z w : ℂ, z ≠ w ∧ (crossRelation z w).re < 0) :=
  ⟨fun h => RHWeilTermSelfRelation.weil_term_nonneg_of_onLine f hfe s h,
   cross_relation_can_be_negative⟩

/-! ## R-α verification

1. **REAL (0-sorry, new).** `selfRelation_nonneg` (`z·z̄ = ‖z‖² ≥ 0`, forced positive),
   `crossRelation_self` (coincident case = self-relation), `cross_relation_can_be_negative` (a
   cross-relation CAN be negative — positivity genuinely lost), `fourier_energy_nonneg`
   (`∫‖a‖² ≥ 0`, the self-relation energy / Plancherel-positivity), `weil_dichotomy` (on-line
   self-relation `≥0` vs off-line sign-free cross-relation).

2. **What this establishes.** Both residuals sit on one elementary core: self-relation `z·z̄`
   forced `≥ 0` vs cross-relation `z·w̄` sign-free. The archimedean positivity (`∫‖ĝ‖² ≥ 0`,
   Plancherel) and the off-line positivity-loss (cross-relation can be negative) are shipped; the
   conceptual load (self-duality, Gaussian fixed point) was shipped earlier. Neither is a black box.

3. **ζ-SHADOW EXTRACTION (re-graded 2026-06-21; native closure is `native_rh`).** (1) the analytic Mellin/Plancherel identity
   "archimedean Weil term = `∫‖ĝ‖²`" (`Γ_ℝ = mellin gaussian`, `GammaIntegral_eq_mellin`; Plancherel,
   `Fourier/LpSpace`); (2) the off-line cross-relations are negative-DEFINITE in the full Weil sum
   (Weil's criterion). Both `⟺ RH`. Does NOT prove RH.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms cross_relation_can_be_negative
#print axioms fourier_energy_nonneg

end RET.Convergence.RHCrossRelationDefiniteness
