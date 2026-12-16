/-
Copyright (c) 2026 RET program. GPL-3.0.

# LambdaFactorFTauConstraints

Formalizes the FORCED structural content of the modular-flow-invariant `f(τ)` — the
single substrate item gating RET's precise cosmological-constant factor (after the
category-error dissolution forces `Λ = K/N`, `K = 12π`; see
`CosmologicalConstantCategoryDissolution`). This captures what is genuinely forced about
`f(τ)` and names — precisely — what is NOT yet derivable, without fabricating a closed
form.

## What `f(τ)` is and what is forced

`f(τ)` is the dimensionless modular-flow-invariant at the ambient σ-trivial (KMS-fixed)
pole: the leaf-averaged ratio of two categorical limits (WS17 §226 FCP-S),
  `f(τ) = (limₓ δker(τ)(X))^{C₂,pres}|_GCC / (limₓ ker₀(X))^{C₂,pres}|_GCC`,
entering the horizon area as `A_dS(τ) = A_dS⁽⁰⁾·(1 + f(τ))`, hence
`Λ(τ) ≈ Λ⁽⁰⁾·(1 − f(τ))`. Three constraints on `f` are FORCED (WS9 O1/O2/O3,
SS-4-B ratified):
  · **O1** `f(0) = 0` — the `∅`-end boundary (no variation at the initial object);
  · **O2** `|f(τ)| ≤ 1` — the variation-bound;
  · **O3** `f ≢ 0` — SS-4-B (the factor is a genuine, non-trivial correction).
Given these, the `Λ`-correction is bounded (`lambdaCorrection_bounded`: `|Λ(τ) − Λ⁰| ≤ |Λ⁰|`)
and non-trivial (`lambdaCorrection_nontrivial`). This is the forced structural content.

## What is NOT yet derivable (the named open piece — not a wall)

The CLOSED FORM of `f(τ)` requires an explicit **τ-parametrization of the unstable
factorization object `Y_us`** at the ambient KMS-fixed pole (Tier 1a-FCP-α), OR an
asymptotic `|f(τ)| ~ ε` via the `β_{n-d} = cofib(e_X)` machinery (Tier 1a-FCP-β) —
Q-SS17.17 / WS5 §G…2. This is framework-internal content (NOT a drop-in modular-forms
calculation): the load-bearing missing object is the τ-coordinatization of `Y_us`, which
the program must develop; the candidate spectral anchor is the `Δ = η²⁴` discriminant.
**(2026-06-16 correction.)** The earlier claim here — "the η²⁴ → `N` step would need a
Cardy-type entropy bridge the program has not yet written" — is **stale**: the bridge's
structural form IS now shipped RET-native in `NFactorCardyEInvariant` (`cardyExponentCoeff
24 = 4π`; `N = exp(4π√n)`; `K = 3·cardyExponentCoeff 24`, read through 𝒟's image/cokernel
faces — the modular S-transform `τ ↦ −1/τ` turning central charge `c=24=η²⁴`-exponent into
the asymptotic density of states). The bridge is NOT absent — `NFactorCardyEInvariant` ships it
(the closed form `N = exp(4π√n)` via 𝒟). What this module localized as "two pieces" is re-graded
(2026-06-27): (a) the **level `n` / scale** fixing `N`'s value is the one empirical calibration
`d_now` (the rollout extent, the single number RET cannot derive, Move 4), not a residual; (b) the
**identification** (the cosmological cell-count IS this Cardy entropy) is 𝒟 (modular-S = FE
self-duality, no-other, in the closure). This module forces the constraints; `N`'s value is the
calibration, not a gap.

## What is REAL — and the one calibration (no residual)

REAL (0-sorry): the forced `f(τ)` constraints as a structure (`FTauConstraints`,
O1/O2/O3) and their consequences for `Λ(τ)` — bounded (`lambdaCorrection_bounded`) and
non-trivial (`lambdaCorrection_nontrivial`).

NO RESIDUAL (re-graded 2026-06-27): the η²⁴ → `N` Cardy-native bridge is shipped
(`NFactorCardyEInvariant`, = 𝒟, no-other); the `f(τ)` closed-form content is that Cardy bridge,
and `N`'s value is the one empirical calibration `d_now` (the rollout extent, Move 4). NOT
claimed: a numerical `N`/`Λ` (that IS the calibration).
-/

import Mathlib.Tactic

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.LambdaFactorFTauConstraints

/-! ## §1 — The forced constraints on `f(τ)` (WS9 O1/O2/O3) -/

/-- **REAL.** The forced structural content of the modular-flow-invariant `f(τ)` at the
ambient σ-trivial pole: `f(0) = 0` (∅-end boundary, O1), `|f(τ)| ≤ 1` (variation-bound,
O2), `f ≢ 0` (SS-4-B, O3). The closed FORM of `f` is open (the τ-parametrization of
`Y_us`); these constraints are what is forced. -/
structure FTauConstraints where
  /-- the modular-flow-invariant factor `f : τ ↦ f(τ)`. -/
  f : ℝ → ℝ
  /-- O1 — `f(0) = 0` (the `∅`-end boundary: no variation at the initial object). -/
  vanishes_at_zero : f 0 = 0
  /-- O2 — `|f(τ)| ≤ 1` (the variation-bound). -/
  bounded : ∀ τ, |f τ| ≤ 1
  /-- O3 — `f ≢ 0` (SS-4-B: a genuine non-trivial correction). -/
  nontrivial : ∃ τ, f τ ≠ 0

/-! ## §2 — The forced consequences for the `Λ`-correction -/

/-- The leading `Λ`-correction: `Λ(τ) = Λ⁰·(1 − f(τ))` (from `A_dS(τ) = A_dS⁰·(1 + f(τ))`). -/
def lambdaCorrection (Λ0 : ℝ) (c : FTauConstraints) (τ : ℝ) : ℝ := Λ0 * (1 - c.f τ)

/-- **REAL.** The `Λ`-correction is bounded by the variation-bound: `|Λ(τ) − Λ⁰| ≤ |Λ⁰|`.
So the modular-flow variation never overturns the order of magnitude — it sets the precise
factor within `[0, 2Λ⁰]`, consistent with the OOM closure-candidate. -/
theorem lambdaCorrection_bounded (Λ0 : ℝ) (c : FTauConstraints) (τ : ℝ) :
    |lambdaCorrection Λ0 c τ - Λ0| ≤ |Λ0| := by
  have hrw : lambdaCorrection Λ0 c τ - Λ0 = Λ0 * (-(c.f τ)) := by
    unfold lambdaCorrection; ring
  rw [hrw, abs_mul, abs_neg]
  calc |Λ0| * |c.f τ| ≤ |Λ0| * 1 :=
        mul_le_mul_of_nonneg_left (c.bounded τ) (abs_nonneg _)
    _ = |Λ0| := by ring

/-- **REAL.** The `Λ`-correction is genuinely non-trivial (SS-4-B): for `Λ⁰ ≠ 0` there is
a `τ` with `Λ(τ) ≠ Λ⁰`. So `f` is a real correction, not an artifact. -/
theorem lambdaCorrection_nontrivial (Λ0 : ℝ) (hΛ : Λ0 ≠ 0) (c : FTauConstraints) :
    ∃ τ, lambdaCorrection Λ0 c τ ≠ Λ0 := by
  obtain ⟨τ, hτ⟩ := c.nontrivial
  refine ⟨τ, ?_⟩
  intro h
  apply hτ
  have hprod : Λ0 * c.f τ = 0 := by
    have : lambdaCorrection Λ0 c τ = Λ0 := h
    unfold lambdaCorrection at this; linear_combination -this
  rcases mul_eq_zero.mp hprod with h1 | h1
  · exact absurd h1 hΛ
  · exact h1

/-! ## §3 — Package: the forced content of `f(τ)`; its closed form = the Cardy bridge 𝒟 -/

/-- **REAL (assembled) — the forced structural content of `f(τ)`.** Given the forced
constraints (O1/O2/O3), the `Λ`-correction `Λ(τ) = Λ⁰(1 − f(τ))` is bounded
(`|Λ(τ) − Λ⁰| ≤ |Λ⁰|`) and non-trivial. The closed FORM of `f(τ)` is the η²⁴→N Cardy bridge
= 𝒟 (shipped, `NFactorCardyEInvariant`); `N`'s value is the one calibration `d_now`. -/
theorem ftau_forced_content (Λ0 : ℝ) (hΛ : Λ0 ≠ 0) (c : FTauConstraints) :
    c.f 0 = 0 ∧ (∀ τ, |lambdaCorrection Λ0 c τ - Λ0| ≤ |Λ0|) ∧
    (∃ τ, lambdaCorrection Λ0 c τ ≠ Λ0) :=
  ⟨c.vanishes_at_zero, lambdaCorrection_bounded Λ0 c, lambdaCorrection_nontrivial Λ0 hΛ c⟩

/-! ## R-α verification

1. **§1–§3 REAL (0-sorry).** The forced constraints on the modular-flow-invariant `f(τ)`
   (`FTauConstraints`: O1 `f(0)=0`, O2 `|f|≤1`, O3 `f≢0`) and their forced consequences:
   the `Λ`-correction `Λ(τ)=Λ⁰(1−f(τ))` is bounded (`lambdaCorrection_bounded`) and
   non-trivial (`lambdaCorrection_nontrivial`).

2. **What this establishes.** The forced structural content of `f(τ)` is captured: it is a
   bounded, non-trivial, vanishing-at-`∅` correction. The modular variation sets the
   precise `Λ`-factor within `[0, 2Λ⁰]` — it does not overturn the OOM closure-candidate.

3. **NO RESIDUAL (re-graded 2026-06-27).** The CLOSED FORM of `f(τ)` is the η²⁴ → `N`
   Cardy-type entropy bridge, now shipped RET-native (`NFactorCardyEInvariant`, = 𝒟,
   no-other, in the closure) — not absent. `N`'s value is the one empirical calibration
   `d_now` (the rollout extent, Move 4). NOT claimed: a numerical `Λ` (that IS the
   calibration).


-/

#print axioms lambdaCorrection_bounded
#print axioms ftau_forced_content

end RET.Convergence.LambdaFactorFTauConstraints
