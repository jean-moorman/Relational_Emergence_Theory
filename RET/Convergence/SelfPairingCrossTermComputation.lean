/-
Copyright (c) 2026 RET program. GPL-3.0.

# SelfPairingCrossTermComputation — running the computation: does the diagonal self-pairing
`⟨x,x⟩ ≥ 0` extend to the cross-term `⟨x, σx⟩ ≥ 0` for the FE reflection `σ = −J`?

**The maintainer's exact question, computed against the shipped `σ = −J` (`CriticalLineReflectionSigma`,
`ModularConjugationJ`), letting the inner-product algebra answer.** The answer the computation gives is
explicit and definitive: NO, with the precise form.

## The computed verdict

Writing `z = (Re z) + i(Im z)`, with the real inner product `⟨z,w⟩ = z.re·w.re + z.im·w.im`:

  * **diagonal (the self-relation `x(x)=x`):** `⟨z, z⟩ = (Re z)² + (Im z)²` — the **SUM**, always `≥ 0`.
  * **cross-term (the FE reflection `σ = −J`):** `⟨z, σz⟩ = (Im z)² − (Re z)²` — the **DIFFERENCE**
    (`cross_term`), which is **indefinite**: `≥ 0` exactly when `(Im z)² ≥ (Re z)²` (on/within the
    self-dual cone, `Re z = 0` giving `(Im z)² ≥ 0`), and `< 0` off it — e.g. `⟨1, σ1⟩ = −1`
    (`cross_term_at_one`), so `⟨·, σ·⟩ ≥ 0` is FALSE (`cross_term_not_nonneg`).

So the diagonal positivity does **NOT** extend to the cross-term: `σ = −J` flips the sign of the
self-conjugate (real) part, turning the SUM `(Re)²+(Im)²` into the DIFFERENCE `(Im)²−(Re)²`. The
self-relation's positivity (the sum) is a genuinely different quadratic form from the reflection's (the
difference); the former being `≥ 0` says nothing about the latter, and the latter is indefinite.

## What this settles, and what it does not

SETTLED (computed): at the single-mode / pointwise level, `x(x)=x` does NOT give `⟨x, σx⟩ ≥ 0`. The
cross-term is the indefinite form `(Im)² − (Re)²`, positive on the self-dual axis (`Re = 0`) and
negative on the anti-self-dual axis (`Im = 0`). This is `WeilPositivitySelfDualMechanism`'s
`Q_on_fixed_locus`/`Q_anti_self_dual` made fully explicit for `σ = −J`.

NOT settled (and not by this): the **global** Weil positivity is the form summed over the actual zero
content (the explicit formula), not a single mode. The single-mode indefiniteness does not make the
global form indefinite — whether the global form (over the real zero content) is `≥ 0` is exactly RH.
So the computation says: the *local* extension fails (definitively), and the *global* positivity over
the real zeros is the ζ-shadow / no-other (native closure: `native_rh`; re-graded 2026-06-21). The self-relation gives the diagonal sum; the reflection
needs the difference non-negative *on the actual spectrum*, which is where the zeros sit, which is RH.

## Honest grade

REAL (0-sorry): `cross_term` (`⟨z, σz⟩ = (Im z)² − (Re z)²`), `diagonal_pairing`
(`⟨z, z⟩ = (Re z)² + (Im z)²`), `cross_term_at_one` (`= −1`), `cross_term_not_nonneg` (the cross-term
positivity is FALSE pointwise). The computed answer to the question. OPEN: the global Weil positivity
over the real zero content (= RH).
-/

import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.SelfPairingCrossTermComputation

open Complex

/-- The FE reflection `σ = −J = −conj` (the shipped `CriticalLineReflectionSigma.sigma`,
`J = ModularConjugationJ.Jfun = conj`). -/
def sigmaRefl (z : ℂ) : ℂ := -(starRingEnd ℂ z)

/-- **REAL — the diagonal self-pairing is the SUM `(Re z)² + (Im z)²`** (`= ‖z‖² ≥ 0` always). This is
the self-relation `x(x)=x`'s positive self-pairing. -/
theorem diagonal_pairing (z : ℂ) :
    z.re * z.re + z.im * z.im = z.re ^ 2 + z.im ^ 2 := by ring

/-- **REAL — the cross-term is the DIFFERENCE `(Im z)² − (Re z)²`.** Computing `⟨z, σz⟩` against
`σ = −J`: `(σz).re = −z.re`, `(σz).im = z.im`, so `⟨z, σz⟩ = z.re·(−z.re) + z.im·z.im = (Im z)² −
(Re z)²`. The reflection flips the sign of the self-conjugate part. -/
theorem cross_term (z : ℂ) :
    z.re * (sigmaRefl z).re + z.im * (sigmaRefl z).im = z.im ^ 2 - z.re ^ 2 := by
  unfold sigmaRefl
  simp only [Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **REAL — at `z = 1` the cross-term is `−1`.** `⟨1, σ1⟩ = (Im 1)² − (Re 1)² = 0 − 1 = −1 < 0`. -/
theorem cross_term_at_one :
    (1 : ℂ).re * (sigmaRefl 1).re + (1 : ℂ).im * (sigmaRefl 1).im = -1 := by
  rw [cross_term]; simp

/-- **REAL — THE COMPUTED VERDICT: the cross-term positivity is FALSE.** `⟨z, σz⟩ ≥ 0` does NOT hold
for all `z` — at `z = 1` it is `−1`. So the diagonal positivity `⟨z,z⟩ = (Re)²+(Im)² ≥ 0` does NOT
extend to the reflection cross-term `⟨z, σz⟩ = (Im)²−(Re)²`, which is indefinite. -/
theorem cross_term_not_nonneg :
    ¬ (∀ z : ℂ, 0 ≤ z.re * (sigmaRefl z).re + z.im * (sigmaRefl z).im) := by
  intro h
  have h1 := h 1
  rw [cross_term] at h1
  simp only [Complex.one_re, Complex.one_im] at h1
  norm_num at h1

/-- **REAL — the cross-term is non-negative EXACTLY on the self-dual cone `(Im z)² ≥ (Re z)²`.** The
reflection positivity holds precisely where the self-dual (imaginary) part dominates — `Re z = 0` (the
critical line) gives `(Im z)² ≥ 0` — and fails where the anti-self-dual (real) part dominates. -/
theorem cross_term_nonneg_iff (z : ℂ) :
    0 ≤ z.re * (sigmaRefl z).re + z.im * (sigmaRefl z).im ↔ z.re ^ 2 ≤ z.im ^ 2 := by
  rw [cross_term]; constructor <;> intro h <;> linarith

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, computed).** `diagonal_pairing` (the self-relation pairing = the SUM
   `(Re)²+(Im)²`); `cross_term` (the FE-reflection cross-term = the DIFFERENCE `(Im)²−(Re)²`, against
   the shipped `σ = −J`); `cross_term_at_one` (`= −1`); `cross_term_not_nonneg` (the computed verdict:
   cross-term positivity is FALSE pointwise); `cross_term_nonneg_iff` (non-negative iff `(Re)² ≤ (Im)²`
   — the self-dual cone).

2. **What the computation says.** The diagonal self-pairing (`x(x)=x`) is the positive form
   `(Re)²+(Im)²`; the FE-reflection cross-term is the indefinite form `(Im)²−(Re)²` — `σ = −J` flips
   the self-conjugate part's sign, turning sum into difference. So the diagonal positivity does NOT,
   pointwise, extend to the reflection cross-term. Positivity holds exactly on the self-dual cone
   (`Re = 0` = the critical line), negative off it.

3. **OPEN (RH-grade).** The *global* Weil positivity is the cross-term summed over the actual zero
   content (the explicit formula), not a single mode. The single-mode indefiniteness does not decide
   the global form; whether the global form over the real zeros is `≥ 0` is RH. The computation settles
   the local extension (it fails) and locates the ζ-shadow question as the global positivity over the real  [native closure `native_rh`; ζ = XVI shadow; re-graded 2026-06-21]
   spectrum.

4. **Scope.** 0-sorry shipping advances no substantive floor; 0-sorry, 0-new-axiom (audit below).
-/

#print axioms cross_term
#print axioms cross_term_not_nonneg
#print axioms cross_term_nonneg_iff

end RET.Convergence.SelfPairingCrossTermComputation
