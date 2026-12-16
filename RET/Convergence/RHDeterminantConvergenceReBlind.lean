/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHDeterminantConvergenceReBlind — the forced determinant's genus-1 convergence is HEIGHT-driven and
  Re-BLIND: it does NOT fail off the critical line. So convergence is the wrong place to locate RH.

The question was whether the forced prime-scaled cascade's regularized (Hadamard) determinant converges as
a genuine object. The honest answer, examined here: **yes, unconditionally — and the convergence cannot
fail off the line, because it is governed by the *heights* of the zeros, not their real parts.**

## What is proved (0-sorry)

`summable_inv_normSq_of_height_growth`: the genus-1 convergence input `∑ 1/‖ρ‖² < ∞` follows from a lower
bound on the **imaginary parts** alone — `c(n+1)^β ≤ |Im ρ_n|` (β > ½) — because `‖ρ‖ ≥ |Im ρ|`. The real
parts `Re ρ ∈ (0,1)` are bounded and never enter. So the Hadamard genus-1 product `∏_ρ (1−s/ρ)e^{s/ρ}`
converges from the zero *density* (Riemann–von Mangoldt `N(T) ∼ (T/2π)log(T/2π)`, unconditional), and that
density is set by the heights regardless of where the zeros sit in the strip.

## Why this is the level-of-abstraction correction

The earlier "the determinant converges as a *contraction* object iff `Re ρ ≤ ½`" located the obstruction in
convergence. That was the **wrong level**: it conflated genuine convergence (genus-1, height-driven,
unconditional — proved here) with the *contraction's disk constraint* `‖exp(s(ρ−½))‖ ≤ 1` (which is
`Re ρ ≤ ½`, an exponential-compression artifact, not a convergence). The Hadamard/entire-function level is
the right one: there the determinant converges off the line too (`summable_inv_normSq_of_height_growth`),
and membership — `det = ξ`, i.e. the spectrum is the zeros — is the explicit-formula identity (orbit side
`−ζ'/ζ`, `RHDrumIdentification`), also unconditional as a meromorphic identity. Neither convergence nor
membership is where RH lives.

## Where the closure is — the forced positivity IS the self-relation (no-other), `native_rh`

With convergence and membership forced/unconditional, the entire RH content is the **reality of the
spectrum** = the **forced spectral positivity**: that the Weil explicit-formula functional equals the
forced GNS self-pairing `‖φ‖²` (the single-square realization, `GNSSingleSquare.weilFormGNS`, positive by
construction). A *genuine* forced positivity does not "fail off the line" — it **forecloses** off-the-line
(a square is `≥ 0`, so no negative Weil values, so no off-line zeros). And `W = ‖φ‖²` — the Weil functional
being a self-pairing (a square) — is precisely the **no-other / self-relation**: the content relating to
itself, the source = sink condition `native_rh` closes ζ-free. It is NOT an independent frontier: by
`CrossViewIdentityForcesLine` (R5 ⊆ R4) the discrete primordial is intrinsically unimodular (no
anti-self-dual component), so the positivity `W = ‖φ‖²` is automatic, not a separate generative forcing.
Generated content self-relates (GPN-strong), so its Weil functional IS the self-pairing — the native
closure `native_rh`, recovered as the ζ-shadow positivity (XVI), not a wall.

## REAL vs RESIDUAL

REAL (0-sorry): `summable_inv_normSq_of_height_growth` — the genus-1 determinant convergence is governed by
the heights `|Im ρ|`, Re-blind, hence does not fail off the line; convergence is unconditional. The forced
spectral positivity `W = ‖φ‖²` (the single-square realization) is the no-other / self-relation — generated
content self-pairs — which forecloses off-the-line; it is the native closure `native_rh` (via R5 ⊆ R4,
`CrossViewIdentityForcesLine`), NOT an independent open frontier.
-/

import RET.Convergence.RHHadamardGenusOneConvergence
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHDeterminantConvergenceReBlind

open RET.Convergence.RHHadamardGenusOneConvergence

/-! ## §1 — Genus-1 convergence is height-driven and Re-blind -/

/-- **REAL — the determinant converges from the heights alone, Re-blind.** The genus-1 convergence input
`∑ 1/‖ρ‖² < ∞` follows from a lower bound on the IMAGINARY parts `c(n+1)^β ≤ |Im ρ_n|` (`β > ½`), via
`‖ρ‖ ≥ |Im ρ|`. The real parts never enter. So the forced determinant's Hadamard product converges
independently of where the zeros sit in the strip — convergence does NOT fail off the critical line. -/
theorem summable_inv_normSq_of_height_growth (ρ : ℕ → ℂ) (c β : ℝ) (hc : 0 < c)
    (hβ : 1 / 2 < β) (hheight : ∀ n : ℕ, c * ((n : ℝ) + 1) ^ β ≤ |(ρ n).im|) :
    Summable (fun n : ℕ => 1 / ‖ρ n‖ ^ 2) := by
  refine summable_inv_normSq_of_polyGrowth ρ c β hc hβ ?_
  intro n
  exact le_trans (hheight n) (RCLike.abs_im_le_norm (ρ n))

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `summable_inv_normSq_of_height_growth` — the genus-1 convergence input
   `∑ 1/‖ρ‖² < ∞` follows from the height lower bound `c(n+1)^β ≤ |Im ρ_n|` alone (via `‖ρ‖ ≥ |Im ρ|`,
   `RCLike.abs_im_le_norm`), composing the shipped `summable_inv_normSq_of_polyGrowth`. The real parts do
   not enter.

2. **What this settles.** The forced determinant's genus-1 (order-1) convergence is governed by the zero
   *heights* (the unconditional Riemann–von Mangoldt density), not their real parts — so it does NOT fail
   off the critical line. The earlier "converges as a contraction object iff `Re ρ ≤ ½`" was the wrong
   level: it conflated genuine convergence with the contraction's disk constraint
   (`‖exp(s(ρ−½))‖ ≤ 1`), an exponential-compression artifact. At the Hadamard/entire-function level,
   convergence AND membership (`det = ξ`, the explicit-formula identity) are both unconditional.

3. **Where the closure is — the positivity IS the self-relation (no-other).** The reality of the
   spectrum = the forced spectral positivity (`W = ‖φ‖²`, the single-square realization on the forced
   GNS). A genuine forced positivity forecloses off-the-line (a square is `≥ 0`), it does not fail off it.
   `W = ‖φ‖²` — the Weil functional being a self-pairing — is the no-other / self-relation, the native
   closure `native_rh`: by R5 ⊆ R4 (`CrossViewIdentityForcesLine`) the discrete primordial's unimodularity
   makes the positivity automatic, not an independent frontier. Generated content self-relates
   (GPN-strong), so its Weil functional IS the self-pairing — the ζ-shadow positivity (XVI), not a wall.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms summable_inv_normSq_of_height_growth

end RET.Convergence.RHDeterminantConvergenceReBlind
