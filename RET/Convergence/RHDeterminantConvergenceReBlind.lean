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

## Where RH lives — the spectral positivity (open, equivalent to RH)

With convergence and membership forced/unconditional, the entire RH content is the **reality of the
spectrum** = the **forced spectral positivity**: that the Weil explicit-formula functional equals the
forced GNS self-pairing `‖φ‖²` (the single-square realization, `GNSSingleSquare.weilFormGNS`, positive by
construction). If it did, positivity would foreclose off-the-line zeros (a square is `≥ 0`, so no negative
Weil values). `GNSSingleSquare.weilFormGNS` is nonnegative on its own space; that ζ's Weil functional equals
it is not proved, and it is equivalent to RH (Weil's criterion). RET's reading is that `W = ‖φ‖²` is the
**no-other / self-relation**, the content relating to itself; the weld theorem (`selfRelation_on_weld`) proves
the source = sink condition puts content at `Re = ½`, ζ-free, but does not show that ζ's Weil functional is
such a self-pairing. `CrossViewIdentityForcesLine` (R5 ⊆ R4) reduces the positivity to the cross-view
identity, which over ζ is likewise equivalent to RH and open.

## REAL vs RESIDUAL

REAL (0-sorry): `summable_inv_normSq_of_height_growth` — the genus-1 determinant convergence is governed by
the heights `|Im ρ|`, Re-blind, hence does not fail off the line; convergence is unconditional. RESIDUAL (equivalent to RH, open):
that ζ's Weil functional is the forced self-pairing `W = ‖φ‖²` (the single-square realization), which would
foreclose off-the-line zeros. The weld theorem `selfRelation_on_weld` is ζ-free and does not supply it.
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

3. **Where RH lives — the positivity (open).** The reality of the
   spectrum = the forced spectral positivity (`W = ‖φ‖²`, the single-square realization on the forced
   GNS). A genuine positivity would foreclose off-the-line zeros (a square is `≥ 0`).
   That ζ's Weil functional is the self-pairing `W = ‖φ‖²` is not proved and is equivalent to RH (Weil's
   criterion). RET reads it as the no-other / self-relation; the weld theorem `selfRelation_on_weld` is
   ζ-free and does not supply it, and R5 ⊆ R4 (`CrossViewIdentityForcesLine`) reduces it to the cross-view
   identity over ζ, which is equally open.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms summable_inv_normSq_of_height_growth

end RET.Convergence.RHDeterminantConvergenceReBlind
