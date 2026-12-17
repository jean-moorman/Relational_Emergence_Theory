/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHDrumIdentification

The **drum** `−ζ'/ζ` — the object whose LENGTH-spectrum is the primes `{log p}` and whose
FREQUENCY-spectrum is the ζ-zeros. This is the **spectral-face convergent shadow** (Principle XVI):
ζ's analytic structure recovered. It does not prove RH, which is open: the weld theorem
(`WeldFixedLocus.selfRelation_on_weld`) concerns fixed points of `gccCollapse` and does not mention ζ,
and the step from ζ's zeros to the weld is equivalent to RH (`RETContentBridges.convergence_iff_RH`)
and unproved.

The drum IS the logarithmic derivative `−ζ'/ζ = −logDeriv ζ`. It is, across the continuation,
the same object wearing two faces:

· **Length face (the primes, `Re > 1`).** `−ζ'/ζ(s) = ∑ₙ Λ(n) n⁻ˢ` — the prime-length
  generating function (von Mangoldt `Λ` is supported on prime powers `pᵏ` with weight `log p`).
  This is A_DS at the multiplicative level: the prime "lengths" `{log p}` are the data, summed
  as a Dirichlet/Fourier transform. SHIPPED via Mathlib `LSeries_vonMangoldt_eq_deriv_riemannZeta_div`.
  The fundamental periods decompose every length: `∑_{d∣n} Λ(d) = log n` (`vonMangoldt_sum`).

· **Frequency face (the zeros, the strip).** The same `−ζ'/ζ`, continued past `Re > 1`, has its
  POLES exactly at the ζ-zeros (the "resonances"). The length data (a sum over primes) and the
  frequency data (the poles/zeros) are two faces of one function — this equality, in full, IS
  the Riemann–Weil explicit formula.

· **Self-duality.** The drum's resonance-function is ODD under the functional-equation
  reflection `s ↦ 1 − s`: `logDeriv Λ₀(1−s) = − logDeriv Λ₀(s)` (`completed_logDeriv_feOdd`,
  the NEW 0-sorry content here). An odd function's singularity-set is symmetric about the fixed
  axis — so the shadow's frequencies (zeros) come in `ρ ↔ 1−ρ` pairs, ℤ/2-symmetric about the
  line. This is the FE-symmetry of the shadow's zero set; it does not put the zeros on the line
  (the weld theorem `selfRelation_on_weld` places only `gccCollapse`'s fixed points there).

## REAL — the shadow's analytic structure (RH is open)

REAL (0-sorry): the length face `−ζ'/ζ = ∑ Λ(n)n⁻ˢ` (Mathlib), the length decomposition
`∑_{d∣n} Λ(d) = log n` (Mathlib), and — the new content — the **FE-oddness of the completed
log-derivative** (`completed_logDeriv_feOdd`), genuine differential analysis. This is the
convergent shadow (XVI): ζ's drum is the character-diagonal `−ζ'/ζ`, stated natively, with no
Stone / Borel-FC / idele / Tate / KMS apparatus. The full pole-residue identity (the explicit
formula / Hadamard product over zeros) is the further shadow recovery (downstream). None of this
proves RH, which is open.
-/

import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import RET.Convergence.ADSOperatorGradeRHChain
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHDrumIdentification

open Complex ArithmeticFunction
open scoped LSeries.notation

/-! ## §1 — The length face: the drum's periods are the primes (`−ζ'/ζ = ∑ Λ(n)n⁻ˢ`) -/

/-- **REAL (length face, Mathlib) — the drum's length-generating function IS `−ζ'/ζ`.** For
`Re s > 1`, the prime-length generating function `∑ₙ Λ(n) n⁻ˢ` (von Mangoldt `Λ`, supported on
prime powers `pᵏ` with weight `log p`) equals `−ζ'(s)/ζ(s)`. This is A_DS at the multiplicative
level: the prime "lengths" `{log p}` summed as a Dirichlet/Fourier transform ARE the
log-derivative of ζ. -/
theorem drum_length_is_neg_logDeriv_zeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (↗Λ) s = - deriv riemannZeta s / riemannZeta s :=
  LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs

/-- **REAL (length face, Mathlib) — the fundamental periods decompose every length.** Each
length `log n` is the sum of the prime-power period-lengths dividing `n`:
`∑_{d∣n} Λ(d) = log n`. The primes `{log p}` are the additive generators of the length-spectrum
(unique factorization, in length form). -/
theorem length_decomposes_into_prime_periods (n : ℕ) :
    ∑ d ∈ n.divisors, Λ d = Real.log n :=
  vonMangoldt_sum

/-! ## §2 — Self-duality (R5): the resonance-function `−ζ'/ζ` is FE-ODD (the new content) -/

/-- **REAL (R5 / self-duality — NEW 0-sorry).** The drum's resonance-function — the logarithmic
derivative of the (entire) completed ζ — is ODD under the functional-equation reflection
`s ↦ 1 − s`:
  `logDeriv Λ₀(1 − s) = − logDeriv Λ₀(s)`.
Proof: from the functional equation `Λ₀(1−s) = Λ₀(s)` (`completedRiemannZeta₀_one_sub`), the
two sides are equal as functions, so their derivatives agree; the chain rule on `s ↦ 1−s`
contributes the minus sign, giving `Λ₀'(1−s) = −Λ₀'(s)`; dividing by `Λ₀(1−s) = Λ₀(s)` yields
the oddness. An odd function's poles are symmetric about the fixed axis `Re = 1/2` — so the
frequencies (zeros) are forced into the ℤ/2-symmetric configuration. This is R5
(No-Privileged-Selection / self-duality) realized on the actual analytic drum. -/
theorem completed_logDeriv_feOdd (s : ℂ) :
    logDeriv completedRiemannZeta₀ (1 - s) = - logDeriv completedRiemannZeta₀ s := by
  -- the derivative of Λ₀ is FE-antisymmetric: Λ₀'(1−s) = −Λ₀'(s)
  have key : deriv completedRiemannZeta₀ (1 - s) = - deriv completedRiemannZeta₀ s := by
    have hfun : (fun z => completedRiemannZeta₀ (1 - z)) = completedRiemannZeta₀ := by
      funext z; exact completedRiemannZeta₀_one_sub z
    have h2 : deriv (fun z => completedRiemannZeta₀ (1 - z)) s
            = - deriv completedRiemannZeta₀ (1 - s) :=
      deriv_comp_const_sub completedRiemannZeta₀ 1 s
    rw [hfun] at h2
    linear_combination h2
  rw [logDeriv_apply, logDeriv_apply, key, completedRiemannZeta₀_one_sub]
  ring

/-- **REAL (frequency-face symmetry, from R5).** The FE-oddness sends the resonance-function's
behaviour at `ρ` to its negative at `1 − ρ`; in particular the frequency-set (poles/zeros) is
closed under the reflection `ρ ↦ 1 − ρ` — the same `feReflection`-closure shipped for the zero
set in `ADSOperatorGradeRHChain` (`completedZetaZeros_feClosed`). So the drum's self-duality and
the transverse-marker forcing (R5) act on the same ℤ/2-symmetric frequency configuration. -/
theorem resonance_reflection_symmetric (s : ℂ) :
    logDeriv completedRiemannZeta₀ (ADSOperatorGradeRHChain.feReflection s)
      = - logDeriv completedRiemannZeta₀ s := by
  rw [ADSOperatorGradeRHChain.feReflection]
  exact completed_logDeriv_feOdd s

/-! ## §3 — The drum-identification, assembled -/

/-- **REAL (assembled) — the drum is `−ζ'/ζ`, two faces across the continuation.** (i) the LENGTH
face: for `Re s > 1`, `−ζ'/ζ = ∑ Λ(n)n⁻ˢ`, the prime-length generating function (A_DS at the
multiplicative level); (ii) the SELF-DUALITY: the completed resonance-function is FE-odd, forcing
the frequency-set ℤ/2-symmetric (R5). The continuation carries the length data (`Re > 1`) to the
frequency data (the strip poles = zeros); the full pole-residue identity (the explicit formula)
and Weil positivity are the named ζ-shadow / no-other residual. -/
theorem drum_identification (s : ℂ) :
    (1 < s.re → LSeries (↗Λ) s = - deriv riemannZeta s / riemannZeta s) ∧
    (logDeriv completedRiemannZeta₀ (1 - s) = - logDeriv completedRiemannZeta₀ s) :=
  ⟨fun hs => drum_length_is_neg_logDeriv_zeta hs, completed_logDeriv_feOdd s⟩

/-! ## R-α verification

1. **REAL (0-sorry).** §1 (length face, Mathlib): `drum_length_is_neg_logDeriv_zeta`
   (`−ζ'/ζ = ∑ Λ(n)n⁻ˢ`), `length_decomposes_into_prime_periods` (`∑_{d∣n} Λ(d) = log n`).
   §2 (NEW): `completed_logDeriv_feOdd` — the completed log-derivative is FE-odd, genuine
   differential analysis carrying R5 (self-duality) on the actual drum; `resonance_reflection_symmetric`
   ties it to the `feReflection`-closure of the zero set.

2. **What this establishes.** The drum `−ζ'/ζ` is identified: its length face is the prime
   generating function (A_DS), and its resonance-function is self-dual under the FE (R5). The
   two faces meet across the analytic continuation — the length sum (`Re > 1`) continues to the
   function whose strip-poles are the frequencies (zeros). No operator-algebra apparatus is used:
   the drum is the character-diagonal `−ζ'/ζ`, stated natively.

3. **The further shadow recovery (RH is open).** The full pole-residue identity (`−ζ'/ζ`
   poles = zeros with residue = multiplicity — the explicit formula / Hadamard product) is the
   downstream convergent-shadow recovery (XVI). The FE-odd drum and its FE-symmetric zero set are the
   shadow's analytic structure; they do not prove RH, which is open.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms completed_logDeriv_feOdd
#print axioms drum_length_is_neg_logDeriv_zeta

end RET.Convergence.RHDrumIdentification
