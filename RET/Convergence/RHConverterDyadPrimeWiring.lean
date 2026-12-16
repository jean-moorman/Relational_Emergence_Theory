/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHConverterDyadPrimeWiring — part 4 (the dyad) wired to the prime-orbit input.

The prime windings (part 1) generate the drum `−ζ'/ζ = ∑ₙ Λ(n) n⁻ˢ` — the length-generating
function of the prime orbits, read through the bridge `x = Mellin` (part 2). Its poles off the
identity baseline (the `s = 1` pole, residue 1) are the GENERATIVE harmonics — the ζ-zeros (each
zero is a drum pole, `GlobalExplicitFormulaPoleZero`).

This module wires those prime-generated harmonics to the dyad (part 4,
`RHConverterFixedPointAssembly`): the zeros come in FE dyad-pairs `ρ ↔ 1 − ρ`
(`ADSOperatorGradeRHChain.completedZetaZeros_feClosed`), whose scales are dyad-balanced about the
converter's over-determined `½` (`dyad_balance_point`), each pair collapsing onto `½` exactly when
the zero sits on the critical line.

So the converter's resonances (the prime-generated zeros) ARE the dyad's harmonics, paired about the
`σ = ½` the backbone over-determines. What this establishes: the dyad STRUCTURE — FE-pairing about
`½` — on the actual prime-generated zeros. What it leaves to the spectral content: the collapse of
each pair ONTO `½` (the zero on the line), i.e. the resonances being real (RH).
-/

import RET.Convergence.RHConverterFixedPointAssembly
import RET.Convergence.ADSOperatorGradeRHChain
import RET.Convergence.RHDrumIdentification
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHConverterDyadPrimeWiring

open Complex
open ArithmeticFunction
open scoped LSeries.notation
open RET.Convergence.RHConverterFixedPointAssembly
open RET.Convergence.ADSOperatorGradeRHChain

/-! ## §1 — The prime input: the windings' drum is the von Mangoldt prime side -/

/-- **REAL (cited) — the prime input.** The prime windings' length-generating drum is
`∑ₙ Λ(n) n⁻ˢ = −ζ'/ζ` for `Re s > 1` (the prime orbit-lengths `{log p}` summed through the bridge
`x = Mellin`, part 2). This is the multiplicative input the dyad acts on. -/
theorem prime_input_is_drum {s : ℂ} (hs : 1 < s.re) :
    LSeries (↗Λ) s = - deriv riemannZeta s / riemannZeta s :=
  RHDrumIdentification.drum_length_is_neg_logDeriv_zeta hs

/-! ## §2 — The prime-generated harmonics (the zeros) come in FE dyad-pairs -/

/-- **REAL — the prime-generated harmonics are FE-paired.** Each ζ-zero `ρ` (a pole of the drum
`−ζ'/ζ`, the prime-generated harmonic) has its FE-partner `1 − ρ` also a zero — the dyad pair. -/
theorem harmonics_FE_paired (ρ : ℂ) (hρ : ρ ∈ completedZetaZeros) :
    feReflection ρ ∈ completedZetaZeros :=
  completedZetaZeros_feClosed ρ hρ

/-- **REAL — a harmonic's scale and its FE-partner's are dyad-balanced about `½`.**
`(1 − ρ).re = feScale ρ.re`: the FE-partner sits at the reflected scale `1 − σ`. -/
theorem harmonic_partner_real_part (ρ : ℂ) :
    (feReflection ρ).re = feScale ρ.re := by
  unfold feReflection feScale
  rw [Complex.sub_re, Complex.one_re]

/-- **REAL — a prime-generated harmonic sits on the converter's balance-point exactly at scale `½`.**
Part 4 (`dyad_balance_point`) applied to the prime-generated zero `ρ`: its FE-pair collapses (the
zero on the line) iff `ρ.re = ½`. -/
theorem harmonic_on_balance_iff (ρ : ℂ) :
    feScale ρ.re = ρ.re ↔ ρ.re = balance :=
  dyad_balance_point ρ.re

/-! ## §3 — The wiring, assembled -/

/-- **REAL (assembled) — the dyad wired to the prime-orbit input.** For every prime-generated
harmonic `ρ` (a ζ-zero, a pole of the drum `−ζ'/ζ = ∑ₙ Λ(n) n⁻ˢ`): (1) its FE-partner `1 − ρ` is
also a harmonic — the dyad pair; (2) their scales are FE-balanced about `½`; (3) the pair collapses
onto the converter's over-determined balance `½` exactly when `ρ.re = ½`. So the prime windings'
resonances ARE the dyad's harmonics, paired about the over-determined `½`; the collapse onto `½`
(the zero on the line) is the spectral content. -/
theorem dyad_wired_to_prime_input (ρ : ℂ) (hρ : ρ ∈ completedZetaZeros) :
    (feReflection ρ ∈ completedZetaZeros) ∧
    ((feReflection ρ).re = feScale ρ.re) ∧
    (feScale ρ.re = ρ.re ↔ ρ.re = balance) :=
  ⟨harmonics_FE_paired ρ hρ, harmonic_partner_real_part ρ, harmonic_on_balance_iff ρ⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `prime_input_is_drum` (the prime input `∑ₙ Λ(n) n⁻ˢ = −ζ'/ζ`, cited
   `RHDrumIdentification`/Mathlib); `harmonics_FE_paired` (the prime-generated zeros are FE-closed,
   cited `completedZetaZeros_feClosed`); `harmonic_partner_real_part` (`(1−ρ).re = feScale ρ.re`);
   `harmonic_on_balance_iff` (part 4 `dyad_balance_point` on the zero); capstone
   `dyad_wired_to_prime_input` (the prime-generated harmonics are dyad-pairs about the over-determined
   `½`).

2. **The wiring.** The object the dyad (part 4) acts on is `completedZetaZeros` — the ζ-zeros, which
   are the poles of the drum `−ζ'/ζ = ∑ₙ Λ(n) n⁻ˢ` (the prime windings, parts 1+2). The dyad's
   FE-pairing (`ρ ↔ 1 − ρ`) on these is the prime-generated resonances paired about the converter's
   over-determined `σ = ½` (`RHConverterFixedPointAssembly`).

3. **Scope.** This establishes the dyad STRUCTURE (FE-pairing about `½`) on the prime-generated
   zeros. It does not collapse each pair ONTO `½` (the zero on the line) — that is the spectral
   content (the resonances real), downstream.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms prime_input_is_drum

#print axioms dyad_wired_to_prime_input

end RET.Convergence.RHConverterDyadPrimeWiring
