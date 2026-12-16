/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHConverterCollapse — the converter's closing motion: dyad-symmetry + global-return ⟹ ½.

The dyad (`RHConverterDyadPrimeWiring`) gives the prime-generated resonances as FE-pairs `ρ ↔ 1 − ρ`,
symmetric about the over-determined `½`. The global self-closure
(`SelfClosureForcesRealFrequency`) gives that a returning mode has a real frequency. This module wires
the two into the collapse: a dyad-paired resonance whose global mode **self-closes** sits **on `½`** —
and its FE-pair `1 − ρ` becomes the conjugate `ρ̄`, i.e. the pair is fully self-dual.

The two motions, made one:
  · the **dyad-symmetry** pins the axis — the pair is symmetric about `½`, and on `½` the FE-partner
    `1 − ρ` IS the conjugate `ρ̄` (`fe_partner_eq_conj_iff`);
  · the **global-return** pins the reality — the self-closing mode has a real frequency, so the
    deviation `ρ − ½ = iλ` has zero real part (`SelfClosureForcesRealFrequency`).
Symmetric about `½` AND returning ⟹ on `½`.

## What this builds, and the input it runs on

REAL (0-sorry): `fe_partner_eq_conj_iff` (on `½`, the dyad pair is the conjugate pair — the self-dual
collapse); `converter_resonance_collapses` (a dyad-paired resonance whose global mode self-closes is on
`½`, its FE-pair the conjugate, its partner also a zero).

The input the collapse runs on is the **global-return** — that the ζ-zero's mode self-closes (returns
at a real period, with the deviation `ρ − ½ = iλ`). That is the spectral content: the resonances being
real. This module wires the converter's closing motion to it — the dyad-symmetry and the self-closure
meeting on `½`. Establishing the self-closure of the zero-modes (independently of their location) is the
spectral identification, the converter's last physical input.
-/

import RET.Convergence.RHConverterDyadPrimeWiring
import RET.Convergence.SelfClosureForcesRealFrequency
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHConverterCollapse

open Complex
open RET.Convergence.RHConverterFixedPointAssembly
open RET.Convergence.ADSOperatorGradeRHChain
open RET.Convergence.RHConverterDyadPrimeWiring

/-! ## §1 — The self-dual collapse: on `½`, the FE-pair IS the conjugate pair -/

/-- **REAL — the dyad pair collapses onto the conjugate exactly on `½`.** The FE-partner `1 − ρ`
equals the conjugate `ρ̄` iff `Re ρ = ½`: on the balance, the dyad pair `(ρ, 1 − ρ)` is the conjugate
pair `(ρ, ρ̄)` — the resonance is fully self-dual. -/
theorem fe_partner_eq_conj_iff (ρ : ℂ) :
    feReflection ρ = (starRingEnd ℂ) ρ ↔ ρ.re = 1 / 2 := by
  constructor
  · intro h
    have hre : (feReflection ρ).re = ((starRingEnd ℂ) ρ).re := by rw [h]
    rw [show feReflection ρ = 1 - ρ from rfl] at hre
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re] at hre
    linarith
  · intro h
    apply Complex.ext
    · rw [show feReflection ρ = 1 - ρ from rfl]
      simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith
    · rw [show feReflection ρ = 1 - ρ from rfl]
      simp only [Complex.sub_im, Complex.one_im, Complex.conj_im]; ring

/-! ## §2 — The collapse: dyad-symmetry + global-return ⟹ resonance on `½` -/

/-- **REAL (assembled) — the converter's closing motion.** A prime-generated resonance `ρ` (a
dyad-paired ζ-zero) whose global mode **self-closes** — returns at a real period `T ≠ 0`, with the
deviation `ρ − ½ = iλ` and `e^{iTλ} • ψ = ψ` (`ψ ≠ 0`) — collapses onto the balance `½`. Moreover its
FE-pair `1 − ρ` becomes the conjugate `ρ̄` (the resonance is self-dual), and the partner is itself a
prime-generated harmonic (the dyad). The **dyad-symmetry** (the partner is a zero, `hρ`) and the
**global-return** (the self-closure, `hclose`) meet on `½`. -/
theorem converter_resonance_collapses
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : ℂ) (hρ : ρ ∈ completedZetaZeros)
    (lam : ℂ) (T : ℝ) (hT : T ≠ 0) (ψ : H) (hψ : ψ ≠ 0)
    (hcoord : ρ - (1 / 2 : ℂ) = Complex.I * lam)
    (hclose : Complex.exp ((T : ℂ) * Complex.I * lam) • ψ = ψ) :
    ρ.re = 1 / 2 ∧
    feReflection ρ = (starRingEnd ℂ) ρ ∧
    feReflection ρ ∈ completedZetaZeros := by
  have hhalf : ρ.re = 1 / 2 :=
    SelfClosureForcesRealFrequency.self_closing_zero_on_critical_line ρ lam hcoord T hT ψ hψ hclose
  exact ⟨hhalf, (fe_partner_eq_conj_iff ρ).mpr hhalf, harmonics_FE_paired ρ hρ⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `fe_partner_eq_conj_iff` (on `½`, the FE-pair `1 − ρ` is the conjugate
   `ρ̄` — the self-dual collapse); `converter_resonance_collapses` (the assembled closing motion: a
   dyad-paired resonance whose global mode self-closes is on `½`, its FE-pair the conjugate, its
   partner also a zero).

2. **The two motions, made one.** The dyad-symmetry (`harmonics_FE_paired`, the partner is a zero;
   the pair symmetric about `½`) pins the axis; the global-return
   (`SelfClosureForcesRealFrequency.self_closing_zero_on_critical_line`, the self-closing mode has a
   real frequency) pins the reality. Symmetric about `½` and returning ⟹ on `½`.

3. **The input.** The collapse runs on the global-return — that the ζ-zero's mode self-closes
   (`hclose`, with the coordinate `hcoord`). That is the spectral content: the resonances being real.
   This module wires the converter's closing motion to it; establishing the self-closure of the
   zero-modes independently of their location is the spectral identification.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** Via `Complex.ext` / `linarith` / `ring` and the
   shipped `self_closing_zero_on_critical_line` + `harmonics_FE_paired`. `#print axioms` guard below.
-/

#print axioms fe_partner_eq_conj_iff

#print axioms converter_resonance_collapses

end RET.Convergence.RHConverterCollapse
