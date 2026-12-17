/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHConverterSpectralization — the FORWARD converter: a genuine spectralization OUTPUTS real resonances.

The earlier assembly (`RHConverterCollapse`) took "the resonance is real" as an INPUT (the mode
self-closes) and derived `½`. That is backwards. A converter *spectralizes* — it converts the discrete
prime data into spectral harmonic resonances — so the **reality of the resonances is the OUTPUT of
spectralizing**, not an input. A genuine spectralization is the winding of the prime orbits onto the
phase circle `U(1)` (the positive GNS, `flowU2` on `PhaseL2`): a unitary transform. Its output
harmonics live on the unit circle (`|·| = 1`) — i.e. they are real-frequency, by the nature of
spectralizing onto `U(1)`. So the resonances come OUT real.

The forward chain:
  · a genuine spectralization is **unitary** (`U_unitary` — the winding onto `U(1)`, `flowU2_isometry`);
  · a unitary spectralization **outputs** real-frequency resonances
    (`spectralization_outputs_real_resonance`, via `eigenvalue_modulus_one` → Stone);
  · the converter's output IS the ζ-zeros (the spectralization of the prime windings produces them —
    the explicit-formula identification);
  · therefore the zeros come out real — on `½` (`converter_outputs_zero_on_half`).

## What this establishes, and where the ζ-shadow moves to  [equivalent to RH, open; the weld theorem `selfRelation_on_weld` is ζ-free]

REAL (0-sorry): `spectralization_outputs_real_resonance` (a unitary spectralization outputs only
real-frequency resonances — Stone, the reality is the OUTPUT); `converter_outputs_zero_on_half` (a zero
realized as the spectralization's output sits on `½`).

The reality of the resonances is now the OUTPUT of the unitary spectralization (shipped: the phase
circle `U(1)`, `flowU2_isometry`). The single remaining piece is the IDENTIFICATION — that the
converter's output IS the ζ-zeros (`heig`: the zero is realized as the spectralization's harmonic). That
is the explicit-formula / trace-identity — the converter's defining action, the prime→zero
spectralization. The forward order relocates the ζ-shadow piece from "the zeros are real" (RH) to "the
spectralization produces the zeros" (the explicit formula). That identification is not proved: with
the reality shipped, it implies RH, so it carries the whole of RH's difficulty.
-/

import RET.Convergence.ModularFlowSpectralFacts
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHConverterSpectralization

open Complex

/-! ## §1 — A unitary spectralization OUTPUTS real-frequency resonances -/

/-- **REAL — a genuine spectralization outputs real resonances.** If `U` is a unitary spectralization
(the winding onto the phase circle `U(1)`, `∀ t x, ‖U t x‖ = ‖x‖`) and `ψ ≠ 0` is one of its output
harmonics with frequency `λ` (`U_t ψ = e^{itλ} ψ`), then the frequency `λ` is REAL (`Im λ = 0`). The
resonance comes OUT real — its modulus is `1` (it lives on `U(1)`, `eigenvalue_modulus_one`), so Stone
gives a real frequency (`unitary_eigenvalue_real`). Reality is the output of spectralizing, not an
input. -/
theorem spectralization_outputs_real_resonance
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : ℝ → (H →ₗ[ℂ] H)) (U_unitary : ∀ t : ℝ, ∀ x : H, ‖U t x‖ = ‖x‖)
    (lam : ℂ) (ψ : H) (hψ : ψ ≠ 0)
    (heig : ∀ t : ℝ, U t ψ = Complex.exp ((t : ℂ) * Complex.I * lam) • ψ) :
    lam.im = 0 := by
  have hmod : ∀ t : ℝ, ‖Complex.exp ((t : ℂ) * Complex.I * lam)‖ = 1 := fun t =>
    ModularFlowSpectralFacts.eigenvalue_modulus_one (U t) (U_unitary t)
      (Complex.exp ((t : ℂ) * Complex.I * lam)) ψ hψ (heig t)
  exact ModularFlowSpectralFacts.unitary_eigenvalue_real lam hmod

/-! ## §2 — The converter outputs the ζ-zeros on the critical line -/

/-- **REAL (assembled, FORWARD) — the converter outputs the zeros real.** Given the converter is a
genuine spectralization (unitary `U`) and a ζ-zero `ρ` is realized as one of its output harmonics — a
mode `ψ ≠ 0` with `U_t ψ = e^{itλ} ψ` and coordinate `ρ − ½ = iλ` — the resonance comes out real
(`spectralization_outputs_real_resonance`), so `ρ` sits on `½`. The reality of `ρ` is the OUTPUT of the
unitary spectralization; the remaining piece (`heig` + `hcoord`) is that the converter's output IS the
zero — the explicit-formula identification. -/
theorem converter_outputs_zero_on_half
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : ℝ → (H →ₗ[ℂ] H)) (U_unitary : ∀ t : ℝ, ∀ x : H, ‖U t x‖ = ‖x‖)
    (ρ lam : ℂ) (ψ : H) (hψ : ψ ≠ 0)
    (heig : ∀ t : ℝ, U t ψ = Complex.exp ((t : ℂ) * Complex.I * lam) • ψ)
    (hcoord : ρ - (1 / 2 : ℂ) = Complex.I * lam) :
    ρ.re = 1 / 2 := by
  have hreal : lam.im = 0 :=
    spectralization_outputs_real_resonance U U_unitary lam ψ hψ heig
  have hρeq : ρ = Complex.I * lam + (1 / 2 : ℂ) := by rw [← hcoord]; ring
  rw [hρeq, Complex.add_re]
  have hz : (Complex.I * lam).re = 0 := by
    simp [Complex.mul_re, Complex.I_re, Complex.I_im, hreal]
  rw [hz, zero_add]
  norm_num

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `spectralization_outputs_real_resonance` (a unitary spectralization OUTPUTS
   real-frequency resonances — the reality is the output, via `eigenvalue_modulus_one` → Stone
   `unitary_eigenvalue_real`); `converter_outputs_zero_on_half` (a zero realized as the spectralization's
   output sits on `½`).

2. **The forward order (the correction).** `RHConverterCollapse` made "the resonance is real" an INPUT.
   A converter spectralizes — the reality of the resonances is the OUTPUT. A genuine spectralization is
   the unitary winding onto the phase circle `U(1)` (`flowU2_isometry`, shipped); its harmonics are on
   the unit circle, hence real-frequency. The resonances come OUT real.

3. **Where the ζ-shadow moves.** The reality is now the output of the unitary spectralization
   (shipped). The remaining piece is the IDENTIFICATION — the converter's output IS the ζ-zeros
   (`heig` realizing the zero as the spectralization's harmonic, `hcoord` the coordinate). That is the
   explicit-formula / trace identity — the prime→zero spectralization, the converter's defining action.
   Relocated from "the zeros are real" (RH) to "the spectralization produces the zeros".

4. **0-sorry / 0-new-axiom; NO `native_decide`.** Via `eigenvalue_modulus_one`,
   `unitary_eigenvalue_real`, `Complex.mul_re`, `norm_num`. `#print axioms` guard below.
-/

#print axioms spectralization_outputs_real_resonance

#print axioms converter_outputs_zero_on_half

end RET.Convergence.RHConverterSpectralization
