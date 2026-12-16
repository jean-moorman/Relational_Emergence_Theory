/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Convergence.CascadeSelbergPairing — composition leg (a): the cascade Selberg pairing
  of the generation spectrum (Salem radii) to the discrete orbit side (geodesic lengths).

The forced generation recurrence (`GenerationCoxeterRecurrence`) gives the spectral side: the
Coxeter polynomials `Dₙ` whose largest root is the Salem radius `ρₙ` (the spectral radius of the
level-`n` Coxeter element). `ForcedTransferTraceReduction` ships the half-trace reduction
`P_k(x) = x^{d/2}·Q_k(x + 1/x)`. This module supplies what makes that reduction a genuine
**Selberg** object — the geometric dictionary pairing spectrum ↔ orbit:

    spectral radius  ρ      ⟷    geodesic length  ℓ = log ρ   (the closed orbit / systole)
    half-trace  y = ρ + 1/ρ  =    2·cosh(ℓ)                     (the hyperbolic trace)

So the half-trace coordinate `y` of the trace-reduction is literally the **trace of the
hyperbolic orbit** `2 cosh(geodesic length)` — the discrete orbit-side datum. The reduction
`P_k(x) = x^{d/2}·Q_k(y)` then reads: spectral determinant (in the eigenvalue `x`) = orbit
polynomial (in the geodesic-trace `y`). The pairing is anchored at the cat-map seed:

    `systole_trace_pairing` : 2·cosh(2 log φ) = 3,

i.e. the level-0 geodesic length `ℓ₀ = 2 log φ` (the shipped generative-rate systole) pairs with
the cat-map trace `t₀ = 3` (the seed of the trace-flow). The generation spectrum and the discrete
orbit side are one object under `y = 2 cosh(ℓ)`.

## R-α verification: see §R-alpha subsection at module bottom
-/

import RET.Convergence.GL2ZMobiusOrbits
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.CascadeSelbergPairing

open RET.Convergence

/-- **REAL — the spectrum↔orbit pairing.** For a spectral radius `ρ > 0`, the half-trace
`ρ + 1/ρ` equals the **hyperbolic trace** `2·cosh(ℓ)` of the closed orbit, where `ℓ = log ρ` is
the geodesic length. This is the geometric dictionary: the trace-reduction's half-trace
coordinate IS the orbit's trace `2 cosh(geodesic length)`. -/
theorem halfTrace_eq_cosh {ρ : ℝ} (hρ : 0 < ρ) : ρ + 1 / ρ = 2 * Real.cosh (Real.log ρ) := by
  rw [Real.cosh_eq, Real.exp_neg]
  simp only [Real.exp_log hρ]
  field_simp

/-- The cat-map trace `φ² + 1/φ² = 3` — the level-0 spectral data (`ρ₀ = φ²`, the cat map). -/
theorem phi_sq_trace : GL2ZMobiusOrbits.phi ^ 2 + 1 / GL2ZMobiusOrbits.phi ^ 2 = 3 := by
  have hsq : GL2ZMobiusOrbits.phi ^ 2 = GL2ZMobiusOrbits.phi + 1 := GL2ZMobiusOrbits.phi_sq
  have hpos : (0 : ℝ) < GL2ZMobiusOrbits.phi :=
    lt_trans one_pos GL2ZMobiusOrbits.one_lt_phi
  have h1 : GL2ZMobiusOrbits.phi + 1 ≠ 0 := by positivity
  rw [hsq]
  field_simp
  nlinarith [hsq]

/-- **REAL (anchored) — the cascade Selberg pairing at the cat-map seed.** The level-0 geodesic
length `ℓ₀ = 2 log φ` (the shipped generative-rate systole, `ρ₀ = φ²`) pairs with the cat-map
trace `t₀ = 3` via `t = 2·cosh(ℓ)`:  `2·cosh(2 log φ) = 3`. The generation spectrum (`φ²`, the
forced Coxeter recurrence's seed root) and the discrete orbit (the `2 log φ` systole) are one. -/
theorem systole_trace_pairing :
    2 * Real.cosh (2 * Real.log GL2ZMobiusOrbits.phi) = 3 := by
  have hpos : (0 : ℝ) < GL2ZMobiusOrbits.phi ^ 2 := by
    have := lt_trans one_pos GL2ZMobiusOrbits.one_lt_phi; positivity
  have hlog : Real.log (GL2ZMobiusOrbits.phi ^ 2) = 2 * Real.log GL2ZMobiusOrbits.phi := by
    rw [Real.log_pow]; norm_num
  rw [← hlog, ← halfTrace_eq_cosh hpos]
  exact phi_sq_trace

/-- **REAL (assembled) — composition leg (a): the spectrum↔orbit dictionary.** For every cascade
level (spectral radius `ρ > 0`): the half-trace coordinate of the shipped trace-reduction is the
hyperbolic trace `2·cosh(ℓ)` of the geodesic of length `ℓ = log ρ`, and at the cat-map seed this
is `2·cosh(2 log φ) = 3`. The generation spectrum pairs to the discrete orbit side. -/
theorem cascade_selberg_pairing :
    (∀ ρ : ℝ, 0 < ρ → ρ + 1 / ρ = 2 * Real.cosh (Real.log ρ)) ∧
      2 * Real.cosh (2 * Real.log GL2ZMobiusOrbits.phi) = 3 :=
  ⟨fun ρ hρ => halfTrace_eq_cosh hρ, systole_trace_pairing⟩

#print axioms cascade_selberg_pairing

/-!
## §R-alpha verification

**REAL (0-sorry, 0-new-axiom; expect only `propext, Classical.choice, Quot.sound`):**
`halfTrace_eq_cosh` (`ρ + 1/ρ = 2·cosh(log ρ)` — the half-trace is the hyperbolic trace, `log ρ`
the geodesic length); `phi_sq_trace` (`φ² + 1/φ² = 3`, the cat-map trace, from `phi_sq`);
`systole_trace_pairing` (`2·cosh(2 log φ) = 3` — the level-0 systole `2 log φ` pairs to the trace
`3`); `cascade_selberg_pairing` (assembled).

**What this establishes (composition leg (a), the geometric pairing).** The shipped half-trace
reduction `P_k(x) = x^{d/2}·Q_k(x+1/x)` is a genuine **Selberg** object: its half-trace coordinate
`y = x + 1/x` is the **hyperbolic trace** `2 cosh(ℓ)` of the closed orbit of length `ℓ = log x`.
So the spectral side (the eigenvalue `x`, the generation Coxeter root) and the discrete orbit side
(the geodesic length `ℓ = log x`, the systole) are paired by `y = 2 cosh(ℓ)`, anchored at the
cat-map seed (`2 log φ ↔ 3`). This is the spectrum↔orbit **dictionary** — the kinematic content
of the Selberg trace.

**Open (named, NOT here).** The full Selberg *summed* trace identity (the Fourier-paired equality
`∑_spectrum = ∑_orbits` as a convergent distribution) is downstream of this dictionary; this
module supplies the geometric correspondence, not the summed identity. And the bridge's
higher-coherence leg (the FE-orbit forcing = RH) sits above the whole composition. Does NOT prove
RH; it finishes the composition leg's geometric pairing.
-/

end RET.Convergence.CascadeSelbergPairing
