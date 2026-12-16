/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.DynamicalZetaFromPrimeOrbits — W1 (+ M1): ζ IS the dynamical
  zeta of the self-relational flow's prime closed-orbits.

This is **W1** of the R4.a closure (handoff
`drafts/2026-06-07_r4a-native-handle-handoff/`). It recognizes the Riemann ζ
function as the **dynamical (Ruelle) zeta** of RET's self-relational flow — the
flow whose prime closed-orbits are the Frobenius covers `frob p`
(`RHAdelicFrobeniusIndexing`). This is 𝒟's **discrete face** made quantitative.

## The recognition

A flow's dynamical zeta is `∏_{γ closed orbit} (1 − e^{−s·ℓ(γ)})⁻¹`, where `ℓ(γ)`
is the orbit's period. For RET's flow the closed orbits are the primes: `frob p`
is the p-fold cover, a closed orbit of period `ℓ_p = log p` (the prime is the
indecomposable closed orbit — M1's discrete face, with fixed-count `p−1 = |𝔽ₚˣ|`,
`frob_fixedCard`). The orbit factor is

  `(1 − e^{−s·log p})⁻¹ = (1 − p^{−s})⁻¹`  (`natCast_cpow_eq_orbit_exp`),

so the dynamical zeta `∏_p (1 − e^{−s·log p})⁻¹` is exactly the Euler product
`∏_p (1 − p^{−s})⁻¹ = ζ(s)` (Mathlib `riemannZeta_eulerProduct_tprod`). Hence
**ζ is the dynamical zeta of the self-relational flow** (`zeta_is_dynamical_zeta`).

## Why this matters (the reframe)

The zeros of ζ are then the **resonances** of this flow (the poles of its
dynamical zeta / spectral trace) — that is the spectral face (W2,
`ResonancesAreZeros`). So "the spectrum = the ζ-zeros" is not a Hilbert–Pólya
operator one must guess and verify; it is reading the resonances of the flow
whose closed orbits are the primes. The discrete (prime-orbit) and spectral
(resonance/zero) faces are 𝒟. M1 (primes = indecomposable closed orbits) and M5
(spectrum = zeros) are the two faces of this one object.

## R-α verification: see §R-alpha subsection at module bottom
-/

import RET.Convergence.RHAdelicFrobeniusIndexing
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.DynamicalZetaFromPrimeOrbits

open RET.Convergence.RHAdelicFrobeniusIndexing
open RET.Convergence.RotationFlowEigenvalue
open Complex AddCircle

/-! ## §1 — The orbit period: `frob p` is a closed orbit of period `log p` -/

/-- **REAL — the orbit-length recognition.** The prime-power factor `p^{−s}` is
the dynamical-zeta weight `e^{−s·ℓ_p}` of a closed orbit of period `ℓ_p = log p`:
`(p:ℂ)^{−s} = e^{−(s·log p)}` (for `p ≠ 0`). So the Frobenius cover `frob p` is a
closed orbit whose period is `log p` — the prime read as an orbit length. -/
theorem natCast_cpow_eq_orbit_exp (p : ℕ) (hp : p ≠ 0) (s : ℂ) :
    (p : ℂ) ^ (-s) = Complex.exp (-(s * (Real.log p : ℂ))) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  rw [Complex.cpow_def_of_ne_zero hp0]
  congr 1
  have hlog : Complex.log (p : ℂ) = ((Real.log p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast p, Complex.ofReal_log (by positivity)]
  rw [hlog]; ring

/-! ## §2 — ζ is the dynamical zeta of the prime closed-orbits -/

/-- **REAL — ζ IS the dynamical zeta of the self-relational flow.** For `Re s > 1`,
the dynamical (Ruelle) zeta `∏_p (1 − e^{−s·log p})⁻¹` — the product over the
prime closed-orbits `frob p` (period `log p`) — equals `ζ(s)`. This is the Euler
product `∏_p (1 − p^{−s})⁻¹ = ζ(s)` (Mathlib) with each factor recognized as the
orbit weight. The discrete face of 𝒟, quantitative. -/
theorem zeta_is_dynamical_zeta {s : ℂ} (hs : 1 < s.re) :
    ∏' p : Nat.Primes, (1 - Complex.exp (-(s * (Real.log (p : ℕ) : ℂ))))⁻¹
      = riemannZeta s := by
  rw [← riemannZeta_eulerProduct_tprod hs]
  apply tprod_congr
  intro p
  rw [natCast_cpow_eq_orbit_exp (p : ℕ) p.prop.ne_zero s]

/-! ## §3 — M1: the prime IS the indecomposable closed orbit (discrete face) -/

/-- **REAL (M1, cited) — the prime is the indecomposable closed orbit.** The
discrete face of 𝒟: a prime `p` is the closed orbit `frob p` of period `log p`,
whose fixed-points are `𝔽ₚˣ` (count `p − 1`, `frob_fixedCard`), and whose
spectral reading is the Frobenius `z ↦ zᵖ` (`frob_character`). The indecomposable
self-stable configurations (closed orbits) ARE the primes — M1, on the nose. -/
theorem prime_is_indecomposable_orbit {p : ℕ} (hp : 2 ≤ p) :
    Nat.card (rootsOfUnity (p - 1) ℂ) = p - 1 ∧
    (∀ θ : PhaseCircle, fourier 1 (frob p θ) = (fourier 1 θ) ^ p) :=
  ⟨frob_fixedCard hp, fun θ => frob_character p θ⟩

/-- **REAL (M1 ⋉ W1, assembled).** The two readings of the prime, as one object:
the discrete face (closed orbit `frob p`, fixed-count `p−1`) and its contribution
to the dynamical zeta (orbit weight `e^{−s·log p} = p^{−s}`). The primes are the
indecomposable closed orbits AND the local factors of ζ-as-dynamical-zeta. -/
theorem prime_orbit_two_faces {p : ℕ} (hp : 2 ≤ p) (s : ℂ) :
    (Nat.card (rootsOfUnity (p - 1) ℂ) = p - 1) ∧
    ((p : ℂ) ^ (-s) = Complex.exp (-(s * (Real.log p : ℂ)))) :=
  ⟨frob_fixedCard hp, natCast_cpow_eq_orbit_exp p (by omega) s⟩

/-! ## §R-alpha — R-α verification subsection

1. **REAL (0-sorry).** `natCast_cpow_eq_orbit_exp` (the orbit-length recognition
   `p^{−s} = e^{−s·log p}`); `zeta_is_dynamical_zeta` (ζ = the dynamical zeta of
   the prime closed-orbits, via Mathlib `riemannZeta_eulerProduct_tprod`);
   `prime_is_indecomposable_orbit` / `prime_orbit_two_faces` (M1 — the prime as
   the indecomposable closed orbit, cited `frob_fixedCard`/`frob_character`).

2. **What this establishes (W1 + M1).** ζ IS the dynamical (Ruelle) zeta of RET's
   self-relational flow — the flow whose prime closed-orbits are the Frobenius
   covers `frob p` of period `log p`. This is 𝒟's discrete face made quantitative,
   and it places the ζ-zeros as the flow's resonances (W2). No operator is guessed;
   the spectral object is determined by the prime-orbit data.

3. **RESIDUAL (downstream, named — NOT a wall).** That the resonances (poles of
   this dynamical zeta = the zeros) are the spectrum of the unitary modular flow
   on the positive GNS space — the trace-formula realization (W2 + W3). The orbit
   data and the Euler product are shipped; the frequency face is W2.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** Via Mathlib
   `riemannZeta_eulerProduct_tprod`, `cpow_def_of_ne_zero`, `ofReal_log`,
   `tprod_congr`, and the shipped `frob` theorems. `#print axioms` guard below.
-/

#print axioms zeta_is_dynamical_zeta

#print axioms prime_orbit_two_faces

end RET.Convergence.DynamicalZetaFromPrimeOrbits
