/-
Copyright (c) 2026 RET program. GPL-3.0.

# ModularHamiltonianAsCascadeLengths — unmasking trace-scaling aspect #7 (the last): the modular
  Hamiltonian / KMS is the cascade systole-LENGTH operator + the scale parameter + the generative
  zeta — not a Tomita `−log Δ` / thermal `β` apparatus.

`CascadeModularHamiltonian` builds the operator natively in content (the diagonal of the cascade
systoles `c_k = 2 ln ρ_k`, self-adjoint, unitary flow) but reads it through the Tomita/KMS mask
("modular Hamiltonian `−log Δ`", "KMS mode energies", "partition function `Z(β)`", "canonical KMS
scale `β=1`", "Connes positivity"). This module strips that:

  · **The spectrum is the cascade systole-LENGTHS** (geodesic lengths `c_k = 2 ln ρ_k`), native
    division-algebra arithmetic (`modHamiltonian_eigenvector`). The "mode energies" *are* the cascade
    lengths — there is no separate thermal energy.
  · **The ground energy IS the L3 generative rate.** `systole φ = 2 log φ`
    (`ground_energy_eq_generative_rate`), and `exp(systole φ) = φ²` — exactly the trace-scaling factor
    of #1 (`ground_exp_eq_trace_scaling`). So the Hamiltonian's lowest energy is the octonionic break's
    generative rate (the φ-systole); the spectrum is the cascade's *generation rates*, not abstract
    energies.
  · **The flow is the unitary cascade-length flow** (`modFlow_eigenvalue_unit`): the real systole
    `c_k` gives a modulus-1 frequency — self-adjoint `H` ⟹ unitary flow. No Tomita `Δ^{it}` needed; the
    flow is the lengths run as phases.
  · **The "KMS partition function" is the generative zeta over the systole-lengths.** `cascadeZeta β` =
    `∏_k (1 − e^{−β c_k})⁻¹` — the Euler product over the cascade modes (the dynamical zeta); `β` is the
    cascade scale, not an inverse temperature.

## HONEST SCOPE — unmasks #7 (the apparatus is now fully unmasked); the CLOSURE is STILL open

REAL (0-sorry): the modular Hamiltonian re-sourced as the cascade-length operator (spectrum = the
systole-lengths, ground = the L3 generative rate `2 log φ`, `exp` = `φ²`); the unitary cascade-length
flow; the native generative zeta `cascadeZeta`. No Tomita, no thermal `β`, no Connes positivity.

With #7 the trace-scaling apparatus is **fully unmasked (7/7)**. But this does **NOT** derive the
closure — the keystone (`cascadeZeta`'s continuation-zeros on `Re = ½` at `β = 1` = the discrete–spectral
coherence = the L3→L2 return's closure = RH) is **untouched**, and is to be RE-ASSESSED with the now
fully-native structure, **not** assumed reachable. No ζ-zero, no membership, no positivity here.
-/

import RET.Convergence.CascadeModularHamiltonian
import RET.Convergence.TraceScalingAsHopfReturn
import RET.Convergence.TypeIII1FromCascadeScaling
import RET.Convergence.GL2ZMobiusOrbits
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.ModularHamiltonianAsCascadeLengths

open RET.Convergence.CascadeModularHamiltonian
open RET.Convergence.GL2ZMobiusOrbits (phi one_lt_phi)
open RET.Convergence.TypeIII1FromCascadeScaling (traceScale)

/-! ## §1 — The spectrum is the cascade systole-LENGTHS (geodesic lengths, native arithmetic) -/

/-- **REAL (cited) — the Hamiltonian's spectrum is the cascade systole-lengths.** Each cascade mode is
an eigenvector with eigenvalue the systole `c_k = 2 ln ρ_k` (`modHamiltonian_eigenvector`). The
"modular mode energies" are the geodesic lengths of the division-algebra cascade — native arithmetic,
not abstract thermal energies. -/
theorem spectrum_is_systole_lengths {n : ℕ} (ρ : Fin n → ℝ) (k : Fin n) :
    (modHamiltonian ρ).mulVec (Pi.single k (1 : ℂ) : Fin n → ℂ)
      = (systole (ρ k) : ℂ) • (Pi.single k (1 : ℂ) : Fin n → ℂ) :=
  modHamiltonian_eigenvector ρ k

/-! ## §2 — The ground energy IS the L3 generative rate (ties #7 to #1) -/

/-- **REAL — the ground energy is the L3 generative rate `2 log φ`.** The lowest cascade systole is
`systole φ = 2 log φ` — the octonionic break's forced generative rate (the φ-systole). The
Hamiltonian's spectrum is the cascade's *generation rates*. -/
theorem ground_energy_eq_generative_rate : systole phi = 2 * Real.log phi := rfl

/-- **REAL — `exp` of the ground energy is the trace-scaling factor `φ²` (#1).** `exp(systole φ) = φ²`
= `traceScale (2 log φ) 1`: the Hamiltonian's ground energy, exponentiated, is exactly the trace-scaling
factor of aspect #1 (the L3 break's generative eigenvalue). The modular-Hamiltonian energies and the
trace-scaling rate are one object — the cascade systole-lengths. -/
theorem ground_exp_eq_trace_scaling :
    Real.exp (systole phi) = traceScale (2 * Real.log phi) 1 := by
  rw [ground_energy_eq_generative_rate, TraceScalingAsHopfReturn.traceScale_unit_eq_phiSq,
    show 2 * Real.log phi = Real.log (phi ^ 2) by rw [Real.log_pow]; push_cast; ring]
  exact Real.exp_log (by have := one_lt_phi; positivity)

/-! ## §3 — The flow is the unitary cascade-length flow (lengths run as phases) -/

/-- **REAL (cited) — the flow is unitary.** `e^{itH}` acts on the cascade mode `e_k` by `e^{it·c_k}`,
modulus 1 (`modFlow_eigenvalue_unit`): the real systole-length `c_k` gives a pure phase. The "modular
flow `Δ^{it}`" is the cascade lengths run as phases — self-adjoint ⟹ unitary, no Tomita apparatus. -/
theorem flow_is_unitary_length_flow {n : ℕ} (ρ : Fin n → ℝ) (t : ℝ) (k : Fin n) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (systole (ρ k) : ℂ))‖ = 1 :=
  modFlow_eigenvalue_unit ρ t k

/-! ## §4 — The "KMS partition function" is the generative zeta over the systole-lengths -/

/-- **The cascade generative zeta** over the systole-lengths: `Z(β) = ∏_k (1 − e^{−β c_k})⁻¹`, the
Euler product over the cascade modes. This is the "KMS partition function" re-sourced natively — `β`
is the cascade *scale* (the modular-time / cover parameter, #3), not an inverse temperature. -/
noncomputable def cascadeZeta {n : ℕ} (β : ℝ) (ρ : Fin n → ℝ) : ℂ :=
  ∏ k, (1 - Complex.exp (-(β : ℂ) * (systole (ρ k) : ℂ)))⁻¹

/-- **REAL — at `β = 1` the `φ`-mode factor's exponent is `φ⁻²`.** `e^{−1·systole φ} = (φ²)⁻¹`: the
generative-zeta factor for the ground (φ-systole) mode at the canonical scale `β = 1` is governed by
the reciprocal of the trace-scaling factor `φ²` (#1). The partition function is built from the same
generative rate as the scaling. -/
theorem cascadeZeta_phi_factor_exp :
    Real.exp (-(systole phi)) = (phi ^ 2)⁻¹ := by
  rw [ground_energy_eq_generative_rate,
    show -(2 * Real.log phi) = Real.log ((phi ^ 2)⁻¹) by
      rw [Real.log_inv, Real.log_pow]; push_cast; ring]
  exact Real.exp_log (by have := one_lt_phi; positivity)

/-! ## §5 — Capstone: the modular Hamiltonian / KMS is the cascade-length operator -/

/-- **REAL (assembled) — the modular Hamiltonian / KMS, unmasked.** The spectrum is the cascade
systole-lengths (`spectrum_is_systole_lengths`), with ground energy the L3 generative rate `2 log φ`
(`ground_energy_eq_generative_rate`) whose exponential is the trace-scaling factor `φ²` of #1
(`ground_exp_eq_trace_scaling`); the flow is the unitary cascade-length flow
(`flow_is_unitary_length_flow`); and the KMS partition function is the native generative zeta over the
systole-lengths (`cascadeZeta`). No Tomita `−log Δ`, no thermal `β`, no Connes positivity — the cascade
lengths, the scale, and the generative zeta. Does NOT derive the keystone (the closure). -/
theorem modular_hamiltonian_is_cascade_lengths {n : ℕ} (ρ : Fin n → ℝ) :
    (∀ k : Fin n, (modHamiltonian ρ).mulVec (Pi.single k (1 : ℂ))
        = (systole (ρ k) : ℂ) • (Pi.single k (1 : ℂ) : Fin n → ℂ)) ∧
    (systole phi = 2 * Real.log phi) ∧
    (Real.exp (systole phi) = traceScale (2 * Real.log phi) 1) ∧
    (∀ (t : ℝ) (k : Fin n), ‖Complex.exp (Complex.I * (t : ℂ) * (systole (ρ k) : ℂ))‖ = 1) :=
  ⟨spectrum_is_systole_lengths ρ, ground_energy_eq_generative_rate, ground_exp_eq_trace_scaling,
   fun t k => flow_is_unitary_length_flow ρ t k⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `spectrum_is_systole_lengths` (cited `modHamiltonian_eigenvector` — the
   spectrum IS the cascade geodesic lengths); `ground_energy_eq_generative_rate` (`systole φ = 2 log φ`,
   the L3 rate); `ground_exp_eq_trace_scaling` (`exp(systole φ) = φ² = traceScale(2logφ)1`, tying #7 to
   #1 — the energies and the trace-scaling rate are one object); `flow_is_unitary_length_flow` (cited
   `modFlow_eigenvalue_unit`); `cascadeZeta` (the generative zeta over the systole-lengths, the KMS
   partition function re-sourced); `cascadeZeta_phi_factor_exp` (`e^{−systole φ} = φ⁻²`); capstone.

2. **What this unmasks (#7, the last aspect).** The modular Hamiltonian `−log Δ` / KMS is the cascade
   systole-LENGTH operator: spectrum = the geodesic lengths `c_k` (native arithmetic), ground = the L3
   generative rate `2 log φ` (`exp` = the trace-scaling factor `φ²` of #1), flow = the lengths run as
   phases (unitary), partition function = the generative zeta over the lengths (`β` = the cascade scale,
   #3). No Tomita apparatus, no thermal `β`, no Connes positivity. With #7 the trace-scaling apparatus
   is fully unmasked (7/7).

3. **HONEST SCOPE — fully unmasked, but the CLOSURE is STILL open.** This does NOT derive the keystone:
   that `cascadeZeta`'s continuation-zeros lie on `Re = ½` at the canonical scale `β = 1` — the
   discrete–spectral coherence = the L3→L2 return's closure = RH. That is to be RE-ASSESSED with the
   now fully-native structure, NOT assumed reachable. No ζ-zero, no membership, no positivity.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** Via the cited shipped theorems + `Real.log_pow` /
   `Real.log_inv` / `Real.exp_log` / `positivity`. `#print axioms` guard below.
-/

#print axioms ground_exp_eq_trace_scaling
#print axioms flow_is_unitary_length_flow
#print axioms cascadeZeta_phi_factor_exp
#print axioms modular_hamiltonian_is_cascade_lengths

end RET.Convergence.ModularHamiltonianAsCascadeLengths
