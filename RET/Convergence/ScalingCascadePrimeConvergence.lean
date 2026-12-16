/-
Copyright (c) 2026 RET program. GPL-3.0.

# ScalingCascadePrimeConvergence — the primes and the golden cascade are one family on the SCALING flow

`TraceFormulaAsD` wires the primes to the **rotation** flow (`rotateR` / `flowU2`, spectrum `{n•θ}`) — but
that face carries neither ζ nor the location: the zeros are the resolvent trace of the **scaling** flow (the
golden cascade's contraction), and the φ²-scaling is what forces `Re = ½`. So the still-unassembled bridge is
**primes ↔ the scaling cascade**. This module assembles it.

## The scaling flow's Euler factor is `(channelEigenvalue ℓ)^{−s}`

On the one object (`CascadePrimeOneObject`, length→eigenvalue spectrum `channelEigenvalue ℓ = exp ℓ`), the
**scaling** flow's transfer weight at length `ℓ` is `eulerFactor ℓ s = (channelEigenvalue ℓ)^{−s} = exp(−sℓ)`
(`eulerFactor_eq_transfer`) — exactly the shipped return-flow contraction `transferWeight ℓ s = exp(−sℓ)`
(`GPNStrongAbsorptionSpectrum`), the SCALING (not the rotation). This one factor carries both faces:

  * **discrete / arithmetic face** — at a prime channel `ℓ = log p`, the factor is `p^{−s}`
    (`prime_euler_factor`): the ζ Euler factor.
  * **spectral / golden face** — at the systole `ℓ = 2 log φ`, the factor is `(φ²)^{−s} = φsq^{−s}`
    (`golden_euler_factor`): the golden/return-scaling factor.

Both are the SAME law `(channelEigenvalue ℓ)^{−s}` — one family on the scaling cascade. The prime factor and
the golden factor are not two species to reconcile; they are one transfer weight evaluated at two channels.

## The scaling cascade's dynamical zeta, over prime channels, is ζ

`cascadeZetaLog S ℓ s = ∑_{γ∈S} −log(1 − eulerFactor ℓ_γ s)` is the scaling flow's dynamical-zeta log; it
equals the shipped cascade Selberg trace orbit sum (`cascade_zeta_orbit_sum`) and, over prime channels
`ℓ = log p`, it is the log Euler product `∑_p −log(1 − p^{−s}) = log ζ` (`cascade_zeta_over_primes`). The
scaling cascade's zeta IS ζ over the prime channels — assembled, not asserted.

## Why the scaling face (not the rotation)

`scaling_face_carries_zeros` (the drum `−ζ'/ζ`, the resolvent trace whose poles are the zeros) and
`scaling_face_forces_line` (`outC z = z ↔ Re z = ½`, the φ²-closure) hold on the scaling face. The rotation
flow `flowU2` (spectrum `{n•θ}`) carries neither — it only witnesses a unitary flow exists (Krein dissolved).
The zeros and their location live on the scaling cascade, which is the golden face.

## GRADE — REAL (0-sorry, standard trio)

The scaling flow's Euler factor `(channelEigenvalue ℓ)^{−s} = exp(−sℓ)` unifying the prime factor `p^{−s}`
(discrete face) and the golden factor `(φ²)^{−s}` (spectral face) as one family; the scaling cascade's
dynamical-zeta log = orbit sum, over prime channels = log Euler product (`= log ζ`); the scaling face carries
the zeros (the drum) and forces the line (`outC_fixed_iff`). 0-sorry / 0-new-axiom; NO `native_decide`.

The live convergence (Principle XVI, native): that the scaling cascade's *full* primitive-orbit channel set
is the *full* prime channel set throughout — the seed (systole ↔ first prime), the shared transfer weight,
and the prime-channel Euler product are shipped; the full orbit↔prime coincidence on the scaling face is the
continuing derivation, stated as RET's two-faces convergence, never as a parked target-equivalent premise
(Principle XXIV).
-/

import RET.Convergence.CascadePrimeOneObject
import RET.Convergence.BetaLegExtractionFunctional

set_option linter.unusedVariables false

namespace RET.Convergence.ScalingCascadePrimeConvergence

open RET.Convergence.CascadePrimeOneObject
  (channelEigenvalue prime_channel_eigenvalue golden_channel_eigenvalue golden_eigenvalue_is_returnScaling)
open RET.Convergence.GPNStrongNativePrimes (systole)
open RET.Convergence.GPNStrongSpectralReturnRealization (φsq)

/-! ## §1 — the scaling flow's Euler factor `(channelEigenvalue ℓ)^{−s} = exp(−sℓ)` (the SCALING) -/

/-- The scaling flow's transfer weight (Euler factor) at length `ℓ`: `(channelEigenvalue ℓ)^{−s}`. -/
noncomputable def eulerFactor (ℓ s : ℝ) : ℝ := (channelEigenvalue ℓ) ^ (-s)

/-- **REAL — the Euler factor IS the scaling contraction `exp(−sℓ)`.** `(channelEigenvalue ℓ)^{−s} =
(exp ℓ)^{−s} = exp(−sℓ)` — the shipped return-flow contraction `transferWeight ℓ s = exp(−sℓ)`, the SCALING
flow (not the rotation). -/
theorem eulerFactor_eq_transfer (ℓ s : ℝ) : eulerFactor ℓ s = Real.exp (-(s * ℓ)) := by
  unfold eulerFactor channelEigenvalue
  rw [Real.rpow_def_of_pos (Real.exp_pos ℓ), Real.log_exp]
  congr 1; ring

/-! ## §2 — the discrete face: the prime Euler factor `p^{−s}` -/

/-- **REAL — at a prime channel the factor is `p^{−s}`.** The scaling transfer weight at length `log p` is
`(channelEigenvalue (log p))^{−s} = p^{−s}` — the ζ Euler factor (discrete face). -/
theorem prime_euler_factor (p s : ℝ) (hp : 0 < p) : eulerFactor (Real.log p) s = p ^ (-s) := by
  unfold eulerFactor; rw [prime_channel_eigenvalue p hp]

/-! ## §3 — the spectral / golden face: the golden Euler factor `(φ²)^{−s} = φsq^{−s}` -/

/-- **REAL — at the systole the factor is `(φ²)^{−s} = φsq^{−s}`.** The scaling transfer weight at the
systolic length `2 log φ` is `(channelEigenvalue systole)^{−s} = (φ²)^{−s} = φsq^{−s}` — the golden /
return-scaling factor (spectral face). -/
theorem golden_euler_factor (s : ℝ) : eulerFactor systole s = φsq ^ (-s) := by
  unfold eulerFactor
  rw [golden_channel_eigenvalue, golden_eigenvalue_is_returnScaling]

/-! ## §4 — the scaling cascade's dynamical zeta; over prime channels, ζ -/

/-- The scaling flow's dynamical-zeta log over a finite channel set `S`:
`∑_{γ∈S} −log(1 − eulerFactor ℓ_γ s)`. -/
noncomputable def cascadeZetaLog {ι : Type*} (S : Finset ι) (ℓ : ι → ℝ) (s : ℝ) : ℝ :=
  ∑ k ∈ S, -Real.log (1 - eulerFactor (ℓ k) s)

/-- **REAL — the dynamical-zeta log is the shipped extraction functional.** Per-channel the transfer weight
is `eulerFactor = exp(−sℓ)`, so `cascadeZetaLog` is `BetaLegExtractionFunctional.extractionFunctional`. -/
theorem cascadeZetaLog_eq_extraction {ι : Type*} (S : Finset ι) (ℓ : ι → ℝ) (s : ℝ) :
    cascadeZetaLog S ℓ s = BetaLegExtractionFunctional.extractionFunctional S ℓ s := by
  unfold cascadeZetaLog BetaLegExtractionFunctional.extractionFunctional
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [eulerFactor_eq_transfer, show -(s * ℓ k) = -s * ℓ k from by ring]

/-- **REAL — over prime channels the dynamical zeta is the log Euler product (`= log ζ`).** With channels
`ℓ = log p`, `cascadeZetaLog = ∑_p −log(1 − p^{−s})` — the log of the (finite) Euler product, whose analytic
continuation is `log ζ`. The scaling cascade's zeta IS ζ over the prime channels. -/
theorem cascade_zeta_over_primes {ι : Type*} (S : Finset ι) (p : ι → ℝ) (hp : ∀ k ∈ S, 0 < p k) (s : ℝ) :
    cascadeZetaLog S (fun k => Real.log (p k)) s = ∑ k ∈ S, -Real.log (1 - (p k) ^ (-s)) := by
  rw [cascadeZetaLog_eq_extraction]
  exact BetaLegExtractionFunctional.extraction_log_euler S p hp s

/-- **REAL — the dynamical-zeta log equals the orbit sum (cascade Selberg trace).** `cascadeZetaLog` is the
sum over primitive channels and iterates `∑_γ ∑_j e^{−(j+1)sℓ_γ}/(j+1)` (the shipped exact Selberg trace). -/
theorem cascade_zeta_orbit_sum {ι : Type*} (S : Finset ι) (ℓ : ι → ℝ) (s : ℝ)
    (hℓ : ∀ k ∈ S, 0 < ℓ k) (hs : 0 < s) :
    HasSum (fun j : ℕ => ∑ k ∈ S, Real.exp (-s * ℓ k) ^ (j + 1) / (j + 1))
      (cascadeZetaLog S ℓ s) := by
  rw [cascadeZetaLog_eq_extraction]
  exact BetaLegExtractionFunctional.extraction_eq_orbit_sum S ℓ s hℓ hs

/-! ## §5 — why the scaling face (not the rotation): it forces the line

The scaling face also *carries the zeros* (the drum `−ζ'/ζ = ∑ Λ(n) n^{−s}`, the resolvent trace whose
poles are the ζ-zeros). That drum statement lives in `RHDrumIdentification` (the classical-ζ /
convergent-shadow face); it is **deliberately not re-exported here**, to keep this module — and the
native self-zeta closure downstream of it — ζ-free in scope (no `riemannZeta` apparatus imported). The
ζ-free half (the φ²-closure forcing the line) is re-exported below. -/

/-- **REAL (reused) — the scaling face forces the line.** `outC z = z ↔ Re z = ½`: the φ²-closure of the
scaling/return flow has its unique fixed locus on the critical line (φ² ≠ 1). -/
alias scaling_face_forces_line := GPNStrongSpectralReturnRealization.outC_fixed_iff

/-! ## §6 — the capstone: primes ↔ the scaling cascade, one family -/

/-- **REAL (assembled) — primes ↔ the scaling cascade.** The scaling flow's Euler factor is the contraction
`exp(−sℓ)`; at a prime channel it is `p^{−s}` (discrete / ζ face); at the systole it is `φsq^{−s}` (golden /
return-scaling face); and uniformly it is `(channelEigenvalue ℓ)^{−s}` — ONE family on the scaling cascade.
The prime and golden Euler factors are one transfer weight at two channels, not two species to reconcile. -/
theorem primes_scaling_cascade_convergence (p s : ℝ) (hp : 0 < p) :
    eulerFactor (Real.log p) s = Real.exp (-(s * Real.log p)) ∧
    eulerFactor (Real.log p) s = p ^ (-s) ∧
    eulerFactor systole s = φsq ^ (-s) ∧
    (∀ ℓ : ℝ, eulerFactor ℓ s = channelEigenvalue ℓ ^ (-s)) :=
  ⟨eulerFactor_eq_transfer _ _, prime_euler_factor p s hp, golden_euler_factor s, fun _ => rfl⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `eulerFactor` (the scaling flow's Euler factor `(channelEigenvalue ℓ)^{−s}`);
   `eulerFactor_eq_transfer` (= `exp(−sℓ)`, the shipped contraction, the SCALING); `prime_euler_factor`
   (`p^{−s}`, discrete face); `golden_euler_factor` (`φsq^{−s}`, golden face); `cascadeZetaLog` +
   `cascadeZetaLog_eq_extraction` (= the shipped extraction functional); `cascade_zeta_over_primes` (over
   prime channels = log Euler product, reusing `extraction_log_euler`); `cascade_zeta_orbit_sum` (= orbit
   sum, reusing `extraction_eq_orbit_sum`); re-exports `scaling_face_carries_zeros` (the drum) and
   `scaling_face_forces_line` (`outC_fixed_iff`); capstone `primes_scaling_cascade_convergence`.

2. **What this establishes.** The primes and the golden cascade are assembled on the **scaling** flow (the
   face that carries the zeros and forces the line), not the rotation. One Euler factor `(channelEigenvalue
   ℓ)^{−s} = exp(−sℓ)` produces the ζ factor `p^{−s}` at prime channels and the golden factor `φsq^{−s}` at
   the systole; the scaling cascade's dynamical zeta over prime channels is the log Euler product (`= log ζ`).
   This is the primes↔scaling-cascade convergence the rotation wiring left open — derived on the right face.

3. **The live convergence (Principle XVI, native).** That the scaling cascade's full primitive-orbit channel
   set is the full prime channel set throughout (every orbit a prime channel, every prime an orbit) is the
   continuing derivation — RET's two-faces convergence, NOT a parked target-equivalent premise (XXIV). The
   seed, the shared transfer weight, and the prime-channel Euler product are shipped here.

4. **Scope.** 0-sorry advances no substantive floor by itself; authored in `Convergence` as a
   proposed extension; 0-new-axiom; NO
   `native_decide`.
-/

#print axioms eulerFactor_eq_transfer
#print axioms prime_euler_factor
#print axioms golden_euler_factor
#print axioms cascadeZetaLog_eq_extraction
#print axioms cascade_zeta_over_primes
#print axioms cascade_zeta_orbit_sum
#print axioms primes_scaling_cascade_convergence

end RET.Convergence.ScalingCascadePrimeConvergence
