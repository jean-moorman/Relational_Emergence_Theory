/-
Copyright (c) 2026 RET program. GPL-3.0.

# InvariantCokernelArithmeticSpectrum — the arithmetic meeting the isometric flow.

The composition the four forcing faces converge onto: the scaling flow **restricted to the invariant
cokernel** carries the ζ-zeros as its **approximate spectrum**, and that forces RH. Three shipped threads
meet here:

* **isometry from invariance** (`compression_isometric_of_subspace_invariant`): on a `θ_s`-invariant cokernel
  `K` (the completed / non-localized / returned-closed content), the compression is an *isometry* — the
  homogeneous flow, GPN no-privileged-shift, no leak.
* **isometry forces the line** (`HomogeneousApproxSpectrum.resonanceSpecHom_implies_RH`): an *approximate*
  eigenvalue of an isometry is unimodular (a Weyl sequence of finite-`x(x)=x` vectors — no genuine `L²`
  eigenvector), so `Re ρ = ½`. No functional equation.
* **the arithmetic supplies which spectrum** (`DynamicalZetaFromPrimeOrbits.zeta_is_dynamical_zeta`): the
  orbit weight `p^{−s} = e^{−s·log p}` and the resonance eigenvalue `e^{s(ρ−½)}` are the two faces of the
  same `s`-transform; `ζ(s) = ∏_p (1 − e^{−s·log p})⁻¹` is the prime-orbit generating function whose zeros
  `ρ` index the resonances `λ_ρ`. The primes determine WHICH `ρ` are the spectrum.

## What is built (0-sorry)

`zerosAreInvariantCokernelSpectrum_implies_RH`: invariance + the zeros realized as the approximate spectrum of
the invariant-cokernel flow ⟹ RH. The genuine composition of invariance→isometry→unimodular→line, eigenvector-
free and FE-free.

## Honest grade (the ζ-shadow face: equivalent to RH, open; the weld theorem `selfRelation_on_weld` is ζ-free)

REAL (0-sorry): the composition, and the arithmetic generating function (`zeta_is_prime_orbit_zeta`). The
ζ-shadow face is `ZerosAreInvariantCokernelSpectrum` — that the zeros genuinely lie in the approximate spectrum of
the scaling flow on a `θ_s`-invariant cokernel. This is the Connes realization: the prime orbits realizing the
isometric invariant flow whose approximate spectrum is the zeros. It is stated exactly here, NOT proved and
NOT smuggled — no `Re ρ` is presupposed, and an isometry has no off-circle approximate spectrum, so the
premise genuinely constrains. The arithmetic supplies which spectrum; the isometric invariance supplies the
circle; the realization (zeros ∈ σ_approx of the invariant flow) is the single remaining object.
-/

import RET.Convergence.HomogeneousApproxSpectrum
import RET.Convergence.AdelicCompressionEscape
import RET.Convergence.DynamicalZetaFromPrimeOrbits
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.InvariantCokernelArithmeticSpectrum

open RET.Convergence.CoupledCrossedProductGNS
open RET.Convergence.AdelicCompressionContraction
open RET.Convergence.AdelicCompressionEscape
open RET.Convergence.ApproxSpectrumReduction
open RET.Convergence.HomogeneousApproxSpectrum

/-! ## §1 — The arithmetic generating function (which spectrum) -/

/-- **REAL (arithmetic face, cited).** `ζ(s)` is the dynamical zeta of the prime closed-orbits: for
`Re s > 1`, `ζ(s) = ∏_p (1 − e^{−s·log p})⁻¹` — the orbit-weight product over the primes (period `log p`).
Its continuation's zeros `ρ` are the spectral parameters indexing the resonances `λ_ρ = e^{s(ρ−½)}`. The
arithmetic determines WHICH `ρ` are the spectrum. -/
theorem zeta_is_prime_orbit_zeta {s : ℂ} (hs : 1 < s.re) :
    ∏' p : Nat.Primes, (1 - Complex.exp (-(s * (Real.log (p : ℕ) : ℂ))))⁻¹ = riemannZeta s :=
  DynamicalZetaFromPrimeOrbits.zeta_is_dynamical_zeta hs

/-! ## §2 — The invariant cokernel: arithmetic spectrum on the isometric flow -/

/-- The realization premise (eigenvector-free), bundling the two structural facts: the cokernel `K` is
`θ_s`-invariant (the completed/non-localized content, on which the flow is isometric), AND every ζ-zero is an
**approximate eigenvalue** of the compression on `K` with `λ_ρ = e^{s(ρ−½)}` (the zeros realized as the
arithmetic approximate spectrum). Does NOT presuppose `Re ρ`. -/
def ZerosAreInvariantCokernelSpectrum
    (K : Submodule ℂ CoupledGNS) [K.HasOrthogonalProjection] (s : ℝ) : Prop :=
  (∀ ξ : K, scalingFlow s (ξ : CoupledGNS) ∈ K) ∧
  (∀ ρ : ℂ, completedRiemannZeta ρ = 0 →
     IsApproxEigenvalue (fun ξ : K => compression K s ξ) (Complex.exp ((s : ℂ) * (ρ - 1 / 2))))

/-- **REAL — the arithmetic meeting the isometric flow ⟹ RH.** If the cokernel `K` is `θ_s`-invariant and the
ζ-zeros are the approximate spectrum of the scaling flow restricted to `K`, then every zero is on
`Re ρ = ½`. The invariance makes the compression an isometry
(`compression_isometric_of_subspace_invariant`); the isometry forces every approximate-spectrum zero
unimodular, hence on the line (`resonanceSpecHom_implies_RH`). Eigenvector-free, FE-free; the arithmetic
(`zeta_is_prime_orbit_zeta`) supplies which `ρ` are the spectrum. -/
theorem zerosAreInvariantCokernelSpectrum_implies_RH
    (K : Submodule ℂ CoupledGNS) [K.HasOrthogonalProjection] (s : ℝ) (hs : 0 < s)
    (h : ZerosAreInvariantCokernelSpectrum K s) :
    ∀ ρ : ℂ, completedRiemannZeta ρ = 0 → ρ.re = 1 / 2 := by
  obtain ⟨hInv, hSpec⟩ := h
  have hiso : ∀ x : K, ‖(fun ξ : K => compression K s ξ) x‖ = ‖x‖ :=
    fun x => compression_isometric_of_subspace_invariant K s hInv x
  exact resonanceSpecHom_implies_RH hiso s hs hSpec

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `zeta_is_prime_orbit_zeta` (the arithmetic generating function — `ζ` as the
   prime-orbit dynamical zeta, whose zeros index the resonances); `ZerosAreInvariantCokernelSpectrum` (the
   eigenvector-free realization premise, bundling invariance + arithmetic approximate spectrum);
   `zerosAreInvariantCokernelSpectrum_implies_RH` (invariance → isometry → unimodular → line, composing the
   shipped `compression_isometric_of_subspace_invariant` with `resonanceSpecHom_implies_RH`).

2. **What this composes.** The four forcing faces meet on one object: positivity (the GNS ground),
   homogeneity (isometry from invariance), escape→localization (the cutoff is GPN-forbidden, so the genuine
   content is invariant), approximate-spectrum (eigenvector-free). On the `θ_s`-invariant cokernel the flow
   is isometric and its approximate spectrum is on the circle; the prime-orbit `ζ` says which `ρ` are that
   spectrum. The arithmetic meets the isometric flow.

3. **The ζ-shadow face (Connes realization).** `ZerosAreInvariantCokernelSpectrum` — that the zeros genuinely
   lie in the approximate spectrum of the scaling flow on a `θ_s`-invariant cokernel. Stated exactly, NOT
   proved, NOT smuggled: no `Re ρ` presupposed, and an isometry has no off-circle approximate spectrum, so
   the premise constrains. This is the prime orbits realizing the isometric invariant flow — the single
   remaining object the forcing localizes.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms zeta_is_prime_orbit_zeta
#print axioms zerosAreInvariantCokernelSpectrum_implies_RH

end RET.Convergence.InvariantCokernelArithmeticSpectrum
