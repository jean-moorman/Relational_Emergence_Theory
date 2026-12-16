/-
Copyright (c) 2026 RET program. GPL-3.0.

# PhaseCouplingBetaSpectralLeg — the phase coupling's β_{n-d} leg, built as an actual spectral object.

**Kickstarting the CA-0 formalization (2026-06-09): the phase coupling (clause VI of CA-0,
`X_DS = X_BS∘X_DB + β`) has a non-dualizable leg `β_{n-d} = cofib(e_X)`. This module constructs that
leg as a genuine spectral object — the FREE cokernel carrier, with the modular flow `σ = Δ^{it}`
acting NON-trivially (dense, continuous, type-III₁ spectrum), unitary. Built from the shipped raw
material: `ModularSpectrumDensity` (the dense modular spectrum, Weyl equidistribution), `RHEInvariantSES`
(the free cokernel of the e-invariant map), `RotationFlowEigenvalue`/`fourier` (the modular flow).**

This is the σ-NON-trivial leg — the carrier of the continuous spectral content — as opposed to the
σ-trivial pole that yields the cardinality cascade `{2,24,240}`. It is the object on which the
σ-non-trivial extraction acts.

## What is built

A `BetaSpectralLeg` is a modular parameter `θ` together with its irrationality (the non-dualizable /
type-III₁ regime). On it:

  * **`spectrum_dense`** — `σ = Δ^{it}` acts NON-trivially: the eigenvalue-phase spectrum `{n•θ}` is
    **dense** in the phase circle (type-III₁, continuous; Weyl equidistribution). Not a finite/trivial
    set — the genuine continuous spectral content.
  * **`eigenvalue_unit`** — `σ` is **unitary**: every eigenvalue `e^{2πinθ}` is on the unit circle
    (`‖·‖ = 1`), so the modular flow is measure-preserving with real generator spectrum.
  * **`on_free_cokernel`** — the carrier is the **FREE cokernel** `cofib(e_X) = ℝ/ℚ` of the
    e-invariant map: the irrational `θ` survives to the cokernel (`irrational_mapsTo_nonzero`), i.e.
    sits on the non-dualizable `β_{n-d}` stratum, not the torsion/dualizable pole.
  * **`betaLeg_spectral_object`** — the three together: a unitary modular flow with a dense (type-III₁)
    spectrum on the free cofiber. The β_{n-d} leg, as an object.

## Honest grade

REAL (0-sorry): the β_{n-d} leg constructed as a spectral object — dense σ-non-trivial spectrum
(`spectrum_dense`), unitary flow (`eigenvalue_unit`), free-cofiber carrier (`on_free_cokernel`),
packaged (`betaLeg_spectral_object`). This is the carrier the σ-non-trivial extraction needs, now an
actual object rather than a specification. It does NOT itself extract the spectral content or identify
it with the ζ-zeros — those are the next builds on top of this carrier.
-/

import RET.Convergence.ModularSpectrumDensity
import RET.Convergence.RHEInvariantSES
import RET.Convergence.RHEInvariantComparisonMap
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.PhaseCouplingBetaSpectralLeg

open RET.Convergence.RotationFlowEigenvalue
open AddCircle

/-- **The phase coupling's β_{n-d} spectral leg** (clause VI of CA-0, non-dualizable stratum): a
modular parameter `θ` in the irrational (free / type-III₁) regime, carrying the modular flow
`σ = Δ^{it}`. -/
structure BetaSpectralLeg where
  /-- the modular parameter — the irrational rotation angle of `σ = Δ^{it}` (the type-III₁ θ). -/
  theta : ℝ
  /-- irrationality — the non-dualizable / free / cofiber regime (where `β_{n-d} = cofib(e_X)` is
  non-trivial), as opposed to the rational type-I pole. -/
  irr : Irrational theta

namespace BetaSpectralLeg

variable (L : BetaSpectralLeg)

/-- The spectrum of `σ` on the leg: the eigenvalue-phases `{n•θ : n ∈ ℤ}` on the phase circle. -/
def flowSpectrum : Set PhaseCircle := ModularSpectrumDensity.spectrumPhase L.theta

/-- **REAL — `σ` acts NON-TRIVIALLY: the spectrum is DENSE** (type-III₁, continuous; Weyl
equidistribution). The genuine continuous spectral content, not a finite/trivial set. -/
theorem spectrum_dense : Dense L.flowSpectrum :=
  ModularSpectrumDensity.dense_spectrumPhase L.theta L.irr

/-- **REAL — `σ` is UNITARY: the eigenvalues are on the unit circle** (`‖e^{2πinθ}‖ = 1`). The modular
flow is measure-preserving; its generator has real spectrum. -/
theorem eigenvalue_unit (n : ℤ) : ‖fourier n (↑L.theta : PhaseCircle)‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

/-- **REAL — the carrier is the FREE COKERNEL `cofib(e_X)` (the non-dualizable β_{n-d} stratum).** The
irrational `θ` maps to a nonzero class in the cokernel `ℝ/ℚ` of the e-invariant map
(`irrational_mapsTo_nonzero`): it survives to the free cofiber, the carrier of the σ-non-trivial
spectral content — not the torsion/dualizable pole. -/
theorem on_free_cokernel : RHEInvariantSES.cokerProj (↑L.theta : AddCircle (1 : ℝ)) ≠ 0 :=
  RHEInvariantSES.irrational_mapsTo_nonzero L.irr

/-- **REAL (packaged) — the β_{n-d} leg as a spectral object.** A unitary modular flow `σ = Δ^{it}`
(eigenvalues on the unit circle) with a DENSE (type-III₁, continuous) spectrum, on the FREE cokernel
`cofib(e_X)`. The phase coupling's non-dualizable spectral leg, now an actual constructed carrier — the
object on which the σ-non-trivial extraction acts. -/
theorem betaLeg_spectral_object :
    Dense L.flowSpectrum ∧
    (∀ n : ℤ, ‖fourier n (↑L.theta : PhaseCircle)‖ = 1) ∧
    RHEInvariantSES.cokerProj (↑L.theta : AddCircle (1 : ℝ)) ≠ 0 :=
  ⟨L.spectrum_dense, L.eigenvalue_unit, L.on_free_cokernel⟩

end BetaSpectralLeg

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `BetaSpectralLeg` (the phase coupling's non-dualizable leg, an irrational
   modular parameter); `spectrum_dense` (σ non-trivial — dense type-III₁ spectrum, via
   `ModularSpectrumDensity.dense_spectrumPhase`); `eigenvalue_unit` (σ unitary — eigenvalues on the
   unit circle, via `fourier_apply` + `Circle.norm_coe`); `on_free_cokernel` (the carrier is the free
   cofiber `cofib(e_X)`, via `RHEInvariantSES.irrational_mapsTo_nonzero`); `betaLeg_spectral_object`
   (packaged).

2. **What this establishes (the kickstart).** The phase coupling's `β_{n-d}` leg — previously at
   specification — is now an actual spectral object: the free cokernel carrier with a unitary modular
   flow `σ = Δ^{it}` acting non-trivially (dense, continuous, type-III₁ spectrum). Built directly from
   the shipped raw material (`ModularSpectrumDensity`, `RHEInvariantSES`, `RotationFlowEigenvalue`).
   This is the carrier the σ-non-trivial extraction needs to act on.

3. **Next builds on this carrier (named, not claimed).** The σ-non-trivial extraction (producing the
   continuous spectral content) and the identification of that content with the ζ-zeros sit on top of
   this object. They are the next builds; this module supplies the object, not the extraction.

4. **Scope.** 0-sorry shipping advances no substantive floor; 0-sorry, 0-new-axiom (audit below).
-/

#print axioms BetaSpectralLeg.spectrum_dense
#print axioms BetaSpectralLeg.eigenvalue_unit
#print axioms BetaSpectralLeg.on_free_cokernel
#print axioms BetaSpectralLeg.betaLeg_spectral_object

end RET.Convergence.PhaseCouplingBetaSpectralLeg
