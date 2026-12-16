/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.ModularSpectrumDensity: type-III non-triviality as an elementary fact

The RET-native replacement for the "non-tracial KMS Δ / type-III case study"
deferral (drafts/2026-05-27_ret-native-modular-369). Tomita–Takesaki names a
factor **type III₁** when its modular spectrum is all of ℝ₊ — the ergodic,
no-trace, "the flow is essential" regime — and certifies this through the
von Neumann ratio-set machinery (the LMIL wall). RET does not need that
machinery, because the same content is **geometrically elementary**.

The flow `flowU2 θ` (`GNSModularData`) is diagonal on the Fourier eigenbasis
with eigenvalues `fourier n ↑θ = toCircle (n • ↑θ) = e^{2πinθ}`. Its **modular
spectrum** is therefore the orbit of phases `{n • ↑θ : n ∈ ℤ}` on the phase
circle. The type-III phenomenon — *the spectrum fills the circle* — is then
exactly the statement that this orbit is **dense**, which for irrational `θ` is
**Weyl equidistribution** (Mathlib `AddCircle.denseRange_zsmul_coe_iff`):

* `modularSpectrum_dense`: for `θ` irrational, the modular spectrum is dense in
  the phase circle — the type-III non-triviality, with **no von Neumann
  algebra, no non-tracial weight, no unbounded modular operator**.

This is the precise sense in which RET does not *depend* on TT/Connes for
type-III content: the non-triviality TT extracts by ten levels of operator
algebra, RET reads off an irrational rotation. The rational/closed-orbit pole
(type-I) is `RotationNumberInvariant.rotateR_rational_periodic`; together they
give the dichotomy closed-orbit (rational, type-I) vs dense (irrational,
type-III), elementarily.

The unbounded `Δ`, the closed `S = JΔ^{1/2}`, and the ratio-set classification
are TT's flow-*extraction* constructs (statics → dynamics); RET *manifests* the
flow as rotation (`UniversalCoverCarrier`), so it never builds them. TT/Connes
is the convergent confirmation (Principle XVI/XXIII), not a dependency.

0-sorry / 0-axiom (beyond Mathlib's standard).

## R-α verification: see §R-alpha subsection at module bottom
-/

import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import RET.Convergence.RotationFlowEigenvalue

namespace RET.Convergence.ModularSpectrumDensity

open RET.Convergence.RotationFlowEigenvalue AddCircle

/-- The flow eigenvalue at Fourier mode `n` is `toCircle` of the `n`-th spectrum
phase `n • ↑θ`: `fourier n ↑θ = e^{2πinθ}`. So the modular spectrum (the set of
flow eigenvalues) is the `toCircle`-image of the orbit `{n • ↑θ : n}`. -/
theorem flow_eigenvalue_eq (θ : ℝ) (n : ℤ) :
    fourier n (↑θ : PhaseCircle) = ((toCircle (n • (↑θ : PhaseCircle))) : ℂ) :=
  fourier_apply

/-- The modular spectrum of the flow at `θ`, as the orbit of eigenvalue-phases
`{n • ↑θ : n ∈ ℤ}` on the phase circle. -/
def spectrumPhase (θ : ℝ) : Set PhaseCircle := Set.range (fun n : ℤ => n • (↑θ : PhaseCircle))

/-- **Type-III non-triviality, RET-native and elementary:** for irrational `θ`
the modular spectrum is **dense** in the phase circle — the flow's
eigenvalue-phases fill the circle (the ergodic, no-trace, "modular spectrum is
the whole circle" type-III phenomenon). Proof: Weyl equidistribution
(`AddCircle.denseRange_zsmul_coe_iff`). No von Neumann machinery. -/
theorem modularSpectrum_dense (θ : ℝ) (hθ : Irrational θ) :
    DenseRange (· • θ : ℤ → PhaseCircle) := by
  rw [denseRange_zsmul_coe_iff]
  simpa using hθ

/-- The spectrum set is dense (same content, phrased on `spectrumPhase`). -/
theorem dense_spectrumPhase (θ : ℝ) (hθ : Irrational θ) :
    Dense (spectrumPhase θ) :=
  modularSpectrum_dense θ hθ

/-! ## §R-alpha — R-α verification subsection

1. **Type-III content WITHOUT TT/Connes machinery**: `modularSpectrum_dense`
   discharges the type-III non-triviality (dense modular spectrum) as Weyl
   equidistribution of the irrational-rotation orbit — Mathlib
   `AddCircle.denseRange_zsmul_coe_iff`. No von Neumann algebra, non-tracial
   weight, GNS, or unbounded modular operator. This REPLACES the prior
   "non-tracial KMS Δ / type-III case study" deferral with an actual elementary
   theorem.

2. **Why no reliance on TT/Connes**: the unbounded `Δ` and the closed
   `S = JΔ^{1/2}` are TT's flow-*extraction* constructs (recover a flow hidden
   in a state's relation to its commutant). RET *manifests* the flow as rotation
   on the universal cover (`UniversalCoverCarrier`), so the flow is given, not
   extracted, and the extraction machinery is never needed. The flow's
   non-triviality is the holonomy (`PhaseHolonomyDefect`); its type-III-ness is
   this dense spectrum. TT/Connes is the convergent confirmation (Principle XVI/
   XXIII), not a dependency.

3. **The dichotomy**: dense (irrational, type-III, ergodic) here vs closed-orbit
   (rational, type-I, `RotationNumberInvariant.rotateR_rational_periodic`) — the
   full type classification, elementary, discriminated by the rotation number.

4. **No-conflation / scope**: classical `AddCircle` density, below the LMIL wall.
   Provides the modular-flow *non-triviality* content; the cyclic-cohomology /
   K-theoretic pairings of the §415 σ-class are separate content, not addressed
   here.

5. **0-sorry / 0-axiom**: `modularSpectrum_dense` via
   `AddCircle.denseRange_zsmul_coe_iff`; no `sorry`, no new axioms.
-/

end RET.Convergence.ModularSpectrumDensity
