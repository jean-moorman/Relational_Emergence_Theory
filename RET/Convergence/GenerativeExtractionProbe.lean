/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.GenerativeExtractionProbe: running the smallest (K,σ,μ)→c on the native broadband FLOWING engine

**PROBE (platform-engineering experiment, 2026-05-29, maintainer-directed).** NOT a
WS-authored substrate file; NOT an SS-3 firing; This module only *assembles*
already-shipped 0-sorry content and checks that the generative engine — the FLOWING coupling
`I_S` — runs end-to-end to a forced number on the smallest σ-hosting object, with the
broadband (dense-spectrum) flow as the engine, not an obstacle.

The maintainer correction this probe tests: the generative engine IS the broadband flowing
part, and the "broadband ⟹ unsamplable ⟹ LMIL-walled" equation was a framing artifact —
refuted in-repo by `ModularSpectrumDensity.modularSpectrum_dense` (constructive dense spectrum,
0-sorry) sitting next to the file that claimed broadband content cannot be built.

The legs (all from shipped 0-sorry modules):
  · σ-leg (FLOWING): `EntropyFlowEigenvalue.sigma_flowing` — the integration coupling I_S is
      σ_t-carried, non-trivial at entropy frequency h = log φ. Broadband: the flow's spectrum
      is dense (`ModularSpectrumDensity.modularSpectrum_dense`).
  · K-leg (object): the smallest σ-HOSTING forced object. σ hosts at degree 7 only for det=+1
      (`GL2ZMobiusOrbits.sigma_hosted_iff_det_pos`); the framework's own RM cat map M_φ has
      det=−1 (`det_Mφ`) so does NOT host — the forced lift is M_φ² (det +1, λ=φ²).
  · μ-leg (consistency): the K=2 ↔ μ=2 doubling = the SAME det(−1→+1) orientation lift as
      M_φ → M_φ², witnessed by `geodesicLength_eq_two_mul_entropy` (ℓ = 2·h).
  · c (output): the flow-invariant of the σ-leg on the forced object = entropy(M_φ²) = 2·log φ.
-/

import RET.Convergence.EntropyFlowEigenvalue
import RET.Convergence.GL2ZMobiusOrbits
import RET.Convergence.ModularSpectrumDensity

namespace RET.Convergence.GenerativeExtractionProbe

open RET.Convergence
open RET.Convergence.RotationFlowEigenvalue (PhaseCircle)

/-! ## σ-leg: the engine is the FLOWING coupling, and it is broadband -/

/-- σ-leg fires: the integration coupling I_S is σ_t-carried (non-trivial flow) at the
cat-map entropy frequency h = log φ. (Re-export of the shipped `sigma_flowing`.) -/
theorem sigma_leg_flowing : ∃ t : ℝ, EntropyFlowEigenvalue.entropyFlow
    EntropyFlowEigenvalue.sigmaEntropy t 1 ≠ 1 :=
  EntropyFlowEigenvalue.sigma_flowing

/-- The flowing engine is BROADBAND: for irrational rotation number the modular spectrum is
dense in the phase circle (the type-III signature). This is the content the stale framing said
"cannot be constructively built because it is broadband" — built, 0-sorry. -/
theorem engine_is_broadband (θ : ℝ) (hθ : Irrational θ) :
    DenseRange (· • θ : ℤ → PhaseCircle) :=
  ModularSpectrumDensity.modularSpectrum_dense θ hθ

/-! ## K-leg: the smallest σ-hosting forced object -/

/-- The framework's own RM cat map M_φ does NOT host the free σ-class at degree 7
(det M_φ = −1). So the engine cannot run on M_φ directly. -/
theorem Mphi_does_not_host {n : ℤ} (hn : GL2ZMobiusOrbits.detTwist GL2ZMobiusOrbits.Mφ * n = 0) :
    n = 0 :=
  GL2ZMobiusOrbits.Mφ_does_not_host_sigma hn

/-- M_φ² is orientation-preserving (det = +1): the forced lift that DOES host σ at degree 7.
det(M_φ²) = det(M_φ)² = (−1)² = +1. -/
theorem Mphi_sq_hosts : Matrix.det (GL2ZMobiusOrbits.Mφ * GL2ZMobiusOrbits.Mφ) = 1 := by
  rw [Matrix.det_mul, GL2ZMobiusOrbits.det_Mφ]; norm_num

/-- Confirming the discriminant: M_φ² satisfies the σ-hosting criterion (det = +1 ⟹ the
degree-7 twist vanishes, σ hosted as free rank-1). -/
theorem Mphi_sq_sigma_hosted :
    (∀ n : ℤ, GL2ZMobiusOrbits.detTwist (GL2ZMobiusOrbits.Mφ * GL2ZMobiusOrbits.Mφ) * n = 0) := by
  intro n
  rw [GL2ZMobiusOrbits.detTwist_det_one Mphi_sq_hosts, zero_mul]

/-! ## μ-leg: the K=2 ↔ μ=2 doubling IS the orientation lift (not an independent knob) -/

/-- The μ-leg doubling is the same factor-of-2 as the geodesic-vs-entropy relation:
ℓ = 2·h. The (K=2, μ=2) consistency factor and the M_φ→M_φ² orientation lift are one
structural fact, which is why the combination is forced rather than fitted. -/
theorem mu_leg_doubling_is_orientation_lift :
    GL2ZMobiusOrbits.geodesicLength = 2 * GL2ZMobiusOrbits.entropy :=
  GL2ZMobiusOrbits.geodesicLength_eq_two_mul_entropy

/-! ## c: the engine fires to a forced number -/

/-- **THE EXTRACTED CONSTANT.** c = entropy of the smallest σ-hosting forced object
= entropy(M_φ²) = 2·log φ. Defined as the geodesic length, which equals 2·entropy(M_φ). -/
noncomputable def cExtracted : ℝ := GL2ZMobiusOrbits.geodesicLength

/-- The extracted constant is exactly 2·log φ. -/
theorem cExtracted_eq : cExtracted = 2 * Real.log GL2ZMobiusOrbits.phi := by
  unfold cExtracted GL2ZMobiusOrbits.geodesicLength; rfl

/-- The extracted constant is positive and non-trivial (the engine did not collapse to 0 —
i.e. it fired on a genuinely hyperbolic/flowing object, not a static one). -/
theorem cExtracted_pos : 0 < cExtracted := by
  rw [cExtracted_eq]
  have := GL2ZMobiusOrbits.entropy_pos
  unfold GL2ZMobiusOrbits.entropy at this
  linarith

/-- **THE ENGINE FIRES (assembled).** On the smallest σ-hosting forced object (M_φ², det=+1),
the FLOWING σ-leg is non-trivial AND the extracted flow-invariant c = 2·log φ is a forced,
positive, 0-sorry real number — sourced through the broadband (dense-spectrum) flow, not
routed around it. This is the generative engine running end-to-end on shipped native content.
NOT an SS-3 firing (no named physical constant; no floor advance) — see RUN.md §5. -/
theorem engine_fires :
    (∃ t : ℝ, EntropyFlowEigenvalue.entropyFlow EntropyFlowEigenvalue.sigmaEntropy t 1 ≠ 1)
      ∧ Matrix.det (GL2ZMobiusOrbits.Mφ * GL2ZMobiusOrbits.Mφ) = 1
      ∧ cExtracted = 2 * Real.log GL2ZMobiusOrbits.phi
      ∧ 0 < cExtracted :=
  ⟨sigma_leg_flowing, Mphi_sq_hosts, cExtracted_eq, cExtracted_pos⟩

/-- info: 'RET.Convergence.GenerativeExtractionProbe.engine_fires' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms engine_fires

end RET.Convergence.GenerativeExtractionProbe
