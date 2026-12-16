/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.RotationFlowEigenvalue: the RET-native modular flow as rotation on the phase circle

The first foundation module of the **RET-native Tomita–Takesaki/Connes
alternative** (drafts/2026-05-27_ret-native-modular-369). RET derives its
own continuum ℝ as the **universal cover of the phase circle** U(1) = ℝ/ℤ
(the null/light projection; ι = ℝ-as-universal-cover-of-U(1)), so the
one-parameter modular flow Δ^{it} — an ℝ-action — has a native,
Mathlib-grounded carrier: **ℝ-translation projecting to rotation on the
phase circle**, with NO type-III von Neumann machinery.

This module makes that carrier a theorem (it was previously docstring-only
in `RET.Null.LightPhaseCircleWitness` (quarantined)):

* the rotation flow `rotateR t : x ↦ x + ↑t` on `AddCircle 1`, lifted from
  ℝ-translation along the covering map ℝ → ℝ/ℤ, is a **one-parameter group**
  (`rotateR_zero`, `rotateR_add`) — the Δ^{it} structure indexed by the
  derived continuum ℝ;
* the **Fourier characters are its eigenfunctions** — the literal statement
  that the flow is diagonalized on the orthonormal Fourier eigenbasis of
  L²(U(1)): `fourier n (x + θ) = fourier n θ · fourier n x`
  (`fourier_rotation`), with explicit eigenvalue `e^{2πinθ}`
  (`fourier_rotation_eigenvalue`) and unit modulus `‖fourier n θ‖ = 1`
  (`fourier_eigenvalue_norm`) — i.e. the flow is **unitary** (the spectral
  decomposition of a modular flow, with the e-invariant labels
  `1/{2,24,240}` as the band-limited samples per `EInvariantAddCircle`).

**Scope (honest):** genuine `AddCircle`/`fourier` content, 0-sorry/0-axiom,
fully BELOW the LMIL wall (`BandLimitedDiscriminator`). It is the tractable
geometric carrier of the modular flow; it does NOT by itself derive the
non-commutative state↔flow interdependence (that is the
`PhaseHolonomyDefect` leg, where the rotation-algebra holonomy VU = e^{2πiθ}UV
enters) and does NOT touch the broadband III₁ stratum. TT/Connes (A_θ,
type-III₁) is the convergent operator-algebra case study, cited not imported
(Principle XXIII).

## R-α verification: see §R-alpha subsection at module bottom
-/

import Mathlib.Analysis.Fourier.AddCircle
import RET.Convergence.BandLimitedDiscriminator

namespace RET.Convergence.RotationFlowEigenvalue

open AddCircle

/-! ## The phase circle and the rotation flow -/

/-- The phase circle U(1) = ℝ/ℤ (Mathlib `AddCircle (1:ℝ)`); the null/light
projection's spectral face, with universal cover ℝ. -/
abbrev PhaseCircle : Type := AddCircle (1 : ℝ)

/-- The RET-native modular flow: rotation of the phase circle by the real
parameter `t`, lifted from ℝ-translation along the covering map ℝ → U(1).
This is the Δ^{it} one-parameter flow carried by the derived continuum ℝ. -/
noncomputable def rotateR (t : ℝ) (x : PhaseCircle) : PhaseCircle := x + (↑t : PhaseCircle)

/-! ## The one-parameter group law (the Δ^{it} flow structure) -/

/-- The flow at time `0` is the identity. -/
@[simp] theorem rotateR_zero (x : PhaseCircle) : rotateR 0 x = x := by
  simp [rotateR]

/-- **One-parameter group law:** `rotateR (s+t) = rotateR s ∘ rotateR t`.
This is the ℝ-action structure of the modular flow — the additive group ℝ
(the universal cover) acting by rotation, the Δ^{i(s+t)} = Δ^{is}Δ^{it}
content with NO operator-algebra machinery. -/
theorem rotateR_add (s t : ℝ) (x : PhaseCircle) :
    rotateR (s + t) x = rotateR s (rotateR t x) := by
  unfold rotateR
  rw [AddCircle.coe_add]; abel

/-! ## The Fourier characters are the eigenfunctions of the flow -/

/-- **Argument-additivity of the Fourier characters** (the character
property in the circle argument): `fourier n (x + y) = fourier n x · fourier n y`.
Mirrors Mathlib's `fourier_add` (index-additivity) on the other argument. -/
theorem fourier_arg_add {n : ℤ} {x y : PhaseCircle} :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp_rw [fourier_apply, smul_add, toCircle_add, Circle.coe_mul]

/-- **The modular flow is diagonalized on the Fourier eigenbasis:** rotation
by `θ` acts on the `n`-th Fourier character by the scalar `fourier n θ`.
This is the spectral decomposition of the RET-native modular flow — each
Fourier mode is an eigenfunction, exactly as Δ^{it} is diagonal on the modular
eigenbasis. -/
theorem fourier_rotation {n : ℤ} (θ x : PhaseCircle) :
    fourier n (x + θ) = fourier n θ * fourier n x := by
  rw [fourier_arg_add, mul_comm]

/-- The explicit eigenvalue of the `n`-th mode at the real phase `θ`:
`fourier n (↑θ) = e^{2πinθ}` on U(1) = ℝ/ℤ (period 1). -/
theorem fourier_coe_one {n : ℤ} (θ : ℝ) :
    fourier n (↑θ : PhaseCircle) = Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑θ) := by
  rw [fourier_coe_apply, Complex.ofReal_one, div_one]

/-- **The eigenvalue is on the unit circle (the flow is unitary):**
`‖fourier n θ‖ = 1`. The modular flow `Δ^{it}` acts by phases — it is a
one-parameter group of unitaries, captured here with no operator theory. -/
theorem fourier_eigenvalue_norm {n : ℤ} (θ : PhaseCircle) :
    ‖fourier n θ‖ = 1 := Circle.norm_coe _

/-- **The flow's spectral action with explicit eigenvalue:**
`fourier n (x + ↑θ) = e^{2πinθ} · fourier n x`. The complete RET-native
statement that the modular flow is rotation, diagonalized on the Fourier
eigenbasis, with eigenvalues the phases `e^{2πinθ}`. -/
theorem fourier_rotation_eigenvalue {n : ℤ} (θ : ℝ) (x : PhaseCircle) :
    fourier n (x + (↑θ : PhaseCircle))
      = Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑θ) * fourier n x := by
  rw [fourier_rotation, fourier_coe_one]

/-- The flow `rotateR` diagonalized on the Fourier eigenbasis (the same
statement phrased through the named ℝ-flow). -/
theorem fourier_rotateR_eigenvalue {n : ℤ} (t : ℝ) (x : PhaseCircle) :
    fourier n (rotateR t x)
      = Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑t) * fourier n x := by
  unfold rotateR
  exact fourier_rotation_eigenvalue t x

/-! ## Tie-in to the band-limited discriminator -/

/-- The rotation-flow content sits on the FiniteHeightDualizable stratum —
classical `AddCircle` Fourier, tractable, below the LMIL wall. The genuine
broadband III₁ flow is the `InfiniteHeightNonDualizable` stratum this does
NOT touch. -/
def rotationFlowStratum : RET.Convergence.BandLimitedDiscriminator.SpectralStratum :=
  .FiniteHeightDualizable

theorem rotationFlow_band_limited :
    rotationFlowStratum.bandLimited = true := rfl

/-! ## §R-alpha — R-α verification subsection

1. **The carrier identity (promoted from docstring to theorem)**:
   `rotateR` is the ℝ-translation rotation flow on U(1) = ℝ/ℤ, a
   one-parameter group (`rotateR_zero` + `rotateR_add`) — the Δ^{it}
   structure carried by RET's derived continuum ℝ (= universal cover of the
   phase circle; null/light projection, WS9-v2 Alt-3 candidate). This module
   discharges only the GEOMETRY; the ℝ-as-universal-cover *forcing* over
   Alt-2 remains WS9/WS4 substrate (candidate-grade), and the carrier-leg
   promotion is the §415 LMIL-006 grounded route per Principle XXIII.

2. **Genuine AddCircle/Fourier content**: `fourier_arg_add` mirrors Mathlib's
   `fourier_add`; `fourier_rotation`/`fourier_rotation_eigenvalue` are the
   spectral decomposition of the flow (Fourier modes are eigenfunctions,
   eigenvalues `e^{2πinθ}`); `fourier_eigenvalue_norm` = unit modulus
   (unitary). All real Mathlib theorems (`toCircle_add`, `fourier_coe_apply`,
   `Circle.norm_coe`).

3. **Convergence-not-dependence (Principle XVI/XXIII)**: TT/Connes (A_θ =
   C(S¹)⋊_θℤ, type-III₁) is the convergent operator-algebra case study, cited
   not imported. This module is the grounded geometric route for the modular
   flow's spectral structure; equivalence is convergence-grade, not a
   re-formalization of type-III.

4. **No-conflation / scope**: classical `AddCircle` Fourier, below the
   ∞-categorical LMIL wall (`rotationFlow_band_limited`). Does NOT derive the
   non-commutative state↔flow interdependence (the `PhaseHolonomyDefect` leg),
   the J-bridge, or anything on the broadband III₁ stratum.

5. **0-sorry / 0-axiom**: every theorem discharges via real Mathlib lemmas;
   no `sorry`, no new axioms.
-/

end RET.Convergence.RotationFlowEigenvalue
