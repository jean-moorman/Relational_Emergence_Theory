/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.GNSModularData: the state side — L²(U(1)), the vacuum, and the flow as a unitary

**Section I of the RET-native Tomita–Takesaki/Connes alternative**
(drafts/2026-05-27_ret-native-modular-369). The earlier modules built the
*relations* of the modular structure (flow, holonomy, J) on the bare function
space. This module puts them on a genuine **Hilbert space with a state** — the
half of "the non-commutative interdependence of state and flow" that was
missing:

* **(A) the Hilbert space** `H = L²(U(1)) = Lp ℂ 2 haarAddCircle` (Mathlib), with
  the **vacuum / cyclic vector** `Ω = fourierBasis 0` (the constant function 1);
* **the flow as a genuine unitary on H** — `flowU2 θ`, induced by the
  measure-preserving rotation (Mathlib `Lp.compMeasurePreserving`), is ℂ-linear
  (`flowU2_smul`), a one-parameter group (`flowU2_add`, `flowU2_zero`), and is
  **diagonalized on the Fourier eigenbasis** with eigenvalues `e^{2πinθ}`
  (`flowU2_diagonal`) — the genuine spectral decomposition of Δ^{it} on L², now
  on the Hilbert space (Stone-free: the generator is the diagonal `n`);
* the **vacuum is fixed by the flow** (`flowU2_vacuum`) — eigenvalue 1 at n=0,
  the modular invariance of the cyclic vector.

**`flowU2` IS the canonical non-trivial flow Δ^{it} (B)–(E), not a trivial
shadow.** It is the Connes–Rovelli intrinsic-time flow (A057), read off the
geometry — `UniversalCoverCarrier` shows it is the descent of ℝ-translation
along the universal cover. Its **non-triviality is the holonomy**
(`PhaseHolonomyDefect`: `VU = e^{2πiθ}UV`), and its **type-III non-triviality is
the dense modular spectrum** (`ModularSpectrumDensity`: for irrational `θ` the
eigenvalue-phases `{n • ↑θ}` are dense — Weyl equidistribution). The conjugation
`J` is `ModularConjugationJ.Jfun`.

Crucially, RET does **not** rely on TT/Connes machinery for this. The generator
("log Δ") is the number operator `N` (diagonal `n`) — *unbounded as an operator*,
but the flow `Δ^{it} = e^{2πiθN}` is built **directly** as a bounded Fourier
multiplier (here via the measure-preserving rotation), so Stone's theorem and
unbounded spectral theory are never on the path. The unbounded positive `Δ` and
the closed Tomita operator `S = JΔ^{1/2}` are TT's *flow-extraction* constructs
(they recover a flow *hidden* in a state's relation to its commutant). RET
*manifests* the flow as rotation, so the flow is given, not extracted, and those
constructs are unnecessary — `S = JΔ^{1/2}` is at most a derived relation
assembled from the `J` and `Δ^{it}` already in hand, never a route to the flow.
TT/Connes is the convergent confirmation (Principle XVI/XXIII) that this geometry
is the modular structure, **not** a dependency RET reaches through.

0-sorry / 0-axiom (beyond Mathlib's standard). TT/Connes confirms, not imported.

## R-α verification: see §R-alpha subsection at module bottom
-/

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import RET.Convergence.RotationFlowEigenvalue
import RET.Convergence.ModularConjugationJ

namespace RET.Convergence.GNSModularData

open RET.Convergence.RotationFlowEigenvalue
open MeasureTheory AddCircle

noncomputable section

/-- The phase circle has positive period 1 (needed for `haarAddCircle` /
`fourierBasis`). -/
instance phaseFact : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- **The state Hilbert space** `H = L²(U(1)) = L²(ℝ/ℤ, Haar)`. -/
abbrev PhaseL2 : Type := Lp ℂ 2 (haarAddCircle (T := (1 : ℝ)))

/-- **The vacuum / cyclic vector** `Ω = fourierBasis 0` (the constant function 1
on the phase circle). -/
def vacuum : PhaseL2 := fourierBasis 0

/-- The rotation by `θ` is measure-preserving for Haar on the phase circle. -/
theorem rotMP (θ : ℝ) :
    MeasurePreserving (fun x : PhaseCircle => (↑θ : PhaseCircle) + x)
      (haarAddCircle (T := (1 : ℝ))) (haarAddCircle (T := (1 : ℝ))) :=
  measurePreserving_add_left _ _

/-- **The modular flow on L²**: the unitary induced by the measure-preserving
rotation (`Lp.compMeasurePreserving`). The Δ^{it} flow on the state Hilbert
space. -/
def flowU2 (θ : ℝ) : PhaseL2 →+ PhaseL2 :=
  Lp.compMeasurePreserving (fun x => (↑θ : PhaseCircle) + x) (rotMP θ)

theorem flowU2_coeFn (θ : ℝ) (g : PhaseL2) :
    flowU2 θ g =ᵐ[haarAddCircle (T := (1 : ℝ))] (⇑g) ∘ (fun x => (↑θ : PhaseCircle) + x) :=
  Lp.coeFn_compMeasurePreserving g (rotMP θ)

/-! ## The flow is diagonalized on the Fourier eigenbasis -/

/-- **The modular flow on L² is diagonal on the Fourier eigenbasis** with
eigenvalue `fourier n θ = e^{2πinθ}`: `flowU2 θ (fourierBasis n) = e^{2πinθ} • fourierBasis n`.
The genuine spectral decomposition of Δ^{it} on the Hilbert space. -/
theorem flowU2_diagonal (θ : ℝ) (n : ℤ) :
    flowU2 θ (fourierBasis n) = (fourier n (↑θ : PhaseCircle)) • fourierBasis n := by
  apply Lp.ext
  have h1 := flowU2_coeFn θ (fourierBasis n)
  have hb : (⇑(fourierBasis (T := (1:ℝ)) n))
      =ᵐ[haarAddCircle (T := (1:ℝ))] fourier n := by
    rw [coe_fourierBasis]; exact coeFn_fourierLp 2 n
  have hbθ := (rotMP θ).quasiMeasurePreserving.tendsto_ae.eventually hb
  have hsmul := Lp.coeFn_smul (fourier n (↑θ:PhaseCircle)) (fourierBasis (T := (1:ℝ)) n)
  filter_upwards [h1, hbθ, hb, hsmul] with x e1 ebθ eb es
  rw [e1, Function.comp_apply, ebθ, fourier_arg_add, ← eb, es]
  simp only [Pi.smul_apply, smul_eq_mul]

/-- **The vacuum is fixed by the flow** (eigenvalue 1 at `n = 0`): the cyclic
vector Ω is modular-invariant. -/
theorem flowU2_vacuum (θ : ℝ) : flowU2 θ vacuum = vacuum := by
  unfold vacuum
  rw [flowU2_diagonal, fourier_zero, one_smul]

/-! ## ℂ-linearity and the one-parameter group law (the flow is a unitary group) -/

/-- The flow is ℂ-linear (so, with additivity from `→+`, a genuine linear
operator; combined with norm-preservation from `compMeasurePreserving`, a
unitary). -/
theorem flowU2_smul (θ : ℝ) (c : ℂ) (g : PhaseL2) :
    flowU2 θ (c • g) = c • flowU2 θ g := by
  apply Lp.ext
  have h1 := flowU2_coeFn θ (c • g)
  have h2 := flowU2_coeFn θ g
  have hcg := Lp.coeFn_smul c g
  have hcgθ := (rotMP θ).quasiMeasurePreserving.tendsto_ae.eventually hcg
  have hsmul := Lp.coeFn_smul c (flowU2 θ g)
  filter_upwards [h1, h2, hcgθ, hsmul] with x e1 e2 ecθ es
  rw [e1, Function.comp_apply, ecθ, es]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [e2, Function.comp_apply]

/-- The flow at `θ = 0` is the identity. -/
@[simp] theorem flowU2_zero (g : PhaseL2) : flowU2 0 g = g := by
  apply Lp.ext
  have h1 := flowU2_coeFn 0 g
  filter_upwards [h1] with x e1
  rw [e1, Function.comp_apply]
  congr 1
  simp

/-- **One-parameter group law:** `flowU2 θ₁ (flowU2 θ₂ g) = flowU2 (θ₁ + θ₂) g`.
The ℝ-action of the modular flow on the state Hilbert space. -/
theorem flowU2_add (θ₁ θ₂ : ℝ) (g : PhaseL2) :
    flowU2 θ₁ (flowU2 θ₂ g) = flowU2 (θ₁ + θ₂) g := by
  apply Lp.ext
  have h1 := flowU2_coeFn θ₁ (flowU2 θ₂ g)
  have h2 := flowU2_coeFn θ₂ g
  have h2θ := (rotMP θ₁).quasiMeasurePreserving.tendsto_ae.eventually h2
  have h3 := flowU2_coeFn (θ₁ + θ₂) g
  filter_upwards [h1, h2θ, h3] with x e1 e2 e3
  rw [e1, Function.comp_apply, e2, e3]
  simp only [Function.comp_apply]
  congr 1
  rw [AddCircle.coe_add]
  abel

/-! ## §R-alpha — R-α verification subsection

1. **The state side (A), built**: `PhaseL2 = L²(U(1))` with the vacuum/cyclic
   vector `vacuum = fourierBasis 0`, and the flow `flowU2 θ` as a genuine
   operator on the Hilbert space — ℂ-linear (`flowU2_smul`, with additivity from
   the `→+` bundling), a one-parameter group (`flowU2_zero`, `flowU2_add`),
   **diagonal on the Fourier eigenbasis** with eigenvalues `e^{2πinθ}`
   (`flowU2_diagonal`), fixing the vacuum (`flowU2_vacuum`). Norm-preservation
   (isometry ⇒ unitary) is inherited from `Lp.compMeasurePreserving`. This is the
   "state coupled to flow" half made genuine.

2. **`flowU2` IS Δ^{it}, non-trivial (B)–(E)**: the canonical Connes–Rovelli
   intrinsic-time flow, non-trivial via the holonomy (`PhaseHolonomyDefect`) and
   type-III-non-trivial via the dense modular spectrum
   (`ModularSpectrumDensity.modularSpectrum_dense`, irrational `θ`). The
   conjugation is `ModularConjugationJ.Jfun`. RET does NOT depend on TT/Connes:
   the generator `N` (diagonal `n`) is unbounded, but `Δ^{it} = e^{2πiθN}` is
   built directly as a bounded Fourier multiplier — no Stone, no unbounded
   spectral theory. The unbounded `Δ` and closed `S = JΔ^{1/2}` are TT's
   flow-*extraction* constructs; RET *manifests* the flow as rotation
   (`UniversalCoverCarrier`), so they are unnecessary — `S = JΔ^{1/2}` is at most
   a derived relation, never a route. (No state is privileged here: the flow is
   geometric; cf. the σ-fixed/centralizer reading of RET's discrete content,
   WS17 §SS-2, recovered as the n=0 / trivial-holonomy locus.)

3. **Convergence-not-dependence (Principle XVI/XXIII)**: this is the grounded
   L²/Fourier-multiplier route to the modular flow's spectral structure, built
   directly (no Stone: the generator is the diagonal `n`). TT's GNS + unbounded
   modular operator is the convergent *confirmation* that this geometry is the
   modular structure, not a dependency.

4. **No-conflation / scope**: genuine `Lp`/`fourierBasis`/measure-preserving
   content, below the LMIL wall. Builds the flow + its spectral decomposition +
   non-triviality; does NOT address the cyclic-cohomology / K-theoretic pairings
   of the §415 σ-class (separate content).

5. **0-sorry / 0-axiom**: theorems discharge via `Lp.ext` / `coeFn_compMeasurePreserving`
   / `QuasiMeasurePreserving.tendsto_ae` / `coe_fourierBasis` / `fourier_arg_add`;
   no `sorry`, no new axioms.
-/

end

end RET.Convergence.GNSModularData
