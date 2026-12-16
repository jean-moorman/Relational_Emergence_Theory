/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.UniversalCoverCarrier: the modular flow as the descent of ℝ-translation

**Leg 3 (the carrier) of the RET-native Tomita–Takesaki/Connes alternative**
(drafts/2026-05-27_ret-native-modular-369). The modular flow Δ^{it} is a
one-parameter ℝ-action. RET's claim is that its carrier is **RET's own derived
continuum ℝ — the universal cover of the phase circle** U(1) = ℝ/ℤ (the
null/light projection; ι = ℝ-as-universal-cover-of-U(1)). This module promotes
that carrier identity from a docstring remark (it lived only in
`RET.Null.LightPhaseCircleWitness` (quarantined)) to theorems:

* `coverπ : ℝ → U(1)`, `t ↦ ↑t`, is a **covering map** (`coverπ_isCoveringMap`,
  Mathlib `AddCircle.isCoveringMap_coe`) — ℝ genuinely covers the phase circle;
* it is an **additive (group) covering** (`coverπ_add`, `coverπ_zero`);
* **the rotation flow is the descent of ℝ-translation** (`flow_descends`,
  `coverπ_equivariant`): `rotateR s (coverπ t) = coverπ (t + s)`, i.e. the
  modular flow `rotateR` on U(1) is exactly the projection, along the covering
  map, of translation by `s` on the cover ℝ — the Δ^{i·} flow carried by the
  continuum;
* the Fourier eigenvalue is carried down: `fourier n (coverπ t) = e^{2πint}`
  (`fourier_coverπ`).

**Honest scope.** This proves the GEOMETRIC carrier identity (ℝ-translation
descends to the rotation flow via the covering map). The *forcing* that this ℝ
IS RET's ambient continuum — ι = ℝ-as-universal-cover-of-U(1), Pontryagin-dual
of framework-ℤ — remains **WS9-v2 / WS4 candidate substrate** (Alt-3,
candidate-exploratory, not yet forced over Alt-2; WS4 ι↔ℝ PARTIAL). This module
discharges the geometry; it does NOT close that forcing, and it does NOT touch
the broadband III₁ stratum. TT/Connes is the convergent case study
(Principle XXIII), cited not imported. 0-sorry/0-axiom.

## R-α verification: see §R-alpha subsection at module bottom
-/

import Mathlib.Topology.Covering.AddCircle
import RET.Convergence.RotationFlowEigenvalue

namespace RET.Convergence.UniversalCoverCarrier

open RET.Convergence.RotationFlowEigenvalue

/-! ## The covering map ℝ → U(1) -/

/-- The covering map of the phase circle by its universal cover ℝ:
`coverπ t = ↑t ∈ U(1) = ℝ/ℤ`. RET's derived continuum projecting to the phase
circle (the null/light projection). -/
noncomputable def coverπ (t : ℝ) : PhaseCircle := (↑t : PhaseCircle)

/-- **ℝ genuinely covers the phase circle** (Mathlib `AddCircle.isCoveringMap_coe`):
`coverπ` is a covering map. This is the precise sense in which ℝ is the
universal cover of U(1). -/
theorem coverπ_isCoveringMap : IsCoveringMap coverπ := by
  unfold coverπ
  exact AddCircle.isCoveringMap_coe 1

/-- The covering map is additive (a group covering). -/
theorem coverπ_add (s t : ℝ) : coverπ (s + t) = coverπ s + coverπ t := by
  unfold coverπ; rw [AddCircle.coe_add]

@[simp] theorem coverπ_zero : coverπ 0 = 0 := by
  unfold coverπ; simp

/-! ## The flow is the descent of ℝ-translation (the carrier identity) -/

/-- **The modular flow is the descent of ℝ-translation along the cover:**
`rotateR s (coverπ t) = coverπ (t + s)`. The one-parameter flow `rotateR` (the
Δ^{i·} flow) on U(1) is exactly the projection of translation-by-`s` on the
universal cover ℝ — the carrier identity, now a theorem. -/
theorem flow_descends (s t : ℝ) : rotateR s (coverπ t) = coverπ (t + s) := by
  unfold rotateR coverπ
  rw [AddCircle.coe_add]

/-- The covering map intertwines ℝ-translation (upstairs) with the rotation flow
(downstairs): `coverπ ∘ (· + s) = (rotateR s) ∘ coverπ`. The equivariance that
makes ℝ the carrier of the modular flow. -/
theorem coverπ_equivariant (s : ℝ) :
    (fun t => coverπ (t + s)) = (fun t => rotateR s (coverπ t)) := by
  funext t; exact (flow_descends s t).symm

/-- The Fourier eigenvalue is carried down the cover:
`fourier n (coverπ t) = e^{2πint}`. -/
theorem fourier_coverπ (n : ℤ) (t : ℝ) :
    fourier n (coverπ t) = Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑t) := by
  unfold coverπ
  exact fourier_coe_one t

/-! ## §R-alpha — R-α verification subsection

1. **The carrier identity (Leg 3), promoted to theorem**: `flow_descends` +
   `coverπ_equivariant` prove that the modular flow `rotateR` on U(1) is the
   descent, along the covering map `coverπ : ℝ → U(1)`, of ℝ-translation on the
   universal cover. `coverπ_isCoveringMap` (Mathlib `AddCircle.isCoveringMap_coe`)
   certifies ℝ as a genuine cover. This was previously only a docstring remark
   in `RET.Null.LightPhaseCircleWitness` (quarantined).

2. **Honest forcing boundary**: this discharges the GEOMETRY only. That this ℝ
   IS RET's ambient continuum (ι = ℝ-as-universal-cover-of-U(1),
   Pontryagin-dual of framework-ℤ) is WS9-v2 / WS4 candidate substrate (Alt-3,
   not forced over Alt-2; WS4 ι↔ℝ PARTIAL). NOT closed here.

3. **Convergence-not-dependence (Principle XVI/XXIII)**: the continuous modular
   flow's carrier is the grounded universal-cover geometry; TT/Connes' Δ^{it}
   (the unbounded-generator one-parameter unitary group, Stone's theorem) is the
   convergent case study, cited not imported.

4. **No-conflation / scope**: classical covering-space + `AddCircle` geometry,
   below the LMIL wall. Does NOT construct Stone's theorem / the unbounded
   self-adjoint generator (the convergent case study), and does NOT force the
   ambient-ℝ identification (WS9/WS4 substrate).

5. **0-sorry / 0-axiom**: theorems discharge via `AddCircle.isCoveringMap_coe` /
   `AddCircle.coe_add` / `fourier_coe_one`; no `sorry`, no new axioms.
-/

end RET.Convergence.UniversalCoverCarrier
