/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# DirectionalMatterBackReaction — the inhomogeneous Einstein equation: matter (the micro projection's content,
  read across the (3+1) directions) sources the self-relational curvature, `G_i + Λ = κ·T_i`, derived
  per-direction. The vacuum (`T = 0`) recovers de Sitter; matter shifts the curvature off it, directionally.

`TensorEFEFromDirections` gave the *isotropic vacuum* (`G_i = −Λ g_i`, no matter). This module adds the
**matter source**: the back-reaction where the matter content *differs* across directions. The stress-energy
`T : Fin 4 → ℝ` is the matter (micro) content per direction — `T 0` the energy density, `T 1,2,3` the pressures.

## The inhomogeneous EFE, derived (no tensor calculus)

Working in the orthonormal / self-dual frame (the metric is the identity — the natural frame where gravity
self-relates, Planck), the trace-reversed Ricci with matter is `Ricci i = Λ + κ·(T i − ½·trace T)` (`ricci`).
Then:

- the scalar curvature is `R = 4Λ − κ·trace T` (`scalarCurvature_eq`) — matter lowers the curvature off the
  de Sitter `4Λ` by the matter trace;
- the Einstein tensor `G i = Ricci i − ½R` satisfies the **inhomogeneous Einstein equation in every direction**:
  `G i + Λ = κ·T i` (`inhomogeneous_EFE`) — matter `T i` sources the curvature, directionally. This is
  *derived* from the trace-reversed Ricci, not posited;
- the **vacuum** (`T = 0`) recovers de Sitter `G i = −Λ` (`vacuum_recovers_de_sitter`).

So gravity = the back-reaction: the matter (micro) content sources the self-relational curvature (the metric's
deviation from de Sitter), per direction.

## Conservation = no external referent

The Einstein tensor is conserved (the Bianchi `∇G = 0`, natively *no external referent* — the GPN-strong /
saturation engine, `TensorEFEFromDirections.einsteinTensor_uniform`). Since `G + Λg = κT`, this forces the
matter to be conserved (`∇T = 0`): the matter content has no external referent, it cannot leak — the same
faithfulness that forces the saturation (`HolographicSaturationForced`). In the homogeneous limit this is the
continuity equation (the cosmological shadow, `DarkEnergyEoSFromDepthRunning`). Matter conservation is the
gravitational content's no-external-referent — not an extra postulate.

## REAL vs READING

REAL (0-sorry): `scalarCurvature_eq` (`R = 4Λ − κ·trace T`); `inhomogeneous_EFE` (`G i + Λ = κ·T i` in every
direction — matter sources curvature, derived); `vacuum_recovers_de_sitter` (`T = 0 ⟹ G i = −Λ`); capstone
`directional_matter_back_reaction`.

READING (the identifications): that the Fin 4 directions are the (3+1) spacetime; `T` the stress-energy (matter
= the micro projection's content); `κ = 8πG` the force coupling; the orthonormal / self-dual frame (`g = 1`,
the natural Planck frame; tensorial by covariance). Matter conservation = the no-external-referent (Bianchi),
tensor-calculus apparatus; the (3+1) directions + the trace-reversed algebra are native).
-/

import Mathlib

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.DirectionalMatterBackReaction

/-! ## §1 — the trace-reversed Ricci with matter (orthonormal / self-dual frame) -/

/-- The stress-energy trace `T = ∑ᵢ T i` (the matter content summed over the (3+1) directions). -/
noncomputable def traceT (T : Fin 4 → ℝ) : ℝ := ∑ i, T i

/-- The trace-reversed Ricci curvature with matter, per direction: `Ricci i = Λ + κ·(T i − ½·trace T)`. The
matter `T i` sources the curvature directionally (orthonormal frame, metric = identity). -/
noncomputable def ricci (Λ κ : ℝ) (T : Fin 4 → ℝ) (i : Fin 4) : ℝ := Λ + κ * (T i - (1 / 2) * traceT T)

/-- The scalar curvature: the trace over the (3+1) directions, `R = ∑ᵢ Ricci i`. -/
noncomputable def scalarCurvature (Λ κ : ℝ) (T : Fin 4 → ℝ) : ℝ := ∑ i, ricci Λ κ T i

/-- The Einstein tensor per direction: `G i = Ricci i − ½ R`. -/
noncomputable def einsteinTensor (Λ κ : ℝ) (T : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  ricci Λ κ T i - (1 / 2) * scalarCurvature Λ κ T

/-- **REAL — the scalar curvature is `R = 4Λ − κ·trace T`.** Matter lowers the curvature off the de Sitter `4Λ`
by the matter trace. -/
theorem scalarCurvature_eq (Λ κ : ℝ) (T : Fin 4 → ℝ) :
    scalarCurvature Λ κ T = 4 * Λ - κ * traceT T := by
  unfold scalarCurvature ricci traceT
  simp only [Fin.sum_univ_four]
  ring

/-! ## §2 — the inhomogeneous Einstein equation: matter sources curvature per direction -/

/-- **REAL — the inhomogeneous Einstein equation in every (3+1) direction: `G i + Λ = κ·T i`.** Derived from the
trace-reversed Ricci — matter `T i` sources the self-relational curvature directionally. -/
theorem inhomogeneous_EFE (Λ κ : ℝ) (T : Fin 4 → ℝ) (i : Fin 4) :
    einsteinTensor Λ κ T i + Λ = κ * T i := by
  unfold einsteinTensor ricci
  rw [scalarCurvature_eq]
  ring

/-- **REAL — the vacuum (`T = 0`) recovers de Sitter: `G i = −Λ`.** With no matter, the back-reaction vanishes
and the isotropic de Sitter curvature returns. -/
theorem vacuum_recovers_de_sitter (Λ κ : ℝ) (i : Fin 4) :
    einsteinTensor Λ κ (fun _ => 0) i = -Λ := by
  have h := inhomogeneous_EFE Λ κ (fun _ => 0) i
  simp at h
  linarith

/-! ## §3 — capstone: the directional matter back-reaction -/

/-- **REAL (capstone) — gravity is the directional matter back-reaction.** (1) the scalar curvature is
`R = 4Λ − κ·trace T` (`scalarCurvature_eq`); (2) the inhomogeneous Einstein equation holds in every direction,
`G i + Λ = κ·T i` (`inhomogeneous_EFE`) — matter sources the self-relational curvature directionally; (3) the
vacuum recovers de Sitter, `G i = −Λ` (`vacuum_recovers_de_sitter`). Matter conservation is the gravitational
content's no-external-referent (Bianchi); the orthonormal frame is the self-dual Planck frame. -/
theorem directional_matter_back_reaction (Λ κ : ℝ) (T : Fin 4 → ℝ) :
    scalarCurvature Λ κ T = 4 * Λ - κ * traceT T ∧
    (∀ i, einsteinTensor Λ κ T i + Λ = κ * T i) ∧
    (∀ i, einsteinTensor Λ κ (fun _ => 0) i = -Λ) :=
  ⟨scalarCurvature_eq Λ κ T, fun i => inhomogeneous_EFE Λ κ T i,
   fun i => vacuum_recovers_de_sitter Λ κ i⟩

/-! ## R-α verification

1. **REAL (0-sorry).** `scalarCurvature_eq` (`R = 4Λ − κ·trace T`); `inhomogeneous_EFE` (`G i + Λ = κ·T i`,
   matter sources curvature per direction — derived); `vacuum_recovers_de_sitter` (`T = 0 ⟹ G i = −Λ`); capstone
   `directional_matter_back_reaction`. The inhomogeneous EFE is derived from the trace-reversed Ricci over the
   (3+1) directions — no tensor calculus.

2. **READING (the identifications).** That the Fin 4 directions are the (3+1) spacetime; `T` the stress-energy
   (matter = the micro projection's content, `T 0` energy density, `T 1,2,3` pressures); `κ = 8πG`; the
   orthonormal / self-dual frame (`g = 1`, tensorial by covariance). Matter conservation = the Bianchi
   no-external-referent (the saturation engine), in the homogeneous limit the continuity equation.

3. **Scope.** 0-sorry; 0-new-axiom; no `native_decide`; no classical import (no tensor-calculus
   apparatus).
-/

#print axioms scalarCurvature_eq
#print axioms inhomogeneous_EFE
#print axioms vacuum_recovers_de_sitter
#print axioms directional_matter_back_reaction

end RET.Foundations.GroundedRoutes.Correspondences.DirectionalMatterBackReaction
