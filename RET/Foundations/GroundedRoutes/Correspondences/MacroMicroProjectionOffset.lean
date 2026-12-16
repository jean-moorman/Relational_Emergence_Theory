/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# MacroMicroProjectionOffset — the matter↔cosmology offset `crossOffsetCosmo` is FORCED by the macro/micro
  `ℤ/2`-dual projection: the cosmological scale is the scale-reciprocal of the matter scale, so the offset is
  `−2·s_ref` — twice the one calibration. No de Sitter pole, no RG integral, no "smallness."

`OneCalibrationScaleBridgeResidual` isolated `crossOffsetCosmo` (the matter↔cosmology depth offset) as the one
explicit cross-domain quantity. It is dimensionless (a difference of depths), hence forced by Move 4 — and the
RET object that forces it is the **macro/micro `ℤ/2`-dual projection** (`P_D`, the forced `ℤ/2`-dual of the
projection architecture: macro = geometric/cosmological, micro = matter).

## The derivation

The `ℤ/2`-dual acts on the one scale axis (the additive depth group). A linear involution `s ↦ a·s` has
`a² = 1`; the nontrivial one is `a = −1` (`linear_involution_is_dual`) — i.e. the dual is **negation**,
`projectionDual s = −s`, the unique nontrivial order-2 scale automorphism. On scales this is **inversion /
reciprocity**: `scaleAddress(s)·scaleAddress(−s) = 1` (`dual_is_reciprocal`), with the **self-dual fixed point
the unit scale** `scaleAddress(0) = 1` (`self_dual_iff_unit`) — the geometric mean of the macro and micro
scales (`geometric_mean_is_self_dual`).

So macro (cosmology) is the scale-reciprocal of micro (matter) about the self-dual unit: matter at depth
`s_ref`, cosmology at the dual depth `−s_ref`. That fixes the cosmological depth (`duality_forces_cosmo_depth`:
`d = s_ref`), and hence

> **`crossOffsetCosmo = −2·s_ref`** (`crossOffsetCosmo_forced_by_duality`) — twice the one calibration (the
> matter depth), negated. The offset is FORCED, not a free cross-domain input.

There is no separate cosmological scale to fix: given the one calibration `s_ref`, the cosmological scale is
its `ℤ/2`-dual, and the offset is `−2·s_ref`. The apparent largeness is just `−2·(matter depth)` — a clean
structural relation, not a tuning or a hierarchy "problem."

## REAL vs READING

REAL (0-sorry): `linear_involution_is_dual` (the nontrivial linear scale involution is `−1`);
`dual_is_reciprocal` (`scaleAddress s · scaleAddress(−s) = 1`); `self_dual_iff_unit` / `geometric_mean_is_self_dual`
(self-dual fixed point = the unit = the geometric mean); `macroMicroOffset_forced` (`= −2m`);
`duality_forces_cosmo_depth` (the dual fixes `d = s_ref`, via injectivity of `scaleAddress`);
`crossOffsetCosmo_forced_by_duality` (`crossOffsetCosmo = −2·s_ref`).

READING (the one identification): that the macro/micro projection `ℤ/2`-dual (`P_D`, the forced `ℤ/2`-dual of
the projection architecture) acts on the scale axis as this inversion — i.e. the cosmological scale IS the
scale-reciprocal of the matter scale about the self-dual unit. This is RET architecture (the projection
duality), not a classical obstruction; the offset is forced from it. The one Move-4 calibration is the matter
depth `s_ref` (equivalently the self-dual unit scale).
-/

import RET.Foundations.GroundedRoutes.Correspondences.OneCalibrationScaleBridgeResidual
import Mathlib

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.MacroMicroProjectionOffset

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
open RET.Foundations.GroundedRoutes.Correspondences.OneCalibrationScaleBridgeResidual

/-! ## §1 — the macro/micro `ℤ/2`-dual on the scale axis is inversion (the unique nontrivial involution) -/

/-- **REAL — the nontrivial linear scale involution is `−1`.** A linear self-map `s ↦ a·s` with `a² = 1` and
`a ≠ 1` has `a = −1`: negation is the unique nontrivial order-2 automorphism of the scale axis. -/
theorem linear_involution_is_dual (a : ℝ) (hinv : a * a = 1) (hne : a ≠ 1) : a = -1 := by
  have h : (a - 1) * (a + 1) = 0 := by nlinarith [hinv]
  rcases mul_eq_zero.mp h with h1 | h2
  · exact absurd (by linarith) hne
  · linarith

/-- The macro/micro `ℤ/2`-dual depth: negation (scale inversion). -/
def projectionDual (s : ℝ) : ℝ := -s

theorem projectionDual_involutive (s : ℝ) : projectionDual (projectionDual s) = s := by
  unfold projectionDual; ring

theorem scaleAddress_zero : scaleAddress 0 = 1 := by
  unfold scaleAddress; rw [mul_zero, Real.exp_zero]

/-- **REAL — the dual is scale RECIPROCITY: `scaleAddress(s)·scaleAddress(−s) = 1`.** The macro scale is the
reciprocal of the micro scale. -/
theorem dual_is_reciprocal (s : ℝ) : scaleAddress s * scaleAddress (projectionDual s) = 1 := by
  unfold projectionDual
  rw [← group_law, add_neg_cancel, scaleAddress_zero]

/-! ## §2 — the self-dual fixed point is the unit scale (the geometric mean) -/

/-- **REAL — the self-dual fixed point is the unit depth `s = 0`** (`scaleAddress 0 = 1`). -/
theorem self_dual_iff_unit (s : ℝ) : projectionDual s = s ↔ s = 0 := by
  unfold projectionDual; constructor <;> intro h <;> linarith

/-- **REAL — the self-dual unit is the GEOMETRIC MEAN of the macro and micro scales.** -/
theorem geometric_mean_is_self_dual (s : ℝ) : scaleAddress ((s + projectionDual s) / 2) = 1 := by
  unfold projectionDual
  rw [show (s + -s) / 2 = 0 by ring, scaleAddress_zero]

/-! ## §3 — the macro↔micro offset is forced to `−2·(matter depth)` -/

/-- The macro↔micro offset on the one ruler: the dual depth minus the depth. -/
def macroMicroOffset (m : ℝ) : ℝ := projectionDual m - m

/-- **REAL — the macro↔micro offset is `−2m`** — twice the projection depth, by the `ℤ/2`-dual. -/
theorem macroMicroOffset_forced (m : ℝ) : macroMicroOffset m = -2 * m := by
  unfold macroMicroOffset projectionDual; ring

/-- **REAL — the dual fixes the cosmological depth to the matter depth.** If the cosmological scale is the
`ℤ/2`-dual of the matter scale (`scaleAddress(−d) = scaleAddress(projectionDual s_ref)`), then `d = s_ref`
(injectivity of `scaleAddress`). -/
theorem duality_forces_cosmo_depth (s_ref d : ℝ)
    (hdual : scaleAddress (-d) = scaleAddress (projectionDual s_ref)) : d = s_ref := by
  have h := scaleAddress_injective hdual
  unfold projectionDual at h
  linarith

/-- **REAL — `crossOffsetCosmo = −2·s_ref`, FORCED by the macro/micro `ℤ/2`-dual.** Given that the cosmological
scale is the scale-reciprocal of the matter scale (the macro/micro duality), the matter↔cosmology offset is
twice the one calibration (the matter depth), negated — not a free cross-domain unknown. -/
theorem crossOffsetCosmo_forced_by_duality (s_ref d : ℝ)
    (hdual : scaleAddress (-d) = scaleAddress (projectionDual s_ref)) :
    crossOffsetCosmo s_ref d = -2 * s_ref := by
  have hd : d = s_ref := duality_forces_cosmo_depth s_ref d hdual
  unfold crossOffsetCosmo; rw [hd]; ring

/-! ## §4 — assembled -/

/-- **REAL (capstone) — the matter↔cosmology offset is forced by the macro/micro `ℤ/2`-dual.** (1) the dual is
scale reciprocity (`scaleAddress(s)·scaleAddress(−s) = 1`), with the self-dual fixed point the unit scale (the
geometric mean of macro and micro); (2) given the macro/micro duality (cosmology = the scale-reciprocal of
matter), `crossOffsetCosmo = −2·s_ref` — twice the one calibration. The cross-domain offset is FORCED from
RET's own projection duality; the only dimensionful input is the matter depth `s_ref` (the self-dual unit
scale). No de Sitter pole, no RG integral, no hierarchy "problem." -/
theorem macro_micro_forces_offset (s_ref d : ℝ)
    (hdual : scaleAddress (-d) = scaleAddress (projectionDual s_ref)) :
    (∀ s, scaleAddress s * scaleAddress (projectionDual s) = 1) ∧
    (∀ s, projectionDual s = s ↔ s = 0) ∧
    (∀ m, macroMicroOffset m = -2 * m) ∧
    crossOffsetCosmo s_ref d = -2 * s_ref :=
  ⟨dual_is_reciprocal, self_dual_iff_unit, macroMicroOffset_forced,
   crossOffsetCosmo_forced_by_duality s_ref d hdual⟩

#print axioms linear_involution_is_dual
#print axioms dual_is_reciprocal
#print axioms duality_forces_cosmo_depth
#print axioms crossOffsetCosmo_forced_by_duality
#print axioms macro_micro_forces_offset

end RET.Foundations.GroundedRoutes.Correspondences.MacroMicroProjectionOffset
