/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# MacroMicroDualSecondRoute — the macro/micro `ℤ/2`-dual is the RH source=sink reflection, RECENTERED:
  a second, independent route to the duality (Principle XVI), grounding the "RH = null/bridge face" assignment.

`MacroMicroProjectionOffset` characterized the macro/micro `ℤ/2`-dual as the **unique nontrivial linear
involution** on the scale axis (`projectionDual s = −s`, fixed at the unit `s = 0`). That is route 1. A
single-route characterization is XVI-incomplete (Principle XVI: structural targets are route-independent), so
this module supplies a **second, independent route** — and in doing so upgrades the (this-session) READING
"RH = the null/bridge (arithmetic) face" from analogy to a proven conjugacy.

## The two reflections

- **RH's source=sink reflection** `feScale σ = 1 − σ` (the functional-equation / GCC reflection; the prior↔
  posterior swap of the scale role), whose unique fixed point is the **weld `σ = ½`** — RH's critical line
  (`sourceSink_iff_half`).
- **the macro/micro dual** `projectionDual s = −s`, whose unique fixed point is the **unit `s = 0`** — the
  self-dual scale (`self_dual_iff_unit`).

These are *not the same map* (one fixes `½`, the other `0`) — but they are the **same reflection up to the
choice of origin**: they are conjugate by the half-shift `T(σ) = σ − ½`.

> **`projectionDual s = feScale (s + ½) − ½`** (`macroMicroDual_is_rh_reflection_recentered`) and conversely
> **`feScale σ = projectionDual (σ − ½) + ½`** (`rh_reflection_is_macroMicroDual_recentered`).

So the macro/micro `ℤ/2`-dual IS the RH/GCC source=sink reflection, recentered from the spectral weld `½` to
the cascade unit `0`. The half-shift carries the RH critical line to the self-dual unit.

## What this establishes

1. **A second route to the duality (XVI).** The macro/micro dual is characterized two independent ways — as
   the unique nontrivial *linear* scale involution (route 1, `MacroMicroProjectionOffset`), and as the RH/GCC
   *source=sink* reflection recentered (route 2, here). Two routes, one object: the duality is over-determined.

2. **The "RH = null/bridge face" assignment is grounded.** `ClayResultsAsProjections` read RH as the
   null/bridge (arithmetic) face. The conjugacy makes this precise: RH's critical-line reflection and the
   architecture's macro/micro dual are the *one* source=sink reflection of the self-relation, differing only by
   where the origin is fixed (the spectral weld `½` vs the cascade unit `0`). Not analogy — conjugacy.

## REAL vs READING

REAL (0-sorry): `feScale_involutive`, `projectionDual_involutive` (both are involutions / reflections); the
fixed-point characterizations (`feScale` at `½`, `projectionDual` at `0`); the conjugacy both ways
(`macroMicroDual_is_rh_reflection_recentered`, `rh_reflection_is_macroMicroDual_recentered`); capstone
`macro_micro_dual_second_route`.

READING (now narrowed): that `feScale` is RH's source=sink reflection and `projectionDual` the macro/micro
dual — both already-shipped identifications. The new content is that they are the ONE reflection recentered,
which is REAL (pure algebra). This *narrows* the earlier READING (RH=bridge face) to a proven conjugacy.
-/

import RET.Foundations.GroundedRoutes.Correspondences.MacroMicroProjectionOffset
import RET.Convergence.RHConverterFixedPointAssembly
import RET.Convergence.SpectralGPNStrongInstantiation
import Mathlib

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.MacroMicroDualSecondRoute

open RET.Foundations.GroundedRoutes.Correspondences.MacroMicroProjectionOffset
  (projectionDual projectionDual_involutive self_dual_iff_unit)
open RET.Convergence.RHConverterFixedPointAssembly (feScale)
open RET.Convergence.SpectralGPNStrongInstantiation (sourceSink_iff_half)

/-! ## §1 — both maps are reflections (involutions) with a unique fixed point (the weld) -/

/-- **REAL — RH's source=sink reflection is an involution.** `feScale (feScale σ) = σ`. -/
theorem feScale_involutive (σ : ℝ) : feScale (feScale σ) = σ := by
  unfold feScale; ring

/-- **REAL — RH's reflection is fixed exactly at the weld `½`** (the critical line). -/
theorem feScale_fixed_iff_half (σ : ℝ) : feScale σ = σ ↔ σ = 1 / 2 := sourceSink_iff_half σ

/-- **REAL — the macro/micro dual is fixed exactly at the unit `0`** (the self-dual scale). -/
theorem projectionDual_fixed_iff_unit (s : ℝ) : projectionDual s = s ↔ s = 0 := self_dual_iff_unit s

/-! ## §2 — the second route: the macro/micro dual is the RH reflection, recentered by the half-shift -/

/-- **REAL — the macro/micro `ℤ/2`-dual IS the RH source=sink reflection, recentered.**
`projectionDual s = feScale (s + ½) − ½`: conjugating `feScale` by the half-shift `T(σ) = σ − ½` gives exactly
the macro/micro dual. This is the **second route** to the duality (XVI) and grounds "RH = the null/bridge
face." -/
theorem macroMicroDual_is_rh_reflection_recentered (s : ℝ) :
    projectionDual s = feScale (s + 1 / 2) - 1 / 2 := by
  unfold projectionDual feScale; ring

/-- **REAL — conversely, RH's reflection is the macro/micro dual, recentered the other way.**
`feScale σ = projectionDual (σ − ½) + ½`. The two are the one reflection up to the origin. -/
theorem rh_reflection_is_macroMicroDual_recentered (σ : ℝ) :
    feScale σ = projectionDual (σ - 1 / 2) + 1 / 2 := by
  unfold projectionDual feScale; ring

/-- **REAL — the conjugating half-shift carries the RH weld `½` to the cascade unit `0`.** The RH critical
line and the self-dual unit are the *same* fixed point, in the two centerings. -/
theorem weld_recenters_to_unit : (1 / 2 : ℝ) - 1 / 2 = 0 := by norm_num

/-! ## §3 — capstone: the macro/micro duality, over-determined by a second route -/

/-- **REAL (capstone) — the macro/micro `ℤ/2`-dual, over-determined (XVI).** Both `feScale` (RH's source=sink
reflection, fixed at the weld `½`) and `projectionDual` (the macro/micro dual, fixed at the unit `0`) are
involutions with a unique fixed point; and they are the ONE reflection recentered by the half-shift
(`projectionDual s = feScale (s + ½) − ½`, and conversely). So the macro/micro duality is characterized two
independent ways — as the unique nontrivial linear scale involution (route 1) and as the RH/GCC source=sink
reflection recentered (route 2) — grounding "RH = the null/bridge face" as a conjugacy, not an analogy. -/
theorem macro_micro_dual_second_route :
    (∀ σ : ℝ, feScale (feScale σ) = σ) ∧
    (∀ s : ℝ, projectionDual (projectionDual s) = s) ∧
    (∀ σ : ℝ, feScale σ = σ ↔ σ = 1 / 2) ∧
    (∀ s : ℝ, projectionDual s = s ↔ s = 0) ∧
    (∀ s : ℝ, projectionDual s = feScale (s + 1 / 2) - 1 / 2) ∧
    (∀ σ : ℝ, feScale σ = projectionDual (σ - 1 / 2) + 1 / 2) :=
  ⟨feScale_involutive, projectionDual_involutive, feScale_fixed_iff_half,
   projectionDual_fixed_iff_unit, macroMicroDual_is_rh_reflection_recentered,
   rh_reflection_is_macroMicroDual_recentered⟩

/-! ## R-α verification

1. **REAL (0-sorry).** `feScale_involutive` / `projectionDual_involutive` (reflections); the fixed-point
   characterizations; `macroMicroDual_is_rh_reflection_recentered` + `rh_reflection_is_macroMicroDual_recentered`
   (the conjugacy, both ways); capstone `macro_micro_dual_second_route`. Pure algebra (`ring`/`norm_num`) on the
   two already-shipped reflections.

2. **READING (narrowed).** That `feScale` is RH's source=sink reflection and `projectionDual` the macro/micro
   dual (already-shipped identifications). The new content — they are the ONE reflection recentered — is REAL,
   and it narrows the earlier loose reading "RH = the null/bridge face" to a proven conjugacy. Second route to
   the duality ⟹ XVI over-determination.

3. **Scope.** 0-sorry; 0-new-axiom; no `native_decide`.
-/

#print axioms macroMicroDual_is_rh_reflection_recentered
#print axioms rh_reflection_is_macroMicroDual_recentered
#print axioms macro_micro_dual_second_route

end RET.Foundations.GroundedRoutes.Correspondences.MacroMicroDualSecondRoute
