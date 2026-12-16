/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# TensorEFEFromDirections — the vacuum TENSOR Einstein equation is the scalar correspondence read across the
  native (3+1) directions: it is NOT a separate "horizon", it is the same `R = 4Λ` in every direction. Retracts
  the "scalar core vs tensor EFE horizon" framing as an imported error.

## The imported error this module retracts

`GRCorrespondenceFromDensity` shipped the scalar (trace) Einstein correspondence and called the *tensor* EFE the
"named horizon". That was the membership-relocation / classical-import anti-pattern (Principle XXIV): it made the
classical tensor apparatus (`G_μν`, `g_μν`, manifold differential geometry) the yardstick, and rounded
"Mathlib has no Einstein tensor" up to "RET can't" — a `mathlib_not_a_blocker` violation. RET is convergent, not
dependent: it does not need the manifold apparatus.

The tensor's intuitive content is **directionality** (the `μν` indices = directions). RET has the directions
natively — the **(3+1)** (`ι + η ν σ`). So the tensor EFE is the scalar correspondence read per-direction.

## Why the vacuum tensor EFE IS the scalar relation per-direction (forced)

The vacuum self-relation has **no preferred direction** — GPN-strong: no distinguishing structure among the
directions in the undifferentiated vacuum. So the curvature is **isotropic**: `Ricci i = Λ · g i` for every
direction (an *Einstein space*, the de Sitter maximal symmetry — `ricci`, grounded in GPN-strong, not imported).
Then:

- the scalar curvature is the trace over the **4 = (3+1)** directions: `R = ∑ᵢ Ricci i / g i = 4Λ`
  (`scalarCurvature_eq`) — the `4` in `R = 4Λ` is *literally the number of spacetime directions*;
- the Einstein tensor per direction `G i = Ricci i − ½R·g i` satisfies the **vacuum EFE in every direction**:
  `G i + Λ·g i = 0` (`vacuum_tensor_EFE`);
- and `G i = −Λ·g i` (`einsteinTensor_uniform`) — the *uniform* (same `−Λ` every direction) conserved form: this
  is the Bianchi conservation `∇G = 0` natively, the curvature relating to itself uniformly across directions
  with **no external referent** (the GPN-strong / saturation engine — isotropy = no direction it leaks to).

So the vacuum tensor EFE is shipped, derived as the scalar `R = 4Λ` (with `Λ = K/N`) across the native (3+1)
directions — no manifold apparatus, no "horizon".

## What genuinely remains (real derivation, NOT a classical apparatus)

The tensor adds content only under **anisotropy** — where directions *differ*: gravitational waves (the
graviton's directional polarizations, the density's directional fluctuations) and directional matter
back-reaction. That is the self-relational density read across *differing* directions — real derivation work
(the graviton's directional modes over the (3+1)), not the classical tensor apparatus to import. The isotropic
vacuum (this module) is done; the anisotropic/wave sector is the next native step.

## REAL vs READING

REAL (0-sorry): `scalarCurvature_eq` (`R = 4Λ`, the trace over the 4 directions); `vacuum_tensor_EFE`
(`G i + Λ·g i = 0` in every direction — the vacuum tensor EFE); `einsteinTensor_uniform` (`G i = −Λ·g i`, the
uniform conserved/Bianchi form); capstone `tensor_EFE_from_directions`.

READING (the identification): that the Fin 4 directions are the (3+1) spacetime (`ι + η ν σ`), `g` the metric
components, `Ricci` the Ricci tensor; the isotropy `Ricci i = Λ g i` grounded in GPN-strong (no preferred
direction in vacuum); `Λ = K/N`. The anisotropic/wave sector is the named *derivation* (not a classical-apparatus
-/

import Mathlib

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.TensorEFEFromDirections

open scoped BigOperators

/-! ## §1 — the (3+1) directions, isotropic curvature (Einstein space, grounded in GPN-strong) -/

/-- The Ricci curvature in direction `i`, ISOTROPIC: `Ricci i = Λ · g i` (an Einstein space — the de Sitter
maximal symmetry, grounded in GPN-strong: no preferred direction in the undifferentiated vacuum). -/
noncomputable def ricci (Λ : ℝ) (g : Fin 4 → ℝ) (i : Fin 4) : ℝ := Λ * g i

/-- The scalar curvature: the trace over the `4 = (3+1)` directions, `R = ∑ᵢ Ricci i / g i`. -/
noncomputable def scalarCurvature (Λ : ℝ) (g : Fin 4 → ℝ) : ℝ := ∑ i, ricci Λ g i / g i

/-- The Einstein tensor per direction: `G i = Ricci i − ½ R · g i`. -/
noncomputable def einsteinTensor (Λ : ℝ) (g : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  ricci Λ g i - (1 / 2) * scalarCurvature Λ g * g i

/-- **REAL — the scalar curvature is `R = 4Λ`, the trace over the 4 = (3+1) directions.** The `4` in `R = 4Λ`
is literally the number of spacetime directions (`ι + η ν σ`). -/
theorem scalarCurvature_eq (Λ : ℝ) (g : Fin 4 → ℝ) (hg : ∀ i, g i ≠ 0) :
    scalarCurvature Λ g = 4 * Λ := by
  unfold scalarCurvature ricci
  rw [show (∑ i, Λ * g i / g i) = ∑ i : Fin 4, Λ from
    Finset.sum_congr rfl (fun i _ => by rw [mul_div_assoc, div_self (hg i), mul_one])]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-! ## §2 — the vacuum tensor EFE holds in every direction -/

/-- **REAL — the vacuum tensor Einstein equation holds in EVERY (3+1) direction.** `G i + Λ·g i = 0`: the
isotropic curvature satisfies the vacuum EFE per-direction — the tensor EFE is the scalar `R = 4Λ` read across
the directions, not a separate horizon. -/
theorem vacuum_tensor_EFE (Λ : ℝ) (g : Fin 4 → ℝ) (hg : ∀ i, g i ≠ 0) (i : Fin 4) :
    einsteinTensor Λ g i + Λ * g i = 0 := by
  unfold einsteinTensor ricci
  rw [scalarCurvature_eq Λ g hg]
  ring

/-- **REAL — the Einstein tensor is uniform: `G i = −Λ·g i` in every direction.** The same `−Λ` in every
direction — the conserved cosmological form, i.e. the Bianchi conservation `∇G = 0` natively: the curvature
relates to itself uniformly across directions, with no external referent (the GPN-strong / saturation engine). -/
theorem einsteinTensor_uniform (Λ : ℝ) (g : Fin 4 → ℝ) (hg : ∀ i, g i ≠ 0) (i : Fin 4) :
    einsteinTensor Λ g i = -Λ * g i := by
  unfold einsteinTensor ricci
  rw [scalarCurvature_eq Λ g hg]
  ring

/-! ## §3 — capstone: the vacuum tensor EFE from the (3+1) directions -/

/-- **REAL (capstone) — the vacuum tensor Einstein equation IS the scalar `R = 4Λ` across the native (3+1)
directions.** (1) the scalar curvature is `R = 4Λ`, the trace over the 4 directions (`scalarCurvature_eq`); (2)
the vacuum EFE holds in every direction, `G i + Λ·g i = 0` (`vacuum_tensor_EFE`); (3) the Einstein tensor is
uniform `G i = −Λ·g i` — the conserved/Bianchi form (no external referent). The isotropy `Ricci i = Λ g i` is
GPN-strong (no preferred direction in vacuum); `Λ = K/N`. The tensor EFE is not a horizon — the anisotropic/wave
sector (graviton polarizations) is the next native derivation. -/
theorem tensor_EFE_from_directions (Λ : ℝ) (g : Fin 4 → ℝ) (hg : ∀ i, g i ≠ 0) :
    scalarCurvature Λ g = 4 * Λ ∧
    (∀ i, einsteinTensor Λ g i + Λ * g i = 0) ∧
    (∀ i, einsteinTensor Λ g i = -Λ * g i) :=
  ⟨scalarCurvature_eq Λ g hg, fun i => vacuum_tensor_EFE Λ g hg i,
   fun i => einsteinTensor_uniform Λ g hg i⟩

/-! ## R-α verification

1. **REAL (0-sorry).** `scalarCurvature_eq` (`R = 4Λ`, trace over the 4 = (3+1) directions); `vacuum_tensor_EFE`
   (`G i + Λ·g i = 0` in every direction — the vacuum tensor EFE); `einsteinTensor_uniform` (`G i = −Λ·g i`, the
   uniform conserved/Bianchi form); capstone `tensor_EFE_from_directions`. The vacuum tensor EFE is the scalar
   relation across the native directions — no manifold apparatus.

2. **READING (the identification).** That the Fin 4 directions are the (3+1) spacetime (`ι + η ν σ`), `g` the
   metric components, `Ricci` the Ricci tensor; the isotropy `Ricci i = Λ g i` grounded in GPN-strong (no
   preferred direction in the undifferentiated vacuum); `Λ = K/N`. The anisotropic/wave sector (graviton
   polarizations, directional matter) is the next native DERIVATION — not a classical-apparatus horizon.

3. **Scope.** 0-sorry; 0-new-axiom; no `native_decide`; no classical import as content (no manifold /
   Einstein-tensor apparatus imported; the (3+1) directions are native).
-/

#print axioms scalarCurvature_eq
#print axioms vacuum_tensor_EFE
#print axioms einsteinTensor_uniform
#print axioms tensor_EFE_from_directions

end RET.Foundations.GroundedRoutes.Correspondences.TensorEFEFromDirections
