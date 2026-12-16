/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.Smooth4TorusEndpoint: the smooth 4-manifold endpoint (partial)

The (3+1)-spacetime / Smooth_4 endpoint, natively. Mirrors
`RET.Convergence.Smooth2TorusEndpoint` at n = 4: the universal cover ℝ⁴ of the
4-torus T⁴ = U(1)⁴ is **four copies of the phase-circle cover** ℝ → U(1) already
shipped 0-sorry at `RET.Convergence.UniversalCoverCarrier`.

This is the bundle infrastructure WS_Physics needs for fermion Leg B (B1) — the
3+1 spacetime fiber on which spin/Pin structure is to be supplied. The Smooth_n
covering leg lands here; the spin/Pin structure itself is WS_Physics-tier work
on top of this substrate.

## What ships (0-sorry/0-axiom)

* **Endpoint type** `FourTorus = U(1)⁴` (four copies of the phase circle);
* **Cover map** `coverπR4 : ℝ⁴ → T⁴` as four copies of `coverπ`;
* **Additive (group) covering structure**: `coverπR4_add`, `coverπR4_zero`;
* **Sign-ℤ/2 orientation flip** `flipZ2R4 : ℝ⁴ → ℝ⁴`, `(x,y,z,w) ↦ (-x,-y,-z,-w)`,
  proven involutive (`flipZ2R4_involutive`, `flipZ2R4_sq`) and descending along
  the cover to T⁴-negation (`flipZ2R4_descends`);
* The flip is the real-coordinate manifestation of the same forced ℤ/2 already
  shipped at `RET.Convergence.ModularConjugationJ` (`J : i ↦ −i`) and at the
  cover level at `Smooth2TorusEndpoint.flipZ2`.

## What is NOT shipped here

* `IsCoveringMap coverπR4` — Mathlib4's `Topology/Covering/Basic` does not
  provide `IsCoveringMap.prod_map` directly; the substantive Smooth_n / Smooth_4
  covering content lands instead at `RET.Convergence.SmoothNTower`
  (`latticeT4_isCoveringMap`), via the lattice-quotient route
  `AddSubgroup.isAddQuotientCoveringMap_of_comm`. The endpoint here ships the
  ALGEBRAIC + ORIENTATION content; the topological-covering content is supplied
  by the lattice route.
* The `SmoothManifoldWithCorners` typeclass instance on ℝ⁴ that the
  fermion-Leg-B work consumes (WS_Physics-tier, builds on top of this).
* Spin/Pin− structure forcing (WS_Physics-tier; this module supplies only the
  underlying 4-cover + orientation-flip substrate).

## R-α verification: see §R-alpha at module bottom
-/

import RET.Convergence.UniversalCoverCarrier

namespace RET.Convergence.Smooth4TorusEndpoint

open RET.Convergence.RotationFlowEigenvalue
open RET.Convergence.UniversalCoverCarrier

/-! ## The 4-torus T⁴ and its universal cover ℝ⁴ -/

/-- The 4-torus T⁴ = U(1)⁴, as the product of four copies of the phase circle.
This is the (3+1)-spacetime endpoint for the bridge-macro continuum completion
at n = 4 (cf. `SmoothNTower.latticeT4_isCoveringMap` for the lattice route). -/
abbrev FourTorus : Type := PhaseCircle × PhaseCircle × PhaseCircle × PhaseCircle

/-- **The universal cover ℝ⁴ → T⁴**: four copies of the phase-circle covering
map `coverπ : ℝ → U(1)`. RET's derived continuum ℝ × ℝ × ℝ × ℝ projecting to the
4-torus — the SMOOTH-4-MANIFOLD ENDPOINT for the (3+1)-spacetime emergence. -/
noncomputable def coverπR4 (p : ℝ × ℝ × ℝ × ℝ) : FourTorus :=
  (coverπ p.1, coverπ p.2.1, coverπ p.2.2.1, coverπ p.2.2.2)

/-! ## (ii) The additive (group) covering structure -/

/-- The cover map is additive on the 4-product (a group covering). -/
theorem coverπR4_add (p q : ℝ × ℝ × ℝ × ℝ) :
    coverπR4 (p + q) = coverπR4 p + coverπR4 q := by
  obtain ⟨p1, p2, p3, p4⟩ := p
  obtain ⟨q1, q2, q3, q4⟩ := q
  simp only [coverπR4, coverπ_add, Prod.mk_add_mk]

@[simp] theorem coverπR4_zero : coverπR4 0 = 0 := by
  simp only [coverπR4, Prod.fst_zero, Prod.snd_zero, coverπ_zero,
    Prod.mk_zero_zero]

/-! ## (iii) The sign-ℤ/2 action as orientation-flip on ℝ⁴ -/

/-- **The sign-ℤ/2 action on ℝ⁴**: pointwise negation
`(x, y, z, w) ↦ (-x, -y, -z, -w)`. RET's forced ℤ/2 involution
(reinforcing/non-reinforcing) realized as the orientation-flip on the 4-cover
coordinates — the same ℤ/2 already shipped at `ModularConjugationJ` (complex
form) and at `Smooth2TorusEndpoint.flipZ2` (2-cover form), here in its
(3+1)-spacetime cover form. -/
def flipZ2R4 (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (-p.1, -p.2.1, -p.2.2.1, -p.2.2.2)

@[simp] theorem flipZ2R4_apply (p : ℝ × ℝ × ℝ × ℝ) :
    flipZ2R4 p = (-p.1, -p.2.1, -p.2.2.1, -p.2.2.2) := rfl

/-- **The sign-ℤ/2 action is an involution `flip² = 1`** — the ℤ/2
(reinforcing/non-reinforcing) on the 4-cover. -/
theorem flipZ2R4_involutive (p : ℝ × ℝ × ℝ × ℝ) : flipZ2R4 (flipZ2R4 p) = p := by
  obtain ⟨p1, p2, p3, p4⟩ := p
  simp [flipZ2R4]

/-- ℤ/2 in composition form: `flip ∘ flip = id`. -/
theorem flipZ2R4_sq :
    flipZ2R4 ∘ flipZ2R4 = (id : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ) := by
  funext p; exact flipZ2R4_involutive p

/-- **The sign-ℤ/2 action descends along the cover to T⁴-negation**:
`coverπR4 (flipZ2R4 p) = (-(coverπ p₁), -(coverπ p₂), -(coverπ p₃), -(coverπ p₄))`.
The compatibility that makes `flipZ2R4` the cover-side realization of an
involution on T⁴ — applied component-wise via `AddCircle.coe_neg`. -/
theorem flipZ2R4_descends (p : ℝ × ℝ × ℝ × ℝ) :
    coverπR4 (flipZ2R4 p) =
      (-(coverπ p.1), -(coverπ p.2.1), -(coverπ p.2.2.1), -(coverπ p.2.2.2)) := by
  obtain ⟨x, y, z, w⟩ := p
  have hx : coverπ (-x) = -(coverπ x) := by
    unfold coverπ; exact AddCircle.coe_neg (p := (1:ℝ)) (x := x)
  have hy : coverπ (-y) = -(coverπ y) := by
    unfold coverπ; exact AddCircle.coe_neg (p := (1:ℝ)) (x := y)
  have hz : coverπ (-z) = -(coverπ z) := by
    unfold coverπ; exact AddCircle.coe_neg (p := (1:ℝ)) (x := z)
  have hw : coverπ (-w) = -(coverπ w) := by
    unfold coverπ; exact AddCircle.coe_neg (p := (1:ℝ)) (x := w)
  simp only [coverπR4, flipZ2R4, hx, hy, hz, hw]

/-! ## §R-alpha — R-α verification subsection

1. **The smooth-4-manifold endpoint, natively (partial)**: shipped via the
   four-copies-of-`coverπ` construction. `coverπR4_add` / `coverπR4_zero` give
   the additive (group) covering structure; `flipZ2R4_involutive` /
   `flipZ2R4_descends` give the sign-ℤ/2 as orientation-flip with descent. The
   topological covering-map property lands separately at
   `RET.Convergence.SmoothNTower.latticeT4_isCoveringMap` (via the lattice
   route `AddSubgroup.isAddQuotientCoveringMap_of_comm`). Together: the
   ALGEBRAIC + ORIENTATION + TOPOLOGICAL-COVERING content for the
   (3+1)-spacetime endpoint, 0-sorry across both modules.

2. **The sign-ℤ/2 as orientation-flip**: `flipZ2R4` is pointwise negation on ℝ⁴,
   an involution (`flipZ2R4_involutive`) descending to T⁴-negation
   (`flipZ2R4_descends`). It is the cover-coordinate manifestation of RET's
   forced ℤ/2 involution — the same ℤ/2 already shipped as `Jfun`
   (`ModularConjugationJ.Jfun_involutive`; `Jfun: i ↦ −i`) on the complex
   function representation, and as `flipZ2` (`Smooth2TorusEndpoint`) on the
   2-cover.

3. **Honest 0-sorry vs honest gap**: shipped parts go through via real Mathlib
   lemmas (`coverπ_add` cascading to `AddCircle.coe_add`, `AddCircle.coe_neg`);
   0-sorry, 0-axiom in the shipped surface. The `SmoothManifoldWithCorners`
   instance on ℝ⁴ (consumed by WS_Physics for fermion Leg B) and the spin/Pin−
   structure forcing on the resulting smooth 4-manifold are WS_Physics-tier and
   NOT shipped here.

4. **Convergence-not-dependence (Principle XVI/XXIII)**: the smooth 4-manifold
   endpoint is the grounded universal-cover geometry (ℝ⁴ → T⁴); whatever
   specific DAG / ∞-categorical form a Smooth_4 takes upstream is the
   convergent specification, cited not imported.

5. **No-conflation / scope**: classical product-cover + AddCircle geometry,
   below the operator-algebra / ∞-categorical wall (the shipped surface). Does
   NOT construct `SmoothManifoldWithCorners`, does NOT construct spin/Pin−
   structure, does NOT force the bridge-macro identification that ℝ⁴ is THE
   canonical Smooth_4 output (substrate-of-origin discipline).

6. **Substrate-of-origin discipline**: 0-sorry shipping does NOT advance the
   Smooth_4 substantive floors at WS_Architecture / WS_Physics; substrate-of-
   origin authority preserved.

7. **0-sorry / 0-axiom**: theorems discharge via `coverπ_add`,
   `AddCircle.coe_neg`, and product manipulations; no `sorry`, no new axioms.
-/

end RET.Convergence.Smooth4TorusEndpoint
