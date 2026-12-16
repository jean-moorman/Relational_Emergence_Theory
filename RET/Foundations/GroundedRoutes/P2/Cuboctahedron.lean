/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.P2.Cuboctahedron

Grounded-geometric-route image of RET P2 (Z/2 forcing / Minimal Binary
Modality), via the Sym(2)-route + cuboctahedron-equilibrium-uniqueness
auxiliary CNM-O leg.

Source: WSG-geom Session 2 §2.1 (audit code `A-WSG-geom.P2.1`),
        WSG-geom Session 3 §3.1 (Lean module skeleton),
        WS13 Session 21 §201 (sub-module decomposition; this is the
        cuboctahedron-leg).

## What this module ships

The Lean-decidable content of WSG-geom's P2 grounded-geom route:

* `card_perm_fin_two` — `|Sym(2)| = 2` by `decide`.
* `perm_fin_two_iso_zmod_two` — `Perm (Fin 2) ≃* Multiplicative (ZMod 2)`
  via the WS12 anchor `RET.Foundations.ZTwo.zmodTwoMulEquivPermFinTwo`.
* `unique_nontrivial_action_fin_two` — any non-trivial group homomorphism
  into `Perm (Fin 2)` is surjective. Together with injectivity, this
  pins the unique non-trivial faithful action on a 2-element set up to
  isomorphism.
* `P2_grounded_geom_lands_at_ZTwo` — convergence claim against the WS12
  `RET.Foundations.ZTwo` anchor: the grounded-geom route's terminal
  group is the same Z/2 anchored at WS12 (CNM-O over-determination).

## What this module does NOT ship

* The **cuboctahedron-equilibrium-uniqueness** theorem (a 1-line
  statement classically; Mathlib4 has no named cuboctahedron content
  per WSG-geom S2.1 inventory). Treated as auxiliary CNM-O leg with
  citation to Coxeter, *Regular Polytopes*, in the docstring; not
  formalised here. The cuboctahedron's structural role at the
  grounded-geom level is documented in `WSG-geom_findings.md` §2.1.

## GR-Image-Discipline

This module is a **grounded-route image** of RET P2 at the
finite-group level, NOT RET P2 itself. The full philosophical content
of P2 is forced via GPN-strong + Minimal Binary Modality at WS1's
philosophical-derivation level. The Z/2 carrier here is the *image*
of that derivation under the Sym(n)-on-n-element-set projection.

## CNM-classification

**CNM-O** (over-determined). Convergent-not-menu per A-WSG-PHIL.1:
this route + WS3 T1 chromatic route + WSG-num modular route all
terminate at Z/2 via structurally-distinct forcing chains. See
`WSG-geom_findings.md` §2.1 for the per-leg breakdown.

## R-α verification (per kernel Part XV §5)

**Imported theorems.** `Mathlib.GroupTheory.SpecificGroups.Cyclic`
(`mulEquivOfPrimeCardEq`), via WS12 `RET.Foundations.ZTwo.zmodTwoMulEquivPermFinTwo`.
**Framework-derived inputs.** The 2-element set is forced by P3
self-relation forcing the minimal distinguishing structure. The
faithful-action requirement is forced by GPN-strong's prohibition
on trivial / non-distinguishing structure being the minimal
non-trivial binary.
**Absence of menu.** No selection between `Sym(n)` for varying n;
no selection between trivial vs non-trivial subgroup; no external
binary template supplied. See `WSG-geom_findings.md` §2.1.
-/

import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import RET.Foundations.ZTwo  -- WS12 anchor

namespace RET.Foundations.GroundedRoutes.P2.Cuboctahedron

open Equiv

/-- The symmetric group on a 2-element set has exactly 2 elements.
[established] — pure `decide` content, no axiomatic content invoked. -/
theorem card_perm_fin_two : Fintype.card (Perm (Fin 2)) = 2 := by decide

/-- The symmetric group on a 2-element set is isomorphic to the
multiplicative form of `ZMod 2`. Inhabits `Nonempty (· ≃* ·)` because
the underlying isomorphism (Mathlib's `mulEquivOfPrimeCardEq`) is
non-computable.

Discharged by the WS12 anchor `RET.Foundations.ZTwo.zmodTwoMulEquivPermFinTwo`
(which is `Multiplicative (ZMod 2) ≃* Perm (Fin 2)`); we take its `symm`
to land at the WSG-geom-side direction. -/
theorem perm_fin_two_iso_zmod_two :
    Nonempty (Perm (Fin 2) ≃* Multiplicative (ZMod 2)) :=
  ⟨RET.Foundations.ZTwo.zmodTwoMulEquivPermFinTwo.symm⟩

/-- **Uniqueness of the non-trivial homomorphism into `Perm (Fin 2)`.**
Any non-trivial group homomorphism into `Perm (Fin 2)` is surjective.

Proof sketch: `Perm (Fin 2)` has exactly two elements (the identity and
the unique non-identity transposition `swap`). Any homomorphism sends
`1` to `1`. If the homomorphism is non-trivial, some `g` is sent to a
non-identity element — which must be `swap` since that is the only
non-identity element. So the image contains both `1` and `swap`,
hence is all of `Perm (Fin 2)`. -/
theorem unique_nontrivial_action_fin_two
    {G : Type*} [Group G] (φ : G →* Perm (Fin 2))
    (hnt : φ ≠ 1) : Function.Surjective φ := by
  -- Translate "non-trivial homomorphism" to "exists g with φ g ≠ 1".
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ 1 := by
    by_contra! hall
    apply hnt
    exact MonoidHom.ext fun g => (hall g).trans (MonoidHom.one_apply g).symm
  -- |Perm (Fin 2)| = 2, so any non-identity element has exactly one
  -- value: the unique non-identity element. Hence both elements of
  -- Perm (Fin 2) are reached: 1 by `g = 1`, the other by our `g`.
  intro x
  by_cases hx : x = 1
  · exact ⟨1, by simp [hx]⟩
  · refine ⟨g, ?_⟩
    -- In a 2-element group everything ≠ 1 is equal.
    have key : ∀ a b : Perm (Fin 2), a ≠ 1 → b ≠ 1 → a = b := by
      decide
    exact key _ _ hg hx

/-- **Convergence statement (CNM-O).** The grounded-geom route's terminal
group `Perm (Fin 2)` is the same Z/2 anchored at WS12
`RET.Foundations.ZTwo`. Restated against WS12's preferred carrier
`Multiplicative (ZMod 2)` — there is a `MulEquiv` between the
grounded-geom carrier and the WS12 anchor's carrier.

Status: [established at clause-level via `RET.Foundations.ZTwo`]. -/
theorem P2_grounded_geom_lands_at_ZTwo :
    Nonempty (Perm (Fin 2) ≃* Multiplicative (ZMod 2)) :=
  perm_fin_two_iso_zmod_two

end RET.Foundations.GroundedRoutes.P2.Cuboctahedron
