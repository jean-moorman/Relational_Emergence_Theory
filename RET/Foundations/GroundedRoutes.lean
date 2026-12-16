/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes

Top-level aggregator for the WSG (Grounded-Mathematics Re-Derivation)
program's Lean modules. Lead-verifier workstream: WS13.

Per WSG's framing: RET first principles are derivation TARGETS;
grounded math is SOURCE.

## What this module ships (core grounded-route theorems)

* `P3.selfRelation_grounded` — every object of every category admits
  a self-relation via its identity morphism.
* `P2.minimalBinary_realized_as_MultZModTwo` — `Multiplicative (ZMod 2)`
  realises the minimal binary modality (constructive existence form).
* `P2.groupOfOrderTwo_isMultZModTwo` — companion uniqueness statement,
  discharged via `mulEquivOfPrimeCardEq`. **0 sorry.**
* `P4.identityTrinary` + `P4.trinary_categorical_grounded_α` —
  α-route of P4's multi-route ensemble.

## Companion sub-modules (separate files)

* `RET.Foundations.GroundedRoutes.P2.Cuboctahedron`
* `RET.Foundations.GroundedRoutes.P3.LoopGraph`
* `RET.Foundations.GroundedRoutes.P3.OneSkeletonS1`
* `RET.Foundations.GroundedRoutes.P4.PolyhedronGroupCardinalities`
* `RET.Foundations.GroundedRoutes.OneCat.*` (per WS2 §LLLLL)

## Disciplines

* **A-DIRLOCK.1 — Grounded-Routes Directionality Lock** (WS1 Session 17
  + Session 18 amendment; coord 2026-05-16). An anti-dissolution
  principle in the program's family alongside Principle XI
  (No-Privileged-Selection) and Principle 8 (Irregularity-as-Structural),
  specifically guarding against substrate-substitution drift internal
  to the program. Six clauses (D1)–(D6) lock the directionality of
  derivational authority for the WSG pivot:

  - (D1) RET first principles are derivation TARGETS; grounded math is
    SOURCE. Direction is fixed; never reversed.
  - (D2) The (∞,1)-topos forcing under GPN-strong (Research Guide Part II)
    is unrevised by grounded-route success. Lean lake-build clean does
    not retroactively select the framework class.
  - (D3) **Reporting discipline:** Lean-verified content in
    `RET.Foundations.GroundedRoutes.*` is the *grounded-route image* of
    the target principle P_n, NOT P_n itself. P_n is forced under
    GPN-strong at the philosophical-foundational layer; the Lean theorem
    is its image under the grounded-route mechanization. R-α verification
    subsections must explicitly note this distinction.
  - (D4) Convergence claims are permitted only via Research Guide Part III
    over-determination pattern + Principle XI convergent-not-menu, and
    must identify the target's forcing content explicitly.
  - (D5) Substrate-substitution — replacing the philosophical-derivation-
    level forcing with the grounded-route mechanization as the program's
    derivational ground — is forbidden. ("Lean has therefore verified
    GPN-strong" is the canonical forbidden form.)
  - (D6) Status-grade vocabulary: `[GR-Image: ...]` tags
    distinguish grounded-route-image Lean content from philosophical-
    derivation-level claims; conflation = Principle 7 drift pattern.

  A-DIRLOCK.1 supersedes the prior WS13 §97.B drift-watch and the
  Session 10 WS13-internal `GR-Image-Discipline-WS13` audit code; the
  WS1-side canonical name A-DIRLOCK.1 is binding. (Renamed from A088
  per WS1 Session 17 amendment to avoid the WS2-owned A088 audit code;
  substantive content unchanged.)

  **Closed-system framing — `candidate-closed-pending-exhaustiveness-proof`
  per `A-DIRLOCK.1-CLOSED-SYSTEM-FRAMING` (WS1 Session 22; coord
  2026-05-16; downgraded from prior implicit `candidate-derivation
  structural-shape` floor on WS15 Session 18 SPECIFICATION).** The
  *individual-instrument floor* of A-DIRLOCK.1 (D1)–(D6) and its
  ratification stack are *unchanged* — A-DIRLOCK.1 stands as ratified
  anti-dissolution instrument at its own floor (WS15 Session 17
  promotion-support; WS13 Session 48 (D3) AFFIRMATIVE; WSG Session 19
  AFFIRMATIVE; WS4 Session 18 partial-AFFIRMATIVE). What is downgraded
  is the *exhaustiveness* claim that {Principle XI, Principle 8,
  A-DIRLOCK.1} is closed over the anti-dissolution-pattern space. Two
  candidate fourth patterns survive a preliminary screen per WS15 §S18:
  *structural-pattern-borrowing* (may fold under broad (D5) reading) and
  *composition-pattern* (harder closure-target). The five-step
  derivation specified at WS15 §S18.5 is jointly WS1+WS15 active.
  Module-doc / R-α subsection citations of "third anti-dissolution
  principle" in this module are read at the downgraded
  closed-system-framing floor; the *individual-instrument* floor for
  A-DIRLOCK.1 (D1)–(D6) is unaffected.

* **CNM-Discipline** (WS1 Session 17; coord 2026-05-16): every multi-route
  closure is CNM-C (forced-convergence-by-target; strong Principle-XI-clean)
  / CNM-O (over-determined evidence at Research Guide Part III pattern;
  permitted but does not advance philosophical-derivation floor of the
  target past `[candidate-derivation under R-α]`) / CNM-M=forbidden
  (menu-of-equivalent-routes-admitting-selection violates Principle XI).
  P2 is CNM-O (WSG-geom S2 §2.1); P4-α is CNM-pending
  (Q-WS1-WSG.CNM-P4.1).

## R-α verification subsections (per-theorem)

Each theorem below is a *grounded-route image* of the named target
principle per A-DIRLOCK.1 (D3). The target principle itself is forced
under GPN-strong at the philosophical-foundational layer (WS1).

* `P3.selfRelation_grounded`:
  - Imported theorem: `CategoryTheory.Category.id` (Mathlib core).
  - Framework-derived inputs: RET Q3 (Necessity of Self-Relation) under
    GPN-strong; minimal category-theoretic posterior-Nothing structure.
  - Absence of menu / observer / parameter: identity morphism uniquely
    determined by `CategoryStruct.id`.
  - A-DIRLOCK.1 (D3): GR-Image of Q3, not Q3 itself; the Lean-trivial
    proof `⟨𝟙 X⟩` is a *realizability* fact about categories, not a
    forcing fact about Nothing. WS1 max-vigilance drift-watch
    (Session 17 P3 verdict) acknowledged.

* `P2.minimalBinary_realized_as_MultZModTwo` and
  `P2.groupOfOrderTwo_isMultZModTwo`:
  - Imported theorems: `mulEquivOfPrimeCardEq` (Mathlib),
    `RET.Foundations.ZTwo.card_multiplicative_zmod_two` (WS12).
  - Framework-derived inputs: RET Move 5 (Minimal Binary Modality;
    reinforcing vs non-reinforcing modes distinguished by self-relation).
  - Absence of menu: classification of order-2 groups gives unique
    answer (`MulEquiv` to `Multiplicative (ZMod 2)`).
  - A-DIRLOCK.1 (D3): GR-Image of Move 5, not Move 5 itself; convergence
    with WS3 T1 stable-homotopy / Hopf-invariant route is CNM-O
    (over-determined evidence per Research Guide Part III; WSG-geom S2
    §2.1), NOT CNM-C and NOT CNM-M. Different layers, not interchangeable
    substrates.

* `P4.identityTrinary` and `P4.trinary_categorical_grounded_α`:
  - Imported: `CategoryTheory.Bicategory.Basic` (Mathlib).
  - Framework-derived inputs: bridge-trinary structure (Kernel Part V);
    `(X, 𝟙 X, 𝟙 (𝟙 X))` instantiates (object, morphism, 2-cell) shape.
  - Absence of menu: identity morphism + identity 2-cell unique by
    bicategory structure.
  - A-DIRLOCK.1 (D3): GR-Image of the bridge-trinary shape, NOT a
    derivation of why the bridge trinary exists at all. CNM-classification
    pending Q-WS1-WSG.CNM-P4.1; until WSG classifies, multi-route
    convergence does NOT advance philosophical-derivation floor of P4
    past `[candidate-derivation under R-α]` per CNM-Discipline.

NOTE on `ZMod 2`: it carries an additive group structure, not a
multiplicative one of the form `Group (ZMod 2)`. We work with
`Multiplicative (ZMod 2)`. Same convention as `RET.Foundations.ZTwo`.
-/

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Bicategory.Basic
import RET.Foundations.ZTwo

namespace RET.Foundations.GroundedRoutes

open CategoryTheory

/-! ## P3 — Self-Relation (grounded route, 0 sorry)

    A-DIRLOCK.1 (D3): GR-Image of RET Q3 (Necessity of Self-Relation),
    not Q3 itself. -/
namespace P3

/-- GR-Image of RET Q3 (per A-DIRLOCK.1 (D3); WS1 coord 2026-05-16):
every object of every category admits a self-relation via its identity
morphism. NOT a derivation that self-relation is forced under GPN-strong;
that forcing lives at the philosophical-foundational layer (WS1). -/
theorem selfRelation_grounded {C : Type*} [Category C] (X : C) :
    Nonempty (X ⟶ X) := ⟨𝟙 X⟩

end P3

/-! ## P2 — Z/2 forcing (grounded route, 0 sorry)

    A-DIRLOCK.1 (D3): GR-Image of RET Move 5 (Minimal Binary Modality),
    not Move 5 itself. -/
namespace P2

/-- Core P2 (GR-Image per A-DIRLOCK.1 (D3); WS1 coord 2026-05-16):
`Multiplicative (ZMod 2)` realises the minimal binary modality.
0 sorry. -/
theorem minimalBinary_realized_as_MultZModTwo :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G), Fintype.card G = 2 :=
  ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, rfl⟩

/-- Companion uniqueness (GR-Image per A-DIRLOCK.1 (D3)): any finite
group of order 2 is `MulEquiv` to `Multiplicative (ZMod 2)`. Discharged
via `mulEquivOfPrimeCardEq`. **0 sorry.** -/
noncomputable def groupOfOrderTwo_mulEquiv_MultZModTwo
    (G : Type*) [Group G] [Fintype G] (h : Fintype.card G = 2) :
    G ≃* Multiplicative (ZMod 2) :=
  let hG : Nat.card G = 2 := by
    rw [Nat.card_eq_fintype_card]; exact h
  let hZ : Nat.card (Multiplicative (ZMod 2)) = 2 :=
    RET.Foundations.ZTwo.card_multiplicative_zmod_two
  mulEquivOfPrimeCardEq (p := 2) hG hZ

/-- Existence form of the companion uniqueness statement. -/
theorem groupOfOrderTwo_isMultZModTwo
    (G : Type*) [Group G] [Fintype G] (h : Fintype.card G = 2) :
    Nonempty (G ≃* Multiplicative (ZMod 2)) :=
  ⟨groupOfOrderTwo_mulEquiv_MultZModTwo G h⟩

end P2

/-! ## P4 — Three trinaries (grounded multi-route, α leg, 0 sorry)

    A-DIRLOCK.1 (D3): GR-Image of bridge-trinary shape, NOT a derivation
    of why the bridge trinary exists at all. CNM-classification pending. -/
namespace P4

/-- α route (GR-Image per A-DIRLOCK.1 (D3)): the identity-tower trinary
at every object of every bicategory: `(X, 𝟙 X, 𝟙 (𝟙 X))`. -/
def identityTrinary {B : Type*} [Bicategory B] (X : B) :
    Σ (X : B), Σ (f : X ⟶ X), f ⟶ f :=
  ⟨X, 𝟙 X, 𝟙 (𝟙 X)⟩

/-- α-route convergence theorem: every bicategory carries a
non-empty identity-tower trinary. CNM-classification (CNM-C vs CNM-O)
pending Q-WS1-WSG.CNM-P4.1 per CNM-Discipline. -/
theorem trinary_categorical_grounded_α
    {B : Type*} [Bicategory B] (X : B) :
    Nonempty (Σ (X : B), Σ (f : X ⟶ X), f ⟶ f) :=
  ⟨identityTrinary X⟩

end P4

end RET.Foundations.GroundedRoutes
