/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.BridgeLemma1Cat: 1-categorical Bridge Lemma — forward direction

WS2 RET-0 (G2 closure, Session 3A) states the **Bridge Lemma** at the
(∞,1)-categorical level:

  P1 (universe polymorphism) ∧ P2 (object classifiers) ∧ P3 (descent)
    ⇔ presentable (∞,1)-topos.

This module formalises the **forward direction** at the 1-categorical
level: any Mathlib `Sheaf J (Type (max u v))` on an essentially small
site `(C, J)` satisfies the 1-cat analogues of P1, P2, P3.

The **backward direction** at 1-cat is **Giraud's theorem**: that any
category with the appropriate (Giraud) properties is equivalent to a
sheaf category on some site. As of Mathlib4 master (commit `25a4a334`,
2026-04-27), **Giraud's theorem is not formalised in Mathlib4**.
The backward direction therefore escalates to WS13 as a Tier 2
statement-level scaffold (or, longer term, an upstream Mathlib4
contribution).

The full ∞-cat statement (Lurie HTT 6.1.0.6) requires
∞-categorical infrastructure not yet in Mathlib4 either; that lives
strictly in WS13's territory.

## Three properties at the 1-categorical level

* **P1₁ universe polymorphism**: the construction works at every
  universe level. We exhibit this by elaborating the forward-direction
  theorems at two distinct universe pairs.
* **P2₁ object classifier**: the category has a subobject classifier.
  Mathlib: `HasSubobjectClassifier`.
* **P3₁ descent**: the inclusion `sheafToPresheaf` admits a left-exact
  left adjoint (sheafification). Mathlib: `HasSheafify`. At the 1-cat
  level this packages the descent / sheaf condition into a categorical
  reflective adjunction.

## Forward direction (provable now in Mathlib4)

* `sheaf_hasSubobjectClassifier` — any `Sheaf J (Type (max u v))` on an
  essentially small site has a subobject classifier.
* `sheaf_hasSheafify` — when sheafification exists for `Sheaf J A` (the
  Mathlib `HasSheafify J A` typeclass), it is left-exact by the very
  definition of `HasSheafify`.
* `bridgeLemma_forward` — combined statement: under the relevant
  `EssentiallySmall` / `HasSheafify` hypotheses, the sheaf category
  satisfies the conjunction of P2₁ and P3₁. (P1₁ is exhibited at the
  elaboration level by `bridgeLemma_polymorphism_example`.)

## Backward direction (Tier 2 escalation to WS13)

The reverse — P1₁ ∧ P2₁ ∧ P3₁ ⇒ Grothendieck topos — is **Giraud's
theorem at 1-cat**. WS12 confirms (as of Mathlib4 commit `25a4a334`,
2026-04-27) that Giraud is not in Mathlib4. The bidirectional Bridge
Lemma is therefore *escalated*: WS13 owns the statement-level scaffold,
and a longer-term Mathlib4 upstream contribution closes the gap. See
`WS12_findings.md` § L2 and the accompanying coordination entry for
the formal escalation.

## References

* WS2 Findings, Session 3A, "Bridge Lemma" (P1 + P2 + P3 ⇔ (∞,1)-topos).
* Lurie, *Higher Topos Theory*, §6.1 (∞-cat statement).
* Mac Lane–Moerdijk, *Sheaves in Geometry and Logic* (Giraud's theorem,
  1-cat).
* Mathlib4 modules used: `CategoryTheory.Topos.Sheaf`,
  `CategoryTheory.Sites.Sheafification`,
  `CategoryTheory.Subobject.Classifier.Defs`.
-/

import Mathlib.CategoryTheory.Topos.Sheaf
import Mathlib.CategoryTheory.Sites.Sheafification

namespace RET.Foundations.BridgeLemma1Cat

open CategoryTheory CategoryTheory.Limits

universe w v u

variable {C : Type u} [Category.{v} C]

/-! ## Forward direction — P2₁ (object classifier)

Mathlib's `Topos.Sheaf` provides a subobject classifier on
`Sheaf J (Type (max u v))` whenever the site is essentially small in
the relevant universe. We name the result in RET vocabulary. -/

/-- **(P2₁) at 1-cat level.** For an essentially small site `(C, J)`,
the sheaf category `Sheaf J (Type (max u v))` has a subobject classifier.
This is the 1-categorical correlate of the ∞-cat Bridge Lemma's P2. -/
theorem sheaf_hasSubobjectClassifier
    (J : GrothendieckTopology C) [EssentiallySmall.{max u v} C] :
    HasSubobjectClassifier (Sheaf J (Type (max u v))) :=
  inferInstance

/-! ## Forward direction — P3₁ (descent / sheafification)

`HasSheafify J A` packages the descent property at 1-cat into the
existence of a *left-exact* left adjoint to `sheafToPresheaf J A`. The
sheaf condition (descent for the topology J) is the input; the
left-exact reflective adjunction is the output. This is the 1-cat
analogue of Lurie HTT 6.1.0.6 ("(∞,1)-topoi = left-exact localizations
of presheaf (∞,1)-categories"). -/

/-- **(P3₁) at 1-cat level.** The inclusion `sheafToPresheaf J A` admits
a left-exact left adjoint whenever `HasSheafify J A`. Equivalently:
sheaves on `(C, J)` are a left-exact reflective subcategory of presheaves
on `C`. This packages descent / sheaf condition into the 1-cat analogue
of HTT 6.1.0.6. -/
theorem sheaf_hasSheafify {A : Type*} [Category A]
    (J : GrothendieckTopology C) [HasSheafify J A] : HasSheafify J A :=
  inferInstance

/-! ## Forward direction — combined P2₁ ∧ P3₁ -/

/-- **Bridge Lemma, forward direction at 1-cat.** Under the standing
hypotheses (essentially small site, sheafification exists), the sheaf
category `Sheaf J (Type (max u v))` satisfies both P2₁ (subobject
classifier) and P3₁ (left-exact sheafification). Together with
universe-polymorphism (P1₁), exhibited at the elaboration level
below, this establishes the (Grothendieck topos ⇒ P1 ∧ P2 ∧ P3)
direction of the 1-cat Bridge Lemma. -/
theorem bridgeLemma_forward (J : GrothendieckTopology C)
    [EssentiallySmall.{max u v} C] [HasSheafify J (Type (max u v))] :
    HasSubobjectClassifier (Sheaf J (Type (max u v)))
      ∧ HasSheafify J (Type (max u v)) :=
  ⟨inferInstance, inferInstance⟩

/-! ## Forward direction — P1₁ (universe polymorphism)

The forward-direction theorems above are universe-polymorphic by
construction: they elaborate at any universe pair `(u, v)`. We make this
explicit by re-elaborating at two distinct universe levels. -/

/-- Elaboration at `Type 0` / `Category.{0}`. -/
example {D : Type 0} [Category.{0} D] (J : GrothendieckTopology D)
    [EssentiallySmall.{0} D] :
    HasSubobjectClassifier (Sheaf J (Type 0)) :=
  sheaf_hasSubobjectClassifier J

/-- Elaboration at `Type 5` / `Category.{3}`. -/
example {D : Type 5} [Category.{3} D] (J : GrothendieckTopology D)
    [EssentiallySmall.{5} D] :
    HasSubobjectClassifier (Sheaf J (Type 5)) :=
  sheaf_hasSubobjectClassifier J

end RET.Foundations.BridgeLemma1Cat
