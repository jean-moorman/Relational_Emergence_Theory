/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.UniversePolymorphism: universe-lifting transfer at the 1-categorical level

WS2 RET-0 (universe-polymorphic form, Session 2 G4) requires that for the
cumulative tower of Grothendieck universes `𝒰₀ ∈ 𝒰₁ ∈ 𝒰₂ ∈ …`, the
relevant initial-object and unique-arrow constructions transfer canonically
under universe enlargement: the inclusion `𝓢ₙ ↪ 𝓢ₙ₊₁` preserves `∅`, `*`,
and the Nothing-arrow.

This module formalises the 1-categorical correlate. Native to Lean's
universe system: the `ULift` of a category — equipped with Mathlib's
`uliftCategory` instance (made local because Mathlib registers it as a
`def` to avoid a preorder diamond) — preserves and reflects initial
objects and terminal objects. The Nothing-arrow then transfers
*automatically*: applying `RET.Foundations.InitialTerminal.nothingArrow`
to the lifted predicates produces the morphism in the lifted category;
its underlying data is definitionally the same as the unlifted
Nothing-arrow because `uliftCategory` defines
`Hom (ULift.up X) (ULift.up Y) := X ⟶ Y` literally.

Two distinct senses of "universe polymorphism" are exhibited:

1. **Definitional polymorphism.** The L5 declarations are stated with
   universe variables `u v` for `C : Type u`, `Category.{v} C`, and so
   are usable at any universe — Lean handles this for free. We make this
   visible by instantiating `nothingArrow_unique` at two different
   universe pairs.

2. **Lifting transfer.** Given a category `C : Type u` with chosen
   `(bot, top)`, the lifted category `ULift.{u₂} C : Type (max u u₂)`
   has its own `(ULift.up bot, ULift.up top)`, both initial / terminal,
   and the Nothing-arrow construction applies in the lifted category
   without further work.

The full ∞-categorical universe-polymorphic statement (`𝕊_n` is
universe-independent; `π_kˢ(𝕊_n) = π_kˢ(𝕊_{n+1})`) requires
infrastructure not yet in Mathlib4 (stabilisation, `Sp`); that goes to WS13.

## References

* WS2 Findings, Session 2, Resolution of G4 (universe-polymorphic RET-0).
* `00_RESEARCH_GUIDE.md` Part I (**GPN-strong**, foundational principle
  introduced 2026-04-27): *"Nothing is prior to every distinguishing
  structure. There is no structure — spatial, temporal, modal,
  conceptual — relative to which Nothing is positioned."*
  Universe polymorphism is now a named specialization of GPN-strong:
  the small/large distinction is itself a distinguishing structure
  Nothing is prior to, and so the formal correlate must transfer
  under universe enlargement.
* `00_RESEARCH_GUIDE.md` Part II (legacy citation; "Universe polymorphism
  is forced…"). Subsumed under GPN-strong since 2026-04-27.
* `RET.Foundations.InitialTerminal` (the L5 Nothing-arrow this module lifts).
-/

import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import RET.Foundations.InitialTerminal

namespace RET.Foundations.UniversePolymorphism

open CategoryTheory CategoryTheory.Limits

-- The category structure on `ULift C` is intentionally not a global
-- Mathlib instance (would create a diamond on preorders); enable it
-- locally for this module.
attribute [local instance] CategoryTheory.uliftCategory

universe v u u₂

variable {C : Type u} [Category.{v} C]

/-! ## Definitional polymorphism

The L5 statements are universe-polymorphic by construction. The two
`example`s below specialise `nothingArrow_unique` at different universe
pairs; both elaborate, witnessing polymorphism at the elaboration level. -/

example {C : Type 0} [Category.{0} C] {bot top : C}
    (hbot : IsInitial bot) (htop : IsTerminal top) (f : bot ⟶ top) :
    f = RET.Foundations.InitialTerminal.nothingArrow hbot htop :=
  RET.Foundations.InitialTerminal.nothingArrow_unique hbot htop f

example {D : Type 5} [Category.{3} D] {bot top : D}
    (hbot : IsInitial bot) (htop : IsTerminal top) (f : bot ⟶ top) :
    f = RET.Foundations.InitialTerminal.nothingArrow hbot htop :=
  RET.Foundations.InitialTerminal.nothingArrow_unique hbot htop f

/-! ## Lifting transfer

`uliftCategory` defines `Hom X Y := X.down ⟶ Y.down` definitionally, so
a morphism `ULift.up bot ⟶ Y` in the lifted category *is* a morphism
`bot ⟶ Y.down` in `C`. Initiality of the lifted object is then immediate
from initiality of the original — and dually for terminality. -/

/-- An initial object lifts: if `bot : C` is initial, then
`ULift.up bot : ULift.{u₂} C` is initial. -/
noncomputable def isInitial_ulift {bot : C} (h : IsInitial bot) :
    IsInitial (ULift.up.{u₂} bot : ULift.{u₂} C) :=
  IsInitial.ofUniqueHom (fun Y => h.to Y.down) (fun _ m => h.hom_ext m _)

/-- Dually: a terminal object lifts. -/
noncomputable def isTerminal_ulift {top : C} (h : IsTerminal top) :
    IsTerminal (ULift.up.{u₂} top : ULift.{u₂} C) :=
  IsTerminal.ofUniqueHom (fun Y => h.from Y.down) (fun _ m => h.hom_ext m _)

/-! ## Reflection

The morphism-set identification works in both directions: a morphism
`ULift.up bot ⟶ ULift.up Y` *is* a morphism `bot ⟶ Y`, so initiality of
the lifted object reflects to initiality of the original. -/

/-- Initial objects are reflected by the lift. -/
noncomputable def isInitial_of_ulift {bot : C}
    (h : IsInitial (ULift.up.{u₂} bot : ULift.{u₂} C)) : IsInitial bot :=
  IsInitial.ofUniqueHom (fun Y => h.to (ULift.up Y)) (fun _ m => h.hom_ext m _)

/-- Terminal objects are reflected by the lift. -/
noncomputable def isTerminal_of_ulift {top : C}
    (h : IsTerminal (ULift.up.{u₂} top : ULift.{u₂} C)) : IsTerminal top :=
  IsTerminal.ofUniqueHom (fun Y => h.from (ULift.up Y)) (fun _ m => h.hom_ext m _)

/-! ## Nothing-arrow transfer (implicit)

The Nothing-arrow transfers automatically: applying
`RET.Foundations.InitialTerminal.nothingArrow` to the lifted predicates
produces a morphism in the lifted category. The example below shows the
construction is well-typed and yields the expected morphism. -/

/-- The Nothing-arrow in the lifted category, constructed by applying
`InitialTerminal.nothingArrow` to the lifted initial / terminal
predicates. Type-checks because `isInitial_ulift` and `isTerminal_ulift`
deliver the lifted predicates and `nothingArrow` is parametric. -/
noncomputable def nothingArrow_ulift {bot top : C}
    (hbot : IsInitial bot) (htop : IsTerminal top) :
    (ULift.up.{u₂} bot : ULift.{u₂} C) ⟶ ULift.up.{u₂} top :=
  RET.Foundations.InitialTerminal.nothingArrow
    (isInitial_ulift hbot) (isTerminal_ulift htop)

/-- The lifted Nothing-arrow is unique in the lifted category, by
`InitialTerminal.nothingArrow_unique` applied to the lifted predicates.
This is the universe-polymorphic 1-categorical analogue of RET-0
(universe-polymorphic form) clause (iii)_n. -/
theorem nothingArrow_ulift_unique {bot top : C}
    (hbot : IsInitial bot) (htop : IsTerminal top)
    (f : (ULift.up.{u₂} bot : ULift.{u₂} C) ⟶ ULift.up.{u₂} top) :
    f = nothingArrow_ulift hbot htop :=
  RET.Foundations.InitialTerminal.nothingArrow_unique
    (isInitial_ulift hbot) (isTerminal_ulift htop) f

end RET.Foundations.UniversePolymorphism
