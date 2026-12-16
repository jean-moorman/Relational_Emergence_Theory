/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.InitialTerminal: the Nothing-arrow at 1-categorical level

The Research Guide identifies *Nothing* with the unique arrow from the
initial object to the terminal object in the (∞,1)-topos `𝓢` of
∞-groupoids (Part IX); RET-0 clause (iii) records the corresponding
existence and uniqueness statement at the (∞,1)-categorical level.

This module formalises the bare 1-categorical correlate: in any category
with both an initial object `⊥` and a terminal object `⊤`, there is a
morphism `⊥ → ⊤`, and it is unique. Furthermore, `⊥` is unique up to a
unique isomorphism, and likewise `⊤`; the Nothing-arrow is natural with
respect to these isomorphisms.

This is "trivial in Mathlib" (every fact below is a one-liner around
`Mathlib.CategoryTheory.Limits.Shapes.IsTerminal`), but the module
serves as the formal anchor: downstream RET modules referring to "the
Nothing-arrow" cite `nothingArrow` here.

The full ∞-categorical statement (`Map_𝓢(∅, *)` is contractible, not
just `Hom_𝓢(∅, *)` a singleton) requires Mathlib infrastructure that
does not yet exist and is WS13's territory.

## Main definitions

* `nothingArrow`           : `bot ⟶ top`, given `IsInitial bot` and `IsTerminal top`.

## Main theorems

* `nothingArrow_unique`    : any morphism `bot → top` agrees with `nothingArrow`.
* `initial_uniqueUpToIso`  : `bot ≅ bot'` between any two initial objects.
* `terminal_uniqueUpToIso` : `top ≅ top'` between any two terminal objects.
* `nothingArrow_natural`   : the Nothing-arrow is preserved when conjugated
  by these unique isomorphisms.

## References

* `00_RESEARCH_GUIDE.md` Part IX (terminology).
* WS2 Findings, RET-0 clause (iii).
-/

import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

namespace RET.Foundations.InitialTerminal

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C]

/-- The **Nothing-arrow** at the 1-categorical level: the unique morphism
from an initial object `bot` to a terminal object `top` in a category `C`. -/
noncomputable def nothingArrow {bot top : C}
    (hbot : IsInitial bot) (_htop : IsTerminal top) : bot ⟶ top :=
  hbot.to top

/-- Any morphism `bot → top` between an initial object and a terminal
object equals the Nothing-arrow. (Two independent proofs are available:
uniqueness from `bot` initial, or from `top` terminal. We use the former.) -/
theorem nothingArrow_unique {bot top : C}
    (hbot : IsInitial bot) (htop : IsTerminal top) (f : bot ⟶ top) :
    f = nothingArrow hbot htop :=
  hbot.hom_ext f _

/-- Variant: the same uniqueness, derived from terminality of `top`. -/
theorem nothingArrow_unique_of_terminal {bot top : C}
    (hbot : IsInitial bot) (htop : IsTerminal top) (f : bot ⟶ top) :
    f = nothingArrow hbot htop :=
  htop.hom_ext f _

/-- Initial objects are unique up to unique isomorphism. -/
noncomputable def initial_uniqueUpToIso {bot bot' : C}
    (hbot : IsInitial bot) (hbot' : IsInitial bot') : bot ≅ bot' :=
  hbot.uniqueUpToIso hbot'

/-- Terminal objects are unique up to unique isomorphism. -/
noncomputable def terminal_uniqueUpToIso {top top' : C}
    (htop : IsTerminal top) (htop' : IsTerminal top') : top ≅ top' :=
  htop.uniqueUpToIso htop'

/-- The Nothing-arrow is natural with respect to the unique isomorphisms
between any two initial objects and any two terminal objects: conjugating
the Nothing-arrow attached to one choice of `(bot', top')` by the unique
isomorphisms recovers the Nothing-arrow attached to `(bot, top)`. -/
theorem nothingArrow_natural {bot bot' top top' : C}
    (hbot : IsInitial bot) (hbot' : IsInitial bot')
    (htop : IsTerminal top) (htop' : IsTerminal top') :
    (initial_uniqueUpToIso hbot hbot').hom ≫ nothingArrow hbot' htop'
        ≫ (terminal_uniqueUpToIso htop' htop).hom
      = nothingArrow hbot htop :=
  hbot.hom_ext _ _

/-! ## Self-composition law

A small self-application: the Nothing-arrow attached to `(bot, bot)` —
when `bot` is *both* initial and terminal (a zero object) — is the
identity. -/

/-- If `X` is both initial and terminal (a *zero object*), the
Nothing-arrow `X ⟶ X` is the identity. -/
theorem nothingArrow_self {X : C} (hI : IsInitial X) (hT : IsTerminal X) :
    nothingArrow hI hT = 𝟙 X :=
  hI.hom_ext _ _

end RET.Foundations.InitialTerminal
