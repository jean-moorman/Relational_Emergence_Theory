/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Philosophy.IteratedSelfRelation — iteration tower of self-relations

Extends L13 (`Q3SelfRelation`) by formalizing the iteration tower of
self-relations: under undeterminedness, self-relation iterates at every
level, and every level of the tower collapses to a single canonical
self-relation.

This is the type-theoretic structural analog of the framework's
"iterated higher morphisms" hint (Research Guide Part II, "Iterated
self-relation corresponds to the tower of higher morphisms that defines
infinity-structure"), formalized without committing to ∞-categorical
infrastructure.

## Decoding to WS1 / Research Guide

The Research Guide Part II identifies iterated self-relation as the
infinity-categorical correlate of self-relation at the 1-level. The full
content requires ∞-cat infrastructure not yet in Mathlib4. This module
formalizes a structural-skeleton version: an inductive tower of
endomorphism types, where each level is the type of endomorphisms of the
previous level.

Under L13's Q3 conditions (`Subsingleton α`), every level of the tower
is also subsingleton: each level admits exactly one self-relation up to
equality, and that self-relation collapses to the canonical identity at
that level. This is the typed "0→1 way at every level" content — the
constructive form's natural extension to the iteration tower.

## Encoding

- `IterEndo α n` — the level-n type in the iteration tower:
  - `IterEndo α 0 = α`
  - `IterEndo α (n+1) = IterEndo α n → IterEndo α n`
- `Subsingleton_IterEndo` — under `[Subsingleton α]`, every level is subsingleton.
- `IterEndo.id` — the canonical identity-like self-relation at every level.

## R-α discipline

This module ships with **0 `sorry`** and **0 framework-internal axioms**.
Uses only Lean core + universe polymorphism. No Mathlib4 imports required.

## Relationship to `RET.Foundations.SelfRelation`

The existing `RET.Foundations.SelfRelation` module formalizes the
1-categorical fixed-point object for `x(x) = x` (the equalizer of `𝟙 X`
and `f : X ⟶ X`). That module operates at the categorical level using
Mathlib's category-theory infrastructure.

This module operates at the type-theoretic level (no category theory,
no Mathlib), formalizing the iteration tower as a Lean inductive
construction. The two are complementary: `SelfRelation` gives the fixed
point at level 1; `IteratedSelfRelation` gives the tower of endomorphism
types at all levels.

## References

* `00_RESEARCH_GUIDE.md` Part II — *The Self-Relation Equation* and
  *Iterated self-relation*.
* `RET.Philosophy.Q3SelfRelation` (L13) — Q3 constructive form via
  `Subsingleton`.
* `RET.Foundations.SelfRelation` — the 1-categorical fixed-point encoding
  (parallel, not imported by this module).
-/

import RET.Philosophy.Q3SelfRelation

namespace RET.Philosophy.IteratedSelfRelation

universe u

/-! ## The iteration tower -/

/-- The **iteration tower** of self-relations on α: level n consists of
endomorphisms at level n-1.

- Level 0 is α itself.
- Level 1 is `α → α` (self-relations of α).
- Level 2 is `(α → α) → (α → α)` (self-relations of self-relations).
- Level n+1 is `IterEndo α n → IterEndo α n`.

This is the type-theoretic structural analog of the framework's iterated
higher-morphism tower. -/
def IterEndo (α : Type u) : Nat → Type u
  | 0 => α
  | n + 1 => IterEndo α n → IterEndo α n

/-- The canonical identity-like self-relation at level `n+1`: the identity
function on `IterEndo α n`. -/
def IterEndo.id {α : Type u} (n : Nat) : IterEndo α (n + 1) :=
  fun x => x

/-! ## Helper — functions into a subsingleton are subsingleton -/

/-- Functions into a subsingleton codomain form a subsingleton (any two
functions agree pointwise, hence are equal by `funext`). -/
theorem fun_subsingleton {α β : Type u} [Subsingleton β] :
    Subsingleton (α → β) :=
  ⟨fun f g => funext fun _ => Subsingleton.elim _ _⟩

/-! ## Tower collapse under undeterminedness -/

/-- **Tower collapse.** Under undeterminedness (`Subsingleton α`), every
level of the iteration tower is subsingleton: at each level there is
exactly one self-relation up to equality.

This is the typed "0→1 way at every level" content — Q3's uniqueness
extends to all higher levels of self-relation.

Registered as an `instance` so that typeclass resolution can find
`Subsingleton (IterEndo α n)` for any `n` automatically. -/
instance Subsingleton_IterEndo {α : Type u} [Subsingleton α] (n : Nat) :
    Subsingleton (IterEndo α n) := by
  induction n with
  | zero =>
    show Subsingleton α
    exact inferInstance
  | succ k ih =>
    show Subsingleton (IterEndo α k → IterEndo α k)
    exact @fun_subsingleton (IterEndo α k) (IterEndo α k) ih

/-! ## Canonical self-relation at every level -/

/-- **Canonical-collapse theorem.** Under undeterminedness, every
self-relation at level n+1 equals the canonical identity `IterEndo.id n`.
The "0→1 way" content extended to every level of the tower. -/
theorem IterEndo_self_relation_canonical
    {α : Type u} [Subsingleton α] (n : Nat) (f : IterEndo α (n + 1)) :
    f = IterEndo.id n :=
  Subsingleton.elim f (IterEndo.id n)

/-- **Iteration is well-defined.** Composing self-relations at level n+1
yields a self-relation at level n+1; under undeterminedness, the
composition collapses to identity. -/
theorem IterEndo_compose_canonical
    {α : Type u} [Subsingleton α] (n : Nat) (f g : IterEndo α (n + 1)) :
    f ∘ g = IterEndo.id n :=
  Subsingleton.elim (f ∘ g) (IterEndo.id n)

/-! ## Connection to L13's Q3 — uniqueness at level 1 -/

/-- At level 1, the tower-collapse theorem reduces to L13's
`Q3_self_relation_is_identity`. This shows L17's content extends L13
to all higher levels. -/
example {α : Type u} [Subsingleton α] (f : α → α) :
    f = (fun x => x) :=
  IterEndo_self_relation_canonical (α := α) 0 f

/-! ## Witness models -/

/-- The iteration tower on `Unit` has exactly one self-relation per level. -/
example (f : IterEndo Unit 1) : f = IterEndo.id 0 :=
  IterEndo_self_relation_canonical 0 f

/-- The iteration tower on `Unit` collapses at level 2 as well. -/
example (f : IterEndo Unit 2) : f = IterEndo.id 1 :=
  IterEndo_self_relation_canonical 1 f

/-- The iteration tower on `Empty` vacuously collapses. -/
example (f : IterEndo Empty 1) : f = IterEndo.id 0 :=
  IterEndo_self_relation_canonical 0 f

/-! ## Decoding remark

The typed iteration tower's faithfulness rests on:

1. **Inductive type-level construction.** `IterEndo α n` is built by
   recursion on `n` over the natural numbers, giving an explicit tower
   without categorical infrastructure.

2. **Subsingleton inheritance.** The recursion preserves subsingleton:
   if level n is subsingleton, then level n+1 is subsingleton (functions
   into a subsingleton are subsingleton). This is the structural
   "iteration tower collapse" content.

3. **Canonical identity at every level.** `IterEndo.id n` provides the
   canonical inhabitant of level n+1 — the analog of "the unique 0→1
   self-relation" extended to higher levels. Under subsingleton, all
   inhabitants equal this canonical one.

4. **No ∞-cat commitment.** The encoding is type-theoretic only; the
   tower is a sequence of types, not a coherent ∞-categorical structure.
   The genuine ∞-categorical content (homotopy fixed-point object;
   coherent higher morphisms) lives in `RET.Foundations.SelfRelation`
   at the 1-cat level and awaits ∞-cat infrastructure in Mathlib4 for
   the full upgrade.

## Open extensions

- **Coherence at higher levels.** The current encoding gives types at
  every level but no coherence data between them. A full ∞-cat
  formalization would equip the tower with composition operations,
  associators, and higher coherences.
- **Bridge to categorical formalization.** Connecting this module to
  `RET.Foundations.SelfRelation`'s `FixedPoint`/`FixedPointSet` would
  exhibit the tower at level 1 as the categorical fixed-point structure.
- **Spectral / discrete duality at higher levels.** The Research Guide
  Part V identifies the discrete-spectral duality at the framework level;
  formalizing this at the iteration tower level would require encoding
  both modes coherently. Out of scope for L17. -/

end RET.Philosophy.IteratedSelfRelation
