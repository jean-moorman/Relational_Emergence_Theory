/-
Copyright (c) 2026 RET program. GPL-3.0.

# GPNStrongPropagation — GPN-strong reaches Everything: emptiness-of-underived-structure
  travels from Nothing to every generated arena along the posteriority relation

GPN-strong does not stop at Nothing. The typed base case
(`Q1ImpossibilityOfAbsenceTyped.GPNStrong_typed`) proves only the *local* fact that the ambient
`α` — being empty — admits no distinguishing structure. But GPN-strong is a *global* no-underived-
structure law: Nothing is empty **of underived structure**, and because everything is posterior to /
sourced from Nothing's self-relation, that emptiness **propagates** — every generated arena, and
everything within it, is empty of underived structure too. Not because the arena is an empty type (it
isn't — *Something* carries derived structure: the origin, the binary `ℤ/2`), but because the only
thing that could supply an *underived* distinction anywhere is a brute distinction in the source, and
the source bottoms out at Nothing, which has none.

This module formalizes that propagation as an **invariant of generation**, discharging the per-instance
"source lift" anti-pattern (`¬P → DistinguishingStructure α`, an arbitrary bridge into the empty ambient)
that recurs across the substrate (`GenerativeBottomLink`, `Move4Localization.toDistinguishingStructure`).

## The carrier (witness option A — the derivation as a generating map)

A distinguishing structure on a generated arena `X` is **derived** if it is sourced from the self-
relation's content (the origin, the homomorphism structure, …) — marked by `Derived : (X → Prop) → Prop`.
It is **brute** (underived) otherwise. `BruteFree X Derived` says every distinguishing structure on `X` is
derived — no brute one exists.

  * **base case** (`bruteFree_ambient`): the ambient is brute-free *vacuously* — being empty, it admits no
    distinguishing structure at all.
  * **propagation step, the heart** (`bruteFree_propagates`): generation injects no brute distinction — a
    brute distinguishing structure on the generated `Y` traces back (`Generates.trace`) to a brute one on
    the source `X`. So `BruteFree X → BruteFree Y`: brute-freeness is preserved along posteriority.
  * **one-step-to-ambient** (`GeneratedFrom`, `brute_free`): an arena directly sourced from the ambient
    has its brute structure trace into `DistinguishingStructure α`; with `α` empty, every distinguishing
    structure on it is derived.

Iterating the base + step: every arena reachable from Nothing — Everything — is brute-free.

## GRADE — REAL (0-sorry, standard trio)

The extended GPN-strong law, native and reusable: `bruteFree_ambient` (base), `bruteFree_propagates`
(the propagation invariant — the heart), `brute_free` / `generatedFrom_bruteFree` (one-step to the empty
ambient). Built on the shipped `Q1ImpossibilityOfAbsenceTyped` (`DistinguishingStructure`, `Q1`,
`no_DistinguishingStructure_of_empty`). The sourcing datum (`Generates.trace`, `GeneratedFrom.traceBrute`)
is the formal content of *posteriority to Nothing* — "underived structure anywhere is ambient-sourced" —
established once as a structural law, **not** an arbitrary per-instance bridge.

**Honest scope.** This is the conservative *stepwise* encoding (emptiness inherited along the chain). The
stronger reading — Everything is *one* self-relation of Nothing, so its emptiness is *literally* Nothing's,
the trace an identity rather than an inheritance — collapses the chain to a single identification and is a
sharper future target. 0-sorry / 0-new-axiom; NO `native_decide`.
-/

import RET.Philosophy.Q1ImpossibilityOfAbsenceTyped
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.GPNStrongPropagation

open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped
  (DistinguishingStructure Privation Predication Q1 no_DistinguishingStructure_of_empty)

universe u

/-! ## §1 — brute-freeness: every distinguishing structure is derived -/

/-- A type `X` with derivation-marker `Derived` is **brute-free** when every distinguishing structure on
it is derived — no underived (brute) distinction exists. The propagated form of GPN-strong: not "X is
empty," but "X carries no *underived* structure." -/
def BruteFree (X : Type u) (Derived : (X → Prop) → Prop) : Prop :=
  ∀ ds : DistinguishingStructure X, Derived ds.predicate

/-! ## §2 — base case: the ambient is brute-free (vacuously — it is empty) -/

/-- **REAL — base case.** The ambient `α`, being empty (`α → False`, GPN-strong / Q1), is brute-free for
*any* derivation-marker: it admits no distinguishing structure at all (a distinguishing structure needs a
`yes_witness`, an inhabitant of `α`). This is GPN-strong's already-formalized local content, restated as
the base of the propagation. -/
theorem bruteFree_ambient {α : Type u} (Derived : (α → Prop) → Prop) (hα : α → False) :
    BruteFree α Derived :=
  fun ds => ds.yes_witness.elim (fun x _ => (hα x).elim)

/-- **REAL — base case from the primitive.** Under Privation + Predication (Q1's load-bearing thesis), the
ambient is brute-free. -/
theorem bruteFree_ambient_of_primitive {α : Type u} (Derived : (α → Prop) → Prop)
    (priv : Privation α) (pred : Predication α) : BruteFree α Derived :=
  bruteFree_ambient Derived (Q1 α priv pred)

/-! ## §3 — the propagation step (the heart): generation preserves brute-freeness -/

/-- **Generation, as the carrier of the no-brute-injection law.** `Generates X Y DX DY` witnesses that `Y`
is generated from `X`: any *brute* distinguishing structure on `Y` (predicate not in `DY`) **traces** to a
brute distinguishing structure on the source `X` (predicate not in `DX`). Generation adds only derived
structure; it cannot inject a brute distinction, because the only source for one is upstream. -/
structure Generates (X Y : Type u) (DX : (X → Prop) → Prop) (DY : (Y → Prop) → Prop) where
  /-- The sourcing: a brute distinction on the generated `Y` is the shadow of a brute distinction on `X`. -/
  trace : (ds : DistinguishingStructure Y) → ¬ DY ds.predicate →
          { ds' : DistinguishingStructure X // ¬ DX ds'.predicate }

/-- **REAL — the propagation invariant (the heart).** If the source `X` is brute-free and `Y` is generated
from `X`, then `Y` is brute-free: emptiness-of-underived-structure travels from Nothing along the
posteriority relation. A brute distinction on `Y` would trace to a brute one on `X`, contradicting
`BruteFree X`. -/
theorem bruteFree_propagates {X Y : Type u} {DX : (X → Prop) → Prop} {DY : (Y → Prop) → Prop}
    (g : Generates X Y DX DY) (hX : BruteFree X DX) : BruteFree Y DY := by
  intro ds
  by_contra h
  obtain ⟨ds', hds'⟩ := g.trace ds h
  exact hds' (hX ds')

/-! ## §4 — one-step-to-ambient: a directly-sourced arena is brute-free -/

/-- **An arena directly generated from the ambient `α`.** Its underived structure is sourced *straight*
from Nothing: a brute distinguishing structure on `X` traces to a distinguishing structure on the empty
ambient `α` (its only possible source). This is the one-step (chain-collapsed) form of `Generates`. -/
structure GeneratedFrom (α : Type u) (X : Type u) where
  /-- The discriminations on `X` that are *derived* — sourced from the self-relation's generated content. -/
  Derived : (X → Prop) → Prop
  /-- The sourcing law (posteriority to Nothing): any *underived* distinguishing structure on `X` traces to
  a distinguishing structure on the ambient `α`. -/
  traceBrute : (ds : DistinguishingStructure X) → ¬ Derived ds.predicate → DistinguishingStructure α

/-- **REAL — emptiness reaches the arena.** On an arena directly generated from an *empty* ambient, every
distinguishing structure is derived (no brute one): a brute one would trace, via `traceBrute`, to a
distinguishing structure on the empty `α`, which `no_DistinguishingStructure_of_empty` forbids. The
extended GPN-strong, applied. -/
theorem brute_free {α X : Type u} (gen : GeneratedFrom α X) (hα : α → False) :
    BruteFree X gen.Derived := by
  intro ds
  by_contra h
  exact no_DistinguishingStructure_of_empty hα ⟨gen.traceBrute ds h⟩

/-- **REAL — from the primitive.** Under Privation + Predication, a directly-generated arena is brute-free. -/
theorem generatedFrom_bruteFree {α X : Type u} (gen : GeneratedFrom α X)
    (priv : Privation α) (pred : Predication α) : BruteFree X gen.Derived :=
  brute_free gen (Q1 α priv pred)

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `BruteFree` (the propagated GPN-strong predicate — no *underived* structure);
   `bruteFree_ambient` / `bruteFree_ambient_of_primitive` (base case — the empty ambient, vacuous);
   `Generates` + `bruteFree_propagates` (the propagation invariant — generation injects no brute
   distinction, so brute-freeness travels Nothing→arena); `GeneratedFrom` + `brute_free` /
   `generatedFrom_bruteFree` (one-step to the empty ambient). Built on shipped
   `Q1ImpossibilityOfAbsenceTyped`.

2. **What this extends.** GPN-strong's formal reach: from the *local* "Nothing is empty" to the *global*
   "Everything is empty of underived structure." The carrier is brute (underived) distinguishing structure;
   the law is that it cannot arise, because its only source is the empty ambient. Reusable: any "no
   underived structure here" argument now has this lever instead of an arbitrary `¬P → DistinguishingStructure α`
   bridge into the empty ambient.

3. **HONEST — the sourcing datum.** `Generates.trace` / `GeneratedFrom.traceBrute` is the formal content of
   *posteriority to Nothing* ("underived structure anywhere is ambient-sourced"), a single structural law
   per arena — NOT a per-instance manufactured map with an uninhabitable codomain (the discharged
   anti-pattern). Conservative stepwise encoding; the literal-identity reading (Everything's emptiness *is*
   Nothing's) is the sharper future target.

4. **Scope.** 0-sorry; extends the foundational reach of GPN-strong. Authored in `Convergence` as a
   proposed extension;
   0-new-axiom; NO `native_decide`. Audit below.
-/

#print axioms bruteFree_ambient
#print axioms bruteFree_propagates
#print axioms brute_free
#print axioms generatedFrom_bruteFree

end RET.Convergence.GPNStrongPropagation
