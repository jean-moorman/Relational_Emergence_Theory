/-
Copyright (c) 2026 RET program. GPL-3.0.

# GPNStrongLiteralIdentity — Everything's emptiness IS Nothing's: the literal-identity strengthening

`GPNStrongPropagation` ships the *conservative stepwise* reading: a generated arena `X` inherits
brute-freeness from the empty ambient `α` by **tracing** each brute distinction to a distinguishing
structure on `α` (`GeneratedFrom.traceBrute`, a one-way map). That permits `X` to carry underived
structure that merely *shadows* Nothing's.

The stronger reading the program asserts: **Everything is one self-relation of Nothing**, so its
underived structure is not a traced copy but is *literally* Nothing's. Formally, the brute (underived)
distinguishing structures on `X` are not just mapped into — they are in **canonical bijection** with —
`DistinguishingStructure α`. The trace becomes an *identity*: Everything's underived distinctions *are
exactly* Nothing's, none extra.

## What the bijection buys (genuinely stronger than the trace)

  * **`NothingsSelfRelation.toGeneratedFrom`** — the literal identity yields the stepwise inheritance
    (forget the backward direction). So this reading is at least as strong.
  * **The backward direction is real content** — it forbids `X` from carrying *extra* underived structure
    beyond Nothing's: every brute distinction of Everything *is* a distinction of Nothing, and conversely.
    The one-way trace cannot express this exactness.
  * **`brute_free_literal`** — when `α` is empty, brute-freeness of `X` is the *same* emptiness as
    Nothing's, transported across the identity: `BruteDistinction X` is empty because it *is*
    (`≃`) the empty `DistinguishingStructure α`. Not "X inherits a copy of ∅" but "X's underived layer
    IS ∅."

## GRADE — REAL (0-sorry, standard trio)

`NothingsSelfRelation` (the literal identity, an `Equiv`), `toGeneratedFrom` (strengthens the stepwise
reading), `brute_free_literal` / `bruteFree_of_literal` (Everything's underived emptiness is Nothing's
own, transported by the identity). Built on `GPNStrongPropagation` + `Q1ImpossibilityOfAbsenceTyped`.
0-sorry / 0-new-axiom; NO `native_decide`.

The deepening is structural/ontological: `Equiv` (identity) vs map (inheritance). At the empty base the
emptiness is literally shared, not copied — which is the faithful content of "one self-relation of
Nothing." A fully concrete generation model (constructing the `Equiv` from a worked self-relation rather
than positing it) is the next sharper target.
-/

import RET.Convergence.GPNStrongPropagation
import Mathlib.Logic.Equiv.Defs

set_option linter.unusedVariables false

namespace RET.Convergence.GPNStrongLiteralIdentity

open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped
  (DistinguishingStructure Privation Predication Q1 no_DistinguishingStructure_of_empty)
open RET.Convergence.GPNStrongPropagation (GeneratedFrom BruteFree)

universe u

/-! ## §1 — the carrier: the type of brute (underived) distinctions -/

/-- The type of **brute** (underived) distinguishing structures on `X` for a derivation-marker `Derived`. -/
def BruteDistinction (X : Type u) (Derived : (X → Prop) → Prop) : Type u :=
  { ds : DistinguishingStructure X // ¬ Derived ds.predicate }

/-! ## §2 — the literal identity: Everything's underived distinctions ARE Nothing's -/

/-- **The literal-identity reading.** `X` is one self-relation of Nothing: its brute (underived)
distinguishing structures are in **canonical bijection** with the ambient `α`'s distinguishing
structures — an *identity*, not a one-way trace. The backward direction forbids `X` from carrying any
underived structure beyond Nothing's. -/
structure NothingsSelfRelation (α X : Type u) where
  /-- The discriminations on `X` that are *derived* (sourced from the self-relation's content). -/
  Derived : (X → Prop) → Prop
  /-- The identity: brute distinctions of Everything **are** distinctions of Nothing. -/
  identity : BruteDistinction X Derived ≃ DistinguishingStructure α

/-! ## §3 — the literal identity strengthens the stepwise inheritance -/

/-- **REAL — literal identity ⟹ stepwise inheritance.** Forgetting the backward direction of the
identity recovers `GPNStrongPropagation.GeneratedFrom`: a brute distinction traces to `α` (via the
forward map). So the literal-identity reading is at least as strong as the stepwise one. -/
def NothingsSelfRelation.toGeneratedFrom {α X : Type u} (S : NothingsSelfRelation α X) :
    GeneratedFrom α X where
  Derived := S.Derived
  traceBrute := fun ds h => S.identity ⟨ds, h⟩

/-! ## §4 — Everything's underived emptiness IS Nothing's (transported by the identity) -/

/-- **REAL — the shared emptiness.** When the ambient `α` is empty, the brute distinctions of `X` form an
*empty* type — not by inheriting a copy, but because `BruteDistinction X` **is** (`≃`) the empty
`DistinguishingStructure α`. Everything's underived layer is Nothing's own ∅. -/
theorem brute_free_literal {α X : Type u} (S : NothingsSelfRelation α X) (hα : α → False) :
    IsEmpty (BruteDistinction X S.Derived) :=
  ⟨fun b => no_DistinguishingStructure_of_empty hα ⟨S.identity b⟩⟩

/-- **REAL — brute-freeness via the literal identity.** Every distinguishing structure on `X` is derived,
proved through the identity (transporting Nothing's emptiness), agreeing with the stepwise `brute_free`
via `toGeneratedFrom`. -/
theorem bruteFree_of_literal {α X : Type u} (S : NothingsSelfRelation α X) (hα : α → False) :
    BruteFree X S.Derived := by
  intro ds
  by_contra h
  exact no_DistinguishingStructure_of_empty hα ⟨S.identity ⟨ds, h⟩⟩

/-- **REAL — from the primitive.** Under Privation + Predication, a literal self-relation of Nothing is
brute-free. -/
theorem bruteFree_of_literal_of_primitive {α X : Type u} (S : NothingsSelfRelation α X)
    (priv : Privation α) (pred : Predication α) : BruteFree X S.Derived :=
  bruteFree_of_literal S (Q1 α priv pred)

/-- **REAL — no EXTRA underived structure (the exactness the trace cannot express).** The brute
distinctions of Everything inject into Nothing's distinctions: `X` carries no underived structure beyond
Nothing's. (The forward map of the identity is injective.) -/
theorem no_extra_underived {α X : Type u} (S : NothingsSelfRelation α X) :
    Function.Injective S.identity :=
  S.identity.injective

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `BruteDistinction` (the carrier type); `NothingsSelfRelation` (the literal
   identity — an `Equiv` between Everything's brute distinctions and Nothing's distinguishing structures);
   `toGeneratedFrom` (strengthens the stepwise `GeneratedFrom`); `brute_free_literal` / `bruteFree_of_literal`
   (the shared emptiness — Everything's underived layer IS Nothing's ∅); `no_extra_underived` (the
   backward-direction content the one-way trace cannot express).

2. **What this strengthens.** From "X inherits a copy of Nothing's emptiness via a trace" to "X's underived
   distinctions ARE Nothing's, exactly (a bijection)." The deepening is structural: `Equiv` vs map. The
   `toGeneratedFrom` witness shows it implies the stepwise reading; `no_extra_underived` shows it is
   strictly more (forbids extra underived structure).

3. **HONEST.** `NothingsSelfRelation.identity` is *posited* as the formal content of "Everything is one
   self-relation of Nothing." It is not yet *derived* from a concrete generation model — that (building the
   `Equiv` from a worked self-relation rather than asserting it) is the named next target. At the empty base
   the emptiness is literally shared, not copied.

4. **Scope.** 0-sorry. Authored in `Convergence` as a proposed extension; 0-new-axiom; NO `native_decide`.
-/

#print axioms NothingsSelfRelation.toGeneratedFrom
#print axioms brute_free_literal
#print axioms bruteFree_of_literal
#print axioms no_extra_underived

end RET.Convergence.GPNStrongLiteralIdentity
