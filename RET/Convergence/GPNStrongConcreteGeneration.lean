/-
Copyright (c) 2026 RET program. GPL-3.0.

# GPNStrongConcreteGeneration — the literal-identity Equiv, DERIVED from a worked RET generation model

`GPNStrongLiteralIdentity` *posited* the identity `BruteDistinction X ≃ DistinguishingStructure α` as the
content of "Everything is one self-relation of Nothing." A posited equivalence is the imported-structure
anti-pattern. This module discharges it: it **constructs** a concrete generated arena from RET's actual
generation model and **derives** the Equiv, with brute-freeness routed through α's emptiness.

## Wired to RET's generation (two shipped facts, not a toy)

  * **Initiality** (`Move4LocalizationGenerative`): Nothing `α` is the *generative ground* of every type —
    a unique map `α → M` (`IsGenerativeGroundOf`). This is RET's "Nothing generates Everything."
  * **The first generated content** (`Move5MinimalBinary`): the self-relation, actualized, forces the
    minimal binary `ℤ/2 = MinimalBinary`.

The concrete arena is `Generated α := MinimalBinary ⊕ α` — the **derived** `ℤ/2` the self-relation
generates (the `inl` summand) adjoined to the **raw** ambient (the `inr` summand). `α` is its generative
ground (`generated_ground`); it is genuinely differentiated by a *derived* `ℤ/2` distinction
(`z2_is_derived`) — it is Everything, not a trivial point.

## Brute-freeness routed through α's emptiness (the wiring the strengthening needed)

A distinction on `Generated α` is **derived** (`GenDerived`) iff it does not distinguish raw-ambient
elements — it discriminates only via the generated `ℤ/2`. A **brute** one distinguishes `α`-elements:
underived structure sourced from the raw ambient. When `α` is empty, `GenDerived` holds *vacuously* (there
are no raw elements to distinguish), so there is no brute distinction (`gen_brute_free`) — **proved from
α's emptiness through the generation**, not asserted.

The identity Equiv is then the canonical `Equiv.equivOfIsEmpty` between two *proved*-empty types — DERIVED,
not posited. `concreteSelfRelation` exhibits `GPNStrongLiteralIdentity.NothingsSelfRelation` inhabited by
this worked model.

## GRADE — REAL (0-sorry, standard trio)

`Generated` (the arena, wired to Move 4 L3 + Move 5), `generated_ground` (α is its generative ground),
`z2_is_derived` (differentiated by a derived `ℤ/2`), `gen_brute_free` (brute-free via α empty — the
content), `concreteSelfRelation` (the literal-identity structure inhabited by the worked model, Equiv
DERIVED). 0-sorry / 0-new-axiom; NO `native_decide`.

**Honest scope.** This is the *first generation step* (Nothing → `ℤ/2`); the exact identity is realized at
the empty base, which is the actual RET case (Nothing *is* empty). The model makes brute-freeness's
dependence on α-emptiness explicit (`Generated α = ℤ/2 ⊕ α`). Extending the worked model through the deeper
CA-0 generation (more couplings, the full self-relation cascade) is the next target.
-/

import RET.Convergence.GPNStrongLiteralIdentity
import RET.Philosophy.Move5MinimalBinary
import RET.Philosophy.Move4LocalizationGenerative
import Mathlib.Logic.Equiv.Basic

set_option linter.unusedVariables false

namespace RET.Convergence.GPNStrongConcreteGeneration

open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped
  (DistinguishingStructure no_DistinguishingStructure_of_empty)
open RET.Philosophy.Move5MinimalBinary (MinimalBinary)
open RET.Philosophy.Move4LocalizationGenerative (IsGenerativeGroundOf fromEmpty Move4_L3_uniqueness)
open RET.Convergence.GPNStrongLiteralIdentity (BruteDistinction NothingsSelfRelation)

universe u

variable {α : Type u}

/-! ## §1 — the concrete generated arena: ℤ/2 ⊕ α -/

/-- The concretely-generated arena: the derived minimal binary `ℤ/2` (Move 5, the `inl` summand) adjoined
to the raw ambient `α` (the `inr` summand). The self-relation generates the `ℤ/2`; `α` is the raw material. -/
abbrev Generated (α : Type u) : Type u := MinimalBinary ⊕ α

/-- **REAL — α is the generative ground of the arena.** When `α` is empty (Nothing), the map into
`Generated α` is unique — RET's initiality (`Move4LocalizationGenerative`): Nothing generates the arena. -/
theorem generated_ground (hα : α → False) : IsGenerativeGroundOf α (Generated α) :=
  ⟨⟨fromEmpty hα, trivial⟩, Move4_L3_uniqueness hα⟩

/-! ## §2 — the derived/brute split, wired to the raw-ambient summand -/

/-- A distinction on `Generated α` is **derived** iff it does not distinguish raw-ambient elements — it
discriminates only via the generated `ℤ/2` (`inl`). A *brute* one distinguishes `α`-elements (`inr`):
underived structure from the raw ambient. -/
def GenDerived (P : Generated α → Prop) : Prop :=
  ∀ a b : α, P (Sum.inr a) ↔ P (Sum.inr b)

/-- The generated `ℤ/2` distinction: `· = inl true`. Witnesses Everything is differentiated. -/
def z2Distinction (α : Type u) : DistinguishingStructure (Generated α) where
  predicate := fun z => z = Sum.inl true
  yes_witness := ⟨Sum.inl true, rfl⟩
  no_witness := ⟨Sum.inl false, by simp⟩

/-- **REAL — the arena is differentiated by a DERIVED distinction.** The generated `ℤ/2` split is derived:
it is constant `False` on the raw-ambient summand, so it does not distinguish raw elements. `Generated α`
is Everything (differentiated), not a trivial point. -/
theorem z2_is_derived : GenDerived (z2Distinction α).predicate := by
  intro a b; simp [z2Distinction]

/-! ## §3 — brute-freeness, PROVED from α's emptiness through the generation -/

/-- **REAL — the arena is brute-free, via α's emptiness.** When `α` is empty, every distinction is derived:
`GenDerived` quantifies over raw-ambient elements (`∀ a b : α, …`), which is vacuously true when there are
none. So `BruteDistinction (Generated α)` is empty — the underived emptiness of Everything is *literally*
Nothing's, traced through the raw-ambient summand. Not asserted; proved. -/
theorem gen_brute_free (hα : α → False) :
    IsEmpty (BruteDistinction (Generated α) GenDerived) :=
  ⟨fun b => b.2 (fun a _ => (hα a).elim)⟩

/-! ## §4 — the literal-identity structure, INHABITED by the worked model (Equiv DERIVED) -/

/-- **REAL — the concrete self-relation of Nothing.** A genuine
`GPNStrongLiteralIdentity.NothingsSelfRelation α (Generated α)`, built from RET's generation model: the
identity Equiv is the canonical `Equiv.equivOfIsEmpty` between two **proved**-empty types
(`gen_brute_free` and the empty `DistinguishingStructure α`) — DERIVED, not posited. The
imported-structure anti-pattern (asserting the Equiv) is discharged. -/
def concreteSelfRelation (hα : α → False) : NothingsSelfRelation α (Generated α) where
  Derived := GenDerived
  identity :=
    haveI : IsEmpty (BruteDistinction (Generated α) GenDerived) := gen_brute_free hα
    haveI : IsEmpty (DistinguishingStructure α) :=
      ⟨fun d => no_DistinguishingStructure_of_empty hα ⟨d⟩⟩
    Equiv.equivOfIsEmpty _ _

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `Generated` (the arena `ℤ/2 ⊕ α`, wired to Move 4 L3 initiality + Move 5
   `MinimalBinary`); `generated_ground` (α is its generative ground); `z2Distinction` + `z2_is_derived`
   (differentiated by a *derived* `ℤ/2`); `gen_brute_free` (brute-free, **proved from α's emptiness**
   through the raw-ambient summand); `concreteSelfRelation` (the literal-identity `NothingsSelfRelation`
   inhabited by the worked model, Equiv DERIVED via `equivOfIsEmpty`).

2. **What this discharges.** The posited Equiv of `GPNStrongLiteralIdentity` (an imported structure) is
   replaced by a constructed one: a concrete RET-wired generated arena whose brute-freeness is *proved*
   from α's emptiness, yielding the Equiv canonically. The strengthening's structure is now inhabited by a
   real generation, not an assertion.

3. **HONEST.** First generation step (Nothing → `ℤ/2`); the exact identity is at the empty base — the
   actual RET case. `Generated α = ℤ/2 ⊕ α` makes the dependence of brute-freeness on α-emptiness explicit
   (had `α` carried content, the `inr` summand would carry brute distinctions). Deeper CA-0 generation is
   the next target.

4. **Scope.** 0-sorry. Authored in `Convergence` as a proposed extension; 0-new-axiom; NO `native_decide`.
-/

#print axioms generated_ground
#print axioms z2_is_derived
#print axioms gen_brute_free
#print axioms concreteSelfRelation

end RET.Convergence.GPNStrongConcreteGeneration
