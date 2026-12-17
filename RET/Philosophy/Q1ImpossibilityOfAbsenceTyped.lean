/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Philosophy.Q1ImpossibilityOfAbsenceTyped — Tier-3 typed encoding of Q1
# (Parallel companion to `RET.Philosophy.Q1ImpossibilityOfAbsence`; landed 2026-05-10)

A typed companion to `RET.Philosophy.Q1ImpossibilityOfAbsence` that lifts
the encoding from propositional logic (`IsNothing : Prop`) to type theory
(`IsNothing : Type u`). This makes "distinguishing structure on Nothing"
a structure with discriminated witnesses, rather than an abstract schema
over propositions.

This module is a **parallel witness**, not a replacement: the canonical
propositional encoding in `Q1ImpossibilityOfAbsence` stays as the
foundational version. The typed encoding here provides an additional,
structurally stronger derivation that maps directly to the maintainer's
2026-05-10 argument shape.

## Motivation

In the propositional encoding, `IsNothing` is a `Prop` — subsingleton, no
internal element structure. "Distinguishing structure on Nothing" cannot
literally mean "structure that discriminates inhabitants of `IsNothing`"
because Prop has no inhabitants to discriminate (other than at the
proof-irrelevance level).

The typed encoding lifts `IsNothing` to `Type u`, so it has inhabitants
that can be discriminated by predicates. A "distinguishing structure on
IsNothing" is then literally a predicate that splits inhabitants into
two non-empty groups.

In this encoding:

- **Q1** says: under Privation (no inhabitant carries a feature) + Predication
  (every inhabitant carries some feature), `IsNothing` is empty.
- **GPN-strong** says: under Q1's conclusion (`IsNothing` empty), no
  distinguishing structure on `IsNothing` exists — because there are no
  inhabitants to discriminate.

The derivation chain is:

  Privation, Predication  →  (α → False)  →  ¬ Nonempty (DistinguishingStructure α)

which mirrors the maintainer's philosophical argument verbatim:

  "If Nothing cannot be privatively defined [Q1], then Nothing cannot have
   an inherent distinguishing structure."

## Status

Parallel companion module, in addition to (not replacing) the canonical
propositional encoding. The typed Q1 is strictly stronger than the
propositional one: it concludes type-emptiness (`α → False`) rather than
propositional negation (`¬ IsNothing`). The typed GPN-strong derivation
uses structural emptiness rather than propositional contradiction.

## R-α discipline

0 sorry, 0 framework-internal axioms. Uses only Lean core + universe
polymorphism. No Mathlib4 imports required.

## References

* `RET.Philosophy.Q1ImpossibilityOfAbsence` — the canonical propositional
  encoding.
* `00_RESEARCH_GUIDE.md` Part I.A — *The Impossibility of Absence*.
* `WS1_findings.md` 2026-05-10 entry — methodological correction; the
  constructive Q3 reformulation (`exactly 0→1 way`) is the philosophical
  cousin of the typed Q1's structural emptiness.
-/

namespace RET.Philosophy.Q1ImpossibilityOfAbsenceTyped

universe u

/-! ## The typed Q1 fragment — `IsNothing` as a type -/

/-- A **feature** of inhabitants of a type `α` is a property they may carry. -/
structure Feature (α : Type u) where
  carries : α → Prop

/-- **Privative thesis (typed).** No inhabitant of `α` carries any feature. -/
def Privation (α : Type u) : Prop :=
  ∀ (f : Feature α) (x : α), ¬ f.carries x

/-- **Predication thesis (typed).** Every inhabitant of `α` carries at
least one feature. -/
def Predication (α : Type u) : Prop :=
  ∀ (x : α), ∃ f : Feature α, f.carries x

/-! ## Q1 — the typed impossibility refutation -/

/-- **Q1 (typed).** Under Privation + Predication, `IsNothing` is empty:
no inhabitant exists.

Strictly stronger than the propositional Q1 (`¬ IsNothing`): this concludes
type-emptiness, which is `α → False` in the universe `u`. -/
theorem Q1 (α : Type u) (priv : Privation α) (pred : Predication α) :
    α → False := by
  intro x
  obtain ⟨f, hf⟩ := pred x
  exact priv f x hf

/-! ## Distinguishing structure on a type

A distinguishing structure on `α` is a predicate that splits `α` into
two non-empty subsets. The predicate itself is then a feature (it
attributes a property to some inhabitants), making the connective
unpacking "distinguishing structure is featural" structurally evident. -/

/-- A **DistinguishingStructure** on `α` is a predicate with witnesses on
both sides (some `x` satisfies the predicate, some `y` does not). -/
structure DistinguishingStructure (α : Type u) where
  predicate : α → Prop
  yes_witness : ∃ x, predicate x
  no_witness : ∃ x, ¬ predicate x

/-- The predicate of a distinguishing structure is, in particular, a feature. -/
def DistinguishingStructure.asFeature
    {α : Type u} (ds : DistinguishingStructure α) : Feature α :=
  ⟨ds.predicate⟩

/-! ## GPN-strong (typed) — derived from Q1

The typed form of GPN-strong: under Q1's conclusion (`α` empty), no
distinguishing structure on `α` can exist.

This is **structurally stronger** than the propositional `GPNStrong_of_Predication`:
the propositional version's proof `fun _ _ => pred` is syntactically inert
(`S` is unused), reflecting that the propositional schema adds no logical
content over Predication. The typed version below composes Q1 with structural
emptiness, doing genuine work. -/

/-- **GPN-strong (typed, from empty type).** If `α` is empty, no
distinguishing structure on `α` exists. -/
theorem no_DistinguishingStructure_of_empty
    {α : Type u} (h : α → False) :
    ¬ Nonempty (DistinguishingStructure α) := by
  intro ⟨ds⟩
  obtain ⟨x, _⟩ := ds.yes_witness
  exact h x

/-- **GPN-strong (typed, from Q1's premises).** Under Privation + Predication,
no distinguishing structure on `α` exists. The proof composes Q1 with
`no_DistinguishingStructure_of_empty`, witnessing that GPN-strong is a
corollary of Q1 at the type level — exactly the derivation order the
2026-05-10 refactor codifies. -/
theorem GPNStrong_typed (α : Type u)
    (priv : Privation α) (pred : Predication α) :
    ¬ Nonempty (DistinguishingStructure α) :=
  no_DistinguishingStructure_of_empty (Q1 α priv pred)

/-! ## The maintainer's argument, formalized

The 2026-05-10 audit argument:

> "If Nothing cannot be privatively defined [Q1], then Nothing cannot have
>  an inherent distinguishing structure because such distinctions would
>  imply privative relations between distinguished elements."

The typed encoding formalizes this directly:

- "Cannot be privatively defined" = Q1 = `IsNothing` empty under
  Privation + Predication.
- "Cannot have an inherent distinguishing structure" =
  no `DistinguishingStructure` exists.
- The connection: a distinguishing structure needs a witness (`yes_witness`),
  but an empty type has no witnesses. So the contradiction is structural,
  not just propositional.

This is the substantive content the propositional encoding's schema
(`GPNStrong : ∀ S, (IsNothing → S) → (IsNothing → BearsFeature)`) only
captures abstractly. -/

/-! ## Witness models — typed analogs of the propositional witness model

The simplest models are `PUnit` (single inhabitant) and `Empty` (no
inhabitants). On `PUnit`, Privation fails (the inhabitant carries any
feature we define), exhibiting Q1's content. On `Empty`, both theses
hold vacuously, and Q1 is consistent. -/

/-- PUnit-as-IsNothing model: Privation fails, exhibiting Q1's content. -/
example : ¬ Privation PUnit := by
  intro priv
  exact priv ⟨fun _ => True⟩ PUnit.unit trivial

/-- Empty-as-IsNothing model: both Privation and Predication hold vacuously. -/
example : Privation Empty := fun _ x => x.elim

example : Predication Empty := fun x => x.elim

/-- On the Empty model, Q1 is consistent: there are no inhabitants to
require features for, and no features carried by inhabitants. -/
example : Empty → False := fun x => x.elim

/-! ## Decoding remark

The typed encoding's faithfulness to the propositional Q1 rests on:

1. **Type theory, not propositional logic.** `IsNothing : Type u` means
   inhabitants are first-class — distinguishing structure operates on
   these inhabitants.

2. **Features are predicates.** A feature `f : Feature α` is a wrapped
   predicate; it carries property-content rather than mere truth-value.

3. **Q1 as type-emptiness — of the privative conception.** The typed Q1
   concludes `α → False`, i.e. IsEmpty in Lean core's sense. What is empty
   is the *privative* conception: `Privation α` is itself exactly
   emptiness and `Predication α` holds of every type
   (`Q1ImpossibilityOfAbsencePositive.privation_iff_empty`,
   `predication_holds`). Emptiness is therefore the refuted reading — the
   arrow's source — and not Nothing. The positive conception, an
   inhabited carrier bearing no distinguishing structure, is exactly the
   undifferentiated terminal sink
   (`PriorityFromInitiality.the_two_conceptions_are_the_arrows_two_ends`; the ends themselves are
   Q1's refutation made an object, `TheRefutationIsTheArrow`).

4. **GPN-strong as no-distinguishing-structure.** The typed form says no
   discriminating predicate can split a non-existent set of inhabitants —
   structurally evident, matches the maintainer's philosophical argument.

## Relationship to the propositional encoding

| | Propositional (canonical) | Typed (this module) |
|---|---|---|
| `IsNothing` type | `Prop` | `Type u` |
| Q1 conclusion | `¬ IsNothing` | `α → False` (strictly stronger) |
| GPN-strong proof | `fun _ _ => pred` (syntactically inert) | composes Q1 with structural emptiness |
| Distinguishing structure | abstract schema `∀ S, ...` | predicate with yes/no witnesses |
| Maps to maintainer's argument | abstract universal | direct structural derivation |

The two encodings are not equivalent in logical strength: the typed Q1
implies the propositional Q1 (instantiate at appropriate universe), but
not conversely.

## Open extensions

A genuinely deep verification would go further:

- Add **levels** of distinguishing structure (predicates, predicates-on-predicates,
  …) to capture the infinity-categorical iteration the framework class
  predicts.
- The positive form — Q1's conclusion as the inhabited undifferentiated
  sink rather than emptiness — is `RET.Philosophy.Q1ImpossibilityOfAbsencePositive`.
- Prove that any nonempty type admits *some* distinguishing structure
  (witness: take any non-trivial predicate). This converts the contrapositive
  of GPN-strong into a positive characterization. -/

end RET.Philosophy.Q1ImpossibilityOfAbsenceTyped
