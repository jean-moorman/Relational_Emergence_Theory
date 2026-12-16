/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Philosophy.Q2Undifferentiated — Tier-3 typed encoding of Q2

Formalizes Q2 — *Nothing as Undifferentiated Relation* — at the type level.
The positive characterization "undifferentiated" is encoded as
`Subsingleton α`; the derivation route is via the absence of distinguishing
structure rather than modal vocabulary.

## Decoding to WS1 Q2

The original Q2 (Research Guide Part I and WS1 Sessions 1–6) argues that
the positive characterization of Nothing that survives reflection is
*undifferentiated relation*: in a state where no features are
distinguished, no relation has been reduced from the space of possible
relations; every relation remains possible because none has been actualized.

The typed encoding formalizes this directly. "Undifferentiated" becomes
the type-theoretic claim that α has no internal structure to support
distinction: all inhabitants are equal (`Subsingleton α`). The derivation
route is contrapositive: if α had two distinct inhabitants, they would
witness a distinguishing structure (the predicate "equals x"), and so α
would be differentiated.

Composing this with L12's typed Q1 chain (Privation + Predication ⟹ α
empty), we get the full Q2 derivation at the type level.

## Encoding

The encoded fragment maps the philosophical move as follows:

* `IsUndifferentiated α : Prop := Subsingleton α` — Q2's positive
  characterization at the type level.
* `Q2_no_DS_implies_Undifferentiated` — the contrapositive route: if no
  distinguishing structure on α exists, α is undifferentiated.
* `Q2_distinct_inhabitants_give_DS` — the constructive direction: distinct
  inhabitants yield a distinguishing structure on α (the predicate
  "equals x").
* `Q2_from_Q1` — composing with L12's `GPNStrong_typed`: under typed
  Privation + Predication, α is undifferentiated.
* `Q2_from_no_DS` — direct: under no distinguishing structure, α is
  undifferentiated.

## R-α discipline

This module ships with **0 `sorry`** and **0 framework-internal axioms**.
Uses only Lean core + universe polymorphism. No Mathlib4 imports required.

## References

* `00_RESEARCH_GUIDE.md` Part I — *Nothing as Undifferentiated Relation* (Q2).
* `WS1_findings.md` Sessions 1–6 — Q2 derivation.
* `RET.Philosophy.Q1ImpossibilityOfAbsenceTyped` (L12) — typed Q1
  providing `Feature`, `Privation`, `Predication`, `DistinguishingStructure`,
  and `GPNStrong_typed`.
-/

import RET.Philosophy.Q1ImpossibilityOfAbsenceTyped

namespace RET.Philosophy.Q2Undifferentiated

open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped

universe u

/-! ## Undifferentiated — Q2's positive characterization at type level -/

/-- A type is **undifferentiated** if it has no internal structure that
distinguishes inhabitants: all inhabitants are equal. This is the typed
formal analog of Q2's positive characterization. -/
def IsUndifferentiated (α : Type u) : Prop := Subsingleton α

/-! ## The constructive direction: distinct inhabitants yield a
distinguishing structure -/

/-- **Distinct inhabitants yield a distinguishing structure.** If `α` has
two distinct inhabitants `x ≠ y`, the predicate "equals `x`" is a
distinguishing structure on `α`: `x` is in the "yes" group (`x = x`), `y`
is in the "no" group (`y ≠ x`).

This is the constructive content underwriting Q2: differentiation forces
distinguishing structure. -/
def Q2_distinct_inhabitants_give_DS {α : Type u} {x y : α} (hne : x ≠ y) :
    DistinguishingStructure α where
  predicate := fun z => z = x
  yes_witness := ⟨x, rfl⟩
  no_witness := ⟨y, fun heq => hne heq.symm⟩

/-! ## The contrapositive: no distinguishing structure ⟹ undifferentiated -/

/-- **Q2 (typed, contrapositive form).** If no distinguishing structure
on `α` exists, then `α` is undifferentiated (`Subsingleton α`).

Proof: contrapositive. If α had two distinct inhabitants, they would
construct a DS via `Q2_distinct_inhabitants_give_DS`, contradicting the
hypothesis.

**Note (classical reasoning).** Unlike L10 + L12 which ship intuitionistic
proofs, this contrapositive route requires classical reasoning
(`Classical.byContradiction`) — refuting `x ≠ y` to derive `x = y` is
not constructive for an arbitrary type. For a fully intuitionistic
derivation of Q2, see `Q2_vacuous` below, which routes through L12's
typed Q1 (emptiness implies subsingleton vacuously). -/
theorem Q2_no_DS_implies_Undifferentiated (α : Type u)
    (h : ¬ Nonempty (DistinguishingStructure α)) :
    IsUndifferentiated α :=
  ⟨fun _ _ => Classical.byContradiction
    (fun hne => h ⟨Q2_distinct_inhabitants_give_DS hne⟩)⟩

/-! ## Q2 from typed Q1 — composing with L12's GPNStrong_typed

Under typed Privation + Predication, L12's `GPNStrong_typed` gives no
distinguishing structure on α. Composing with `Q2_no_DS_implies_Undifferentiated`
yields Q2 directly. -/

/-- **Q2 (typed, from Q1's premises).** Under typed Privation + Predication,
α is undifferentiated. This is the full Q2 derivation at the type level,
composing L12's GPN-strong-typed result with the contrapositive route. -/
theorem Q2_from_Q1 (α : Type u)
    (priv : Privation α) (pred : Predication α) :
    IsUndifferentiated α :=
  Q2_no_DS_implies_Undifferentiated α (GPNStrong_typed α priv pred)

/-! ## Alternative — Q2 directly from emptiness

Since L12's typed Q1 concludes `α → False`, α is empty, which trivially
implies `Subsingleton α`. This is the "vacuous" route to Q2. -/

/-- **Q2 (typed, vacuous route).** Under typed Privation + Predication,
α is empty, hence trivially undifferentiated. -/
theorem Q2_vacuous (α : Type u)
    (priv : Privation α) (pred : Predication α) :
    IsUndifferentiated α := by
  have h : α → False := Q1 α priv pred
  exact ⟨fun x _ => (h x).elim⟩

/-! ## Witness models -/

/-- Unit is undifferentiated. -/
example : IsUndifferentiated Unit := ⟨fun _ _ => rfl⟩

/-- Empty is undifferentiated vacuously. -/
example : IsUndifferentiated Empty := ⟨fun a _ => a.elim⟩

/-- Bool is NOT undifferentiated — it has two distinct inhabitants. -/
example : ¬ IsUndifferentiated Bool := by
  intro h
  exact Bool.noConfusion (h.elim true false)

/-! ## Decoding remark

The typed Q2 encoding's faithfulness rests on:

1. **Subsingleton as the typed analog of "undifferentiated."**
   `Subsingleton α` says all inhabitants are equal — there is no internal
   distinction. This is the type-theoretic formal capture of Q2's
   "undifferentiated relation" without committing to modal vocabulary.

2. **Constructive direction (distinct ⟹ DS).** The proof
   `Q2_distinct_inhabitants_give_DS` is constructive: given distinct
   inhabitants, it builds an explicit distinguishing predicate. The
   predicate "equals x" is the canonical witness.

3. **Two derivation routes.** Q2 follows from Q1 either via the
   contrapositive (no DS ⟹ undifferentiated; L12's GPNStrong_typed
   supplies "no DS") or via emptiness (Q1 ⟹ α empty ⟹ trivially
   subsingleton). Both routes are formalized; both ship at 0 sorry.

4. **GPN-strong consistency.** Q2 derives from Predication via GPN-strong,
   completing the 2026-05-10 refactor's layering: Predication is the
   sole philosophical primitive, and Q2 (like Q1, GPN-strong, Q3, Move 4,
   Move 5) is a derived theorem.

## Relation to L13 (Q3)

L13 formalizes Q3 under `[Subsingleton α]` as a typeclass hypothesis.
L14 (this module) derives `Subsingleton α` from Privation + Predication.
Composing L14 with L13: under Privation + Predication, self-relation is
unique and equals identity. This composition is not explicitly stated as
a theorem in this module (to keep modules focused), but follows
immediately from `Q2_from_Q1` and L13's `Q3_self_relation_is_identity`. -/

end RET.Philosophy.Q2Undifferentiated
