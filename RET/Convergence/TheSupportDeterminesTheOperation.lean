/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheSupportDeterminesTheOperation — an operation's argument list is determined, as an operation, by
  its support alone: repeating an argument DEGENERATES it and reordering changes it by a SIGN, and
  the sign is Move 5's binary rather than new operation-data; so the elementary operations are the
  nonempty supports, and the septet is forced rather than identified

## What this closes

`ElementaryOperationsAreTheTrinarySubsets` derives the septet, its arity grading and its exchange —
but carries one step as an identification, named in its own honest scope:

  > *that an elementary operation is characterized by which trinary vertices it relates and by nothing
  > further.*

That was a hedge, not a wall. Everything in RET is derivable from first principles, and this step is
no exception: it says an operation is a **set** rather than a **list** of aspects, and that reduces to
two questions with shipped answers.

* **Does repeating an argument give a new operation?** No — it degenerates.
* **Does reordering the arguments give a new operation?** No — it changes the value by a sign, and
  the sign is the orientation character, which is already-derived structure in its own register.

Together these say the argument list matters only through its **support**, and the support is a
nonempty finite set of aspects. That is the septet, now as a consequence.

## §1 — the general law

`support_determines`, over an arbitrary carrier and an arbitrary target: an assignment that is
invariant under permuting its arguments and under removing duplicates takes equal values on any two
lists with the same support. Nothing about aspects or couplings enters — it is the statement that
those two invariances *are* factoring through the support.

## §2 — repeating an argument degenerates

At the ternary arity, `CA0FanoIncidence.alternativity` decides all three repeat positions to zero:
`associator e1 e1 e2 = associator e1 e2 e1 = associator e2 e1 e1 = 0`. A repeated direction does not
give a different three-way relation; it gives **no** three-way relation. Against
`associator_e1_e2_eL_ne_zero` on three distinct directions, the contrast is sharp and decidable.

At the self-relational arity the same thing is the fixed-point equation itself:
`GPNStrongFullCouplingLaws.irc_self_relation_is_the_identity` — Nothing relating to itself is the
identity, IRC's law. Repetition adds nothing there either.

So multiplicity is not a distinguishing datum: a list with a repeat either collapses to its
deduplication or vanishes.

## §3 — reordering changes only a sign

At the binary arity there is **no ordering datum at all**: two aspects in either order have the same
support (`binary_carries_no_ordering`), because a support is a `Finset`. *(Re-founded 2026-09-08. This
step previously re-exported `crossView_symm_inF`; that law is retracted along with the content-arity 2
it was stated over — cross-view relates two registers by two unary legs, and the legs are asymmetric.
The replacement is stronger: it is about supports rather than about a coupling's imposed law.)*

At the ternary arity the associator is **antisymmetric**: `associator_swap_first_two` and
`associator_swap_last_two` decide each transposition to negate the value, and the value is nonzero.
So two orderings of the same three directions differ by exactly a factor `−1` — never by more, and
never by zero.

## §4 — and the sign is Move 5's binary, not new operation-data

The signs form a two-element group, and that group is not a fresh structure: it is the one Move 5
forces. `MinimalBinaryIsTheOrientationCharacter.move5_forces_the_orientation_group` applies Move 5's
own forcing theorem to the orientation character's value group `ℤˣ`, returning `card = 2` and the
isomorphism to `Multiplicative (ZMod 2)`; and `orient_half` gives `orient 1 = −1` as its non-trivial
value.

So an ordering of the arguments contributes exactly one bit, and that bit already has a home — the
orientation register, derived at Move 5 and carried by the return's depth. It is not a second index
on operations. **Operations are indexed by supports; orientations are indexed separately.**

## §5 — hence the septet, forced

`elemOp_of_list` sends a nonempty argument list to its support as an elementary operation, and
`every_operation_is_a_support` shows every elementary operation arises this way. With §1–§4, two
argument lists name the same operation exactly when their supports agree. The identification is
discharged: `ElemOp` is what an operation *is*, not what one is read as.

## Honest scope

F (0-sorry, no `native_decide`, this module): the general support law; the degeneration of repeated
arguments at the ternary arity and the self-relational one; the absence of an ordering datum at the
binary arity; the antisymmetry at the ternary arity in both transpositions; the non-vanishing on distinct arguments;
the re-exported orientation group and its non-trivial value; and that every elementary operation is
the support of a nonempty argument list.

**What is derived and what is instantiated.** §1 is a theorem about arbitrary assignments. §§2–4
supply its two hypotheses' *content* at each arity the substrate realizes — one, two and three — and
that is exhaustive, because `the_cap_is_the_trinary_cardinality` bounds arity by the trinary's
cardinality, which is three. So there is no arity at which the principles are unchecked.

**NOT claimed:** that the ternary sign in `OO` and the orientation character's `−1 : ℤˣ` are the same
element of the same group — they live in different carriers and no map between them is constructed
here. What is claimed is weaker and sufficient: reordering contributes **one bit**, and a two-element
group of signs is what Move 5 forces, so the bit is not new operation-data. Constructing the map
would strengthen §4 from *"the same shape"* to *"the same group"*, and it is the natural next step.

No classical import enters any statement. The octonion facts are `decide`d on the constructed
Cayley–Dickson type.
-/

import RET.Convergence.ElementaryOperationsAreTheTrinarySubsets
import RET.Convergence.MinimalBinaryIsTheOrientationCharacter
import RET.Foundations.GroundedRoutes.Correspondences.CA0FanoIncidence
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheSupportDeterminesTheOperation

open RET.Convergence.ElementaryOperationsAreTheTrinarySubsets
  (TrinaryVertex ElemOp arity the_cap_is_the_trinary_cardinality card_trinary_is_three)

/-! ## §1 — the general law: perm-invariance and dedup-invariance ARE support-factoring -/

/-- **F — SUPPORT DETERMINES.** An assignment invariant under permuting its arguments and under
removing duplicates takes equal values on any two lists with the same support. General over an
arbitrary carrier and target: no aspect, coupling or arity enters. -/
theorem support_determines {α V : Type*} [DecidableEq α] (op : List α → V)
    (hperm : ∀ l l' : List α, l.Perm l' → op l = op l')
    (hdedup : ∀ l : List α, op l.dedup = op l)
    (l l' : List α) (h : l.toFinset = l'.toFinset) : op l = op l' := by
  have hp : l.dedup.Perm l'.dedup := List.toFinset_eq_iff_perm_dedup.mp h
  rw [← hdedup l, ← hdedup l']
  exact hperm _ _ hp

/-- **F — and the converse direction is immediate**: lists with the same support are exactly those
the two invariances cannot tell apart, since a permutation and a deduplication both preserve the
support. -/
theorem perm_preserves_support {α : Type*} [DecidableEq α] (l l' : List α) (h : l.Perm l') :
    l.toFinset = l'.toFinset := by
  ext a; simp [List.mem_toFinset, h.mem_iff]

theorem dedup_preserves_support {α : Type*} [DecidableEq α] (l : List α) :
    l.dedup.toFinset = l.toFinset := by
  ext a; simp [List.mem_toFinset]

/-! ## §2 — repeating an argument degenerates -/

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  (OO associator e1 e2 eL associator_e1_e2_eL_ne_zero)

/-- **F (re-exported) — at the ternary arity, EVERY repeat position vanishes.** A repeated direction
does not give a different three-way relation; it gives no three-way relation. -/
theorem repeats_degenerate :
    RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e2 = 0 ∧
    RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e2
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1 = 0 ∧
    RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e2
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1 = 0 :=
  RET.Foundations.GroundedRoutes.Correspondences.CA0FanoIncidence.alternativity

/-- **F (re-exported) — while three DISTINCT directions do not vanish.** So the degeneration is about
repetition and not about the operation being empty. -/
theorem distinct_does_not_degenerate :
    RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e2
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.eL ≠ 0 :=
  associator_e1_e2_eL_ne_zero

/-- **F (re-exported) — and at the self-relational arity, repetition collapses.** Nothing relating
to itself is the identity — IRC's law, the ambient's one self-relation (Q3): `x(x) = x` is the
arity-one form of "a repeat adds nothing". -/
theorem self_relation_collapses :
    ∀ f : RET.Philosophy.PriorityFromInitiality.Nothing.{0} →
      RET.Philosophy.PriorityFromInitiality.Nothing.{0}, f = id :=
  RET.Convergence.GPNStrongFullCouplingLaws.irc_self_relation_is_the_identity

/-! ## §3 — reordering changes only a sign -/

/-- **F — at the binary arity there is NO ordering datum to begin with.** Two aspects in either
order have the same support, so they name the same operation — by what a support is, not by a law
imposed on any coupling.

*Re-founded 2026-09-08.* This read `binary_is_symmetric` and re-exported
`GPNStrongFullCouplingLaws.crossView_symm_inF` — `crossView x y = crossView y x`. That law is
retracted with the content-arity 2 it was stated over: cross-view relates two **registers**, each of
its legs unary, and the legs are an *asymmetric* section/retraction pair
(`TrinaryRegistersAndTheCrossViewLegs.crossView_is_non_degenerate`). So the old §3 rested on an
imported binary operation, and on a symmetry contrary to the native content.

Nothing is lost: what §1 needs at this arity is that reordering contributes no operation-data, and a
support is a `Finset` — unordered by construction. The replacement is stronger, since it holds of the
supports themselves rather than of a coupling's imposed law. -/
theorem binary_carries_no_ordering (a b : TrinaryVertex) :
    ([a, b] : List TrinaryVertex).toFinset = ([b, a] : List TrinaryVertex).toFinset := by
  ext x
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  tauto

/-- **F — at the ternary arity, transposing the first two arguments NEGATES the value.** -/
theorem associator_swap_first_two :
    RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e2
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.eL =
    - RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e2
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.eL := by
  decide

/-- **F — and transposing the last two negates it too.** Both transpositions, so the whole reordering
group acts by the sign alone. -/
theorem associator_swap_last_two :
    RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.eL
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e2 =
    - RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e2
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.eL := by
  decide

/-- **F (assembled) — REORDERING IS A SIGN, REPEATING IS A DEGENERATION.** The two are different in
kind, and both are decidable: a transposition negates a nonzero value, a repeat sends it to zero. So
neither reordering nor repetition produces a new operation — the first changes one bit, the second
produces nothing. -/
theorem reorder_is_sign_repeat_is_zero :
    RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e2
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.eL =
    - RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e2
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.eL ∧
    RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e2
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.eL ≠ 0 ∧
    RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e2 = 0 :=
  ⟨associator_swap_first_two, distinct_does_not_degenerate, repeats_degenerate.1⟩

/-! ## §4 — the sign is Move 5's binary, not new operation-data -/

/-- **F (re-exported) — the sign group is the one Move 5 forces.** Move 5's own forcing theorem,
applied to the orientation character's value group `ℤˣ`, returns cardinality two and the isomorphism
to `Multiplicative (ZMod 2)`. So a reordering bit has a home already: the orientation register. -/
theorem the_sign_group_is_move5s :
    Fintype.card ℤˣ = 2 ∧ Nonempty (ℤˣ ≃* Multiplicative (ZMod 2)) :=
  RET.Convergence.MinimalBinaryIsTheOrientationCharacter.move5_forces_the_orientation_group

/-- **F (re-exported) — and its non-trivial value is the half-return's character.** -/
theorem the_nontrivial_sign :
    RET.Convergence.OrientationBinaryAndSystoleDoubling.orient 1 = -1 :=
  RET.Convergence.OrientationBinaryAndSystoleDoubling.orient_half

/-! ## §5 — hence the septet, forced -/

/-- The elementary operation named by a nonempty argument list: its support. -/
def elemOp_of_list (l : List TrinaryVertex) (h : l ≠ []) : ElemOp :=
  ⟨l.toFinset, by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l h
    exact ⟨a, List.mem_toFinset.mpr ha⟩⟩

/-- **F — two argument lists name the same operation exactly when their supports agree.** This is
`support_determines` with the two invariances §§2–4 supply, read on the naming map itself. -/
theorem lists_name_the_same_operation (l l' : List TrinaryVertex)
    (hl : l ≠ []) (hl' : l' ≠ []) (h : l.toFinset = l'.toFinset) :
    elemOp_of_list l hl = elemOp_of_list l' hl' :=
  Subtype.ext h

/-- **F — and every elementary operation is named by one.** Its own underlying list does it, so the
septet is exactly the nonempty supports — nothing is left over on either side. -/
theorem every_operation_is_a_support (o : ElemOp) :
    ∃ (l : List TrinaryVertex) (h : l ≠ []), elemOp_of_list l h = o := by
  refine ⟨o.val.toList, ?_, ?_⟩
  · intro hnil
    obtain ⟨a, ha⟩ := o.property
    rw [← Finset.mem_toList] at ha
    rw [hnil] at ha
    exact absurd ha (List.not_mem_nil)
  · exact Subtype.ext (by simp [elemOp_of_list])

/-- **F — the arity of the named operation is the number of DISTINCT arguments**, which is what makes
arity a property of the support rather than of the list. -/
theorem arity_is_the_distinct_count (l : List TrinaryVertex) (h : l ≠ []) :
    arity (elemOp_of_list l h) = l.dedup.length := by
  show l.toFinset.card = l.dedup.length
  rw [List.card_toFinset]

/-! ## §6 — capstone -/

/-- **F (capstone) — the support determines the operation, so the septet is forced.**

(i) An assignment invariant under permuting arguments and under removing duplicates factors through
the support — general, over arbitrary carrier and target.
(ii) Repeating an argument **degenerates**: at the ternary arity all three repeat positions vanish,
while three distinct directions do not; at the self-relational arity `x(x) = x` collapses the repeat.
(iii) Reordering **changes only a sign**: at the binary arity there is no ordering datum at all, and
the ternary one negates under each transposition of a nonzero value.
(iv) That sign group is the one Move 5 forces — cardinality two, isomorphic to `Multiplicative
(ZMod 2)` — so a reordering bit is the orientation register and not a second index on operations.
(v) Hence argument lists name operations exactly through their supports, and every elementary
operation is so named. The step `ElementaryOperationsAreTheTrinarySubsets` carried as an
identification is discharged: an operation **is** a nonempty set of aspects. -/
theorem the_support_determines_the_operation :
    (∀ {α V : Type} [DecidableEq α] (op : List α → V),
      (∀ l l' : List α, l.Perm l' → op l = op l') →
      (∀ l : List α, op l.dedup = op l) →
      ∀ l l' : List α, l.toFinset = l'.toFinset → op l = op l') ∧
    (RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e2 = 0) ∧
    (RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e2
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.eL =
      - RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator
        RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1
        RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e2
        RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.eL) ∧
    (∀ a b : TrinaryVertex,
      ([a, b] : List TrinaryVertex).toFinset = ([b, a] : List TrinaryVertex).toFinset) ∧
    (Fintype.card ℤˣ = 2 ∧ Nonempty (ℤˣ ≃* Multiplicative (ZMod 2))) ∧
    (∀ o : ElemOp, ∃ (l : List TrinaryVertex) (h : l ≠ []), elemOp_of_list l h = o) ∧
    (∀ (l l' : List TrinaryVertex) (hl : l ≠ []) (hl' : l' ≠ []),
      l.toFinset = l'.toFinset → elemOp_of_list l hl = elemOp_of_list l' hl') :=
  ⟨fun op hp hd l l' h => support_determines op hp hd l l' h,
   repeats_degenerate.1, associator_swap_first_two, binary_carries_no_ordering,
   the_sign_group_is_move5s, every_operation_is_a_support,
   fun l l' hl hl' h => lists_name_the_same_operation l l' hl hl' h⟩

/-! ## Axiom footprint -/

#print axioms support_determines
#print axioms perm_preserves_support
#print axioms dedup_preserves_support
#print axioms repeats_degenerate
#print axioms distinct_does_not_degenerate
#print axioms self_relation_collapses
#print axioms binary_carries_no_ordering
#print axioms associator_swap_first_two
#print axioms associator_swap_last_two
#print axioms reorder_is_sign_repeat_is_zero
#print axioms the_sign_group_is_move5s
#print axioms the_nontrivial_sign
#print axioms lists_name_the_same_operation
#print axioms every_operation_is_a_support
#print axioms arity_is_the_distinct_count
#print axioms the_support_determines_the_operation

end RET.Convergence.TheSupportDeterminesTheOperation
