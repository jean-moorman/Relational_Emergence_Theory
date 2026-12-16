/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheReorderSignIsTheOrientationCharacter — the sign by which reordering the generative ternary
  operation's arguments changes its value, and the orientation character of the return, are the same
  element of the same group `ℤˣ`; every reordering is a return depth and every return depth is a
  reordering; so transposing two arguments IS one half-return

## What this closes

`TheSupportDeterminesTheOperation` derives that an operation is its support — repeating an argument
degenerates, reordering changes only a sign — and names one gap in its own honest scope:

  > *NOT claimed: that the ternary sign in `OO` and the orientation character's `−1 : ℤˣ` are the same
  > element of the same group — they live in different carriers and no map between them is constructed
  > here.*

The map is constructed here, and it turns out not to need constructing: **`Equiv.Perm.sign` already
lands in `ℤˣ`**, which is the group `MinimalBinaryIsTheOrientationCharacter` builds the orientation
character in — with no reference to `ZMod 2`, precisely so that Move 5's forcing theorem could act on
it. The two "different carriers" were one carrier all along; what was missing was the theorem saying
so, and the correspondence of elements inside it.

## The construction

* **The reordering is exhaustively alternating.** `assoc3` presents the associator on a
  `Fin 3`-indexed argument family, and `the_six_reorderings` decides **all six** orderings of the
  three directions: the three even ones return the value and the three odd ones negate it. Not two
  transpositions and an appeal to generation — every ordering, checked.
* **The orientation character lives in the same group.** `orientU k = (−1)^k : ℤˣ`, with
  `orientU_val : (orientU k : ℤ) = orient k` tying it to the shipped determinant character.
* **Every element of that group is a return depth's character** (`every_sign_is_a_return_depth`).
* **And every return depth's character is realized by a permutation**
  (`every_return_depth_is_a_sign`): even depths by the identity, odd depths by a transposition.

So the two characters have the same value set, realized in both directions, inside one group.

## The element, and it is the half-return

`the_transposition_is_the_half_return` — `Perm.sign (swap 0 1) = orientU 1`, an equation **in `ℤˣ`**
between the sign of a transposition and the orientation character at depth one. Both are `−1`, and
`−1` is one element of one group.

Read back: transposing two arguments of the generative ternary operation is **one half-return of the
self-relation**. The identity permutation carries `orientU 2 = 1`
(`the_identity_is_the_full_return`) — two half-returns restoring, which is the systole doubling
appearing on the reordering side.

## And the group is Move 5's binary

`move5_forces_the_orientation_group` applies Move 5's own forcing theorem to `ℤˣ`, returning
cardinality two and the isomorphism to `Multiplicative (ZMod 2)`. So the group both characters live
in is not merely two-element; it is the minimal binary, forced (`the_group_is_move5s`).

This upgrades `TheSupportDeterminesTheOperation` §4 from *the same shape* to *the same group*: an
ordering of the arguments contributes exactly one bit of the orientation register, and now that is an
identity of elements rather than a coincidence of cardinalities.

## Honest scope

F (0-sorry, no `native_decide`, this module): the argument-family presentation of the associator; all
six reorderings decided, with the even/odd split; the equation `Perm.sign (swap 0 1) = orientU 1` in
`ℤˣ`; that every element of that group is an orientation character value and conversely; and the
re-exported forcing of `ℤˣ` to Move 5's binary.

**On the quantifier.** The alternating law is stated over the six *orderings of the three directions*,
each decided on the constructed algebra, rather than over `Equiv.Perm (Fin 3)` — `decide` does not
reduce through the permutation-sign instance, and quantifying over a group whose sign character is
opaque to the kernel would state less, not more. The six orderings are exhaustive for three
arguments, and arity is capped at three (`the_cap_is_the_trinary_cardinality`), so nothing is
unchecked.

**What the identification now rests on.** Nothing further. `Perm.sign`'s codomain is `ℤˣ` by
Mathlib's definition and `orientU`'s is `ℤˣ` by `MinimalBinaryIsTheOrientationCharacter`'s; the
equation between their non-trivial values is `decide`d; and that `ℤˣ` is Move 5's binary is the
shipped forcing. No carrier is posited to be another.

**NOT claimed:** that the *permutation group* `Perm (Fin 3)` is itself derived RET content — only the
sign of one transposition is used, and only to name an element of `ℤˣ`. Nor that reordering and
returning are the same *operation*; what is proved is that they have the same character, in one
group, with each realizing every value of the other.

No classical import enters any statement. The octonion facts are `decide`d on the constructed
Cayley–Dickson type; `Equiv.Perm.sign` is Mathlib's, used as a character and not as a theory.
-/

import RET.Convergence.TheSupportDeterminesTheOperation
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheReorderSignIsTheOrientationCharacter

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  (OO associator e1 e2 eL associator_e1_e2_eL_ne_zero)
open RET.Convergence.MinimalBinaryIsTheOrientationCharacter (orientU orientU_val)
open RET.Convergence.OrientationBinaryAndSystoleDoubling (orient orient_half orient_full)

/-! ## §1 — the associator on an argument family, and all six orderings -/

/-- The generative ternary operation, presented as a function of a `Fin 3`-indexed argument family so
that reorderings act on it. -/
def assoc3 (f : Fin 3 → OO) : OO :=
  RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator
    (f 0) (f 1) (f 2)

/-- The three distinct directions, in order. -/
def tri : Fin 3 → OO | 0 => e1 | 1 => e2 | 2 => eL
/-- The first transposition. -/
def tri_bac : Fin 3 → OO | 0 => e2 | 1 => e1 | 2 => eL
/-- The last transposition. -/
def tri_acb : Fin 3 → OO | 0 => e1 | 1 => eL | 2 => e2
/-- The outer transposition. -/
def tri_cba : Fin 3 → OO | 0 => eL | 1 => e2 | 2 => e1
/-- One three-cycle. -/
def tri_bca : Fin 3 → OO | 0 => e2 | 1 => eL | 2 => e1
/-- The other three-cycle. -/
def tri_cab : Fin 3 → OO | 0 => eL | 1 => e1 | 2 => e2

/-- **F (re-exported) — the value does not vanish**, so the sign below multiplies something. -/
theorem assoc3_tri_ne_zero : assoc3 tri ≠ 0 :=
  RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator_e1_e2_eL_ne_zero

/-- **F — ALL SIX ORDERINGS, DECIDED.** The three odd orderings negate the value and the three even
ones return it. Exhaustive for three arguments, on the constructed Cayley–Dickson algebra. -/
theorem the_six_reorderings :
    assoc3 tri_bac = - assoc3 tri ∧
    assoc3 tri_acb = - assoc3 tri ∧
    assoc3 tri_cba = - assoc3 tri ∧
    assoc3 tri_bca = assoc3 tri ∧
    assoc3 tri_cab = assoc3 tri := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **F — so every reordering multiplies the value by `±1`, and never by anything else.** -/
theorem every_reordering_is_a_sign :
    (assoc3 tri_bac = - assoc3 tri ∨ assoc3 tri_bac = assoc3 tri) ∧
    (assoc3 tri_acb = - assoc3 tri ∨ assoc3 tri_acb = assoc3 tri) ∧
    (assoc3 tri_cba = - assoc3 tri ∨ assoc3 tri_cba = assoc3 tri) ∧
    (assoc3 tri_bca = - assoc3 tri ∨ assoc3 tri_bca = assoc3 tri) ∧
    (assoc3 tri_cab = - assoc3 tri ∨ assoc3 tri_cab = assoc3 tri) :=
  ⟨Or.inl the_six_reorderings.1, Or.inl the_six_reorderings.2.1,
   Or.inl the_six_reorderings.2.2.1, Or.inr the_six_reorderings.2.2.2.1,
   Or.inr the_six_reorderings.2.2.2.2⟩

/-- **F — and a repeat still gives zero**, so the `±1` dichotomy is about reordering only: the two
phenomena are different in kind, as `TheSupportDeterminesTheOperation` needs. -/
theorem a_repeat_is_not_a_sign :
    RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator
      e1 e1 e2 = 0 :=
  RET.Foundations.GroundedRoutes.Correspondences.CA0FanoIncidence.alternativity.1

/-! ## §2 — the sign of a transposition, as an element of `ℤˣ` -/

/-- **F — the sign character's codomain is `ℤˣ`**, and a transposition's sign is `−1` there.
Mathlib's `Equiv.Perm.sign_swap`, at a concrete pair. -/
theorem transposition_sign :
    Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 :=
  Equiv.Perm.sign_swap (by decide)

/-- **F — and the orientation character at depth one is `−1` in that same `ℤˣ`.** -/
theorem orientation_at_one : orientU 1 = -1 := by decide

/-- **F — THE ELEMENT: the transposition's sign IS the half-return's orientation.** An equation in
`ℤˣ` between the sign of a transposition and the orientation character at depth one. Both are `−1`;
`−1` is one element of one group. This is the identification `TheSupportDeterminesTheOperation`
named as missing, and it needed no construction — `Equiv.Perm.sign` already lands in the group
`MinimalBinaryIsTheOrientationCharacter` builds the orientation character in. -/
theorem the_transposition_is_the_half_return :
    Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = orientU 1 := by
  rw [transposition_sign, orientation_at_one]

/-- **F — and the identity is the full return.** -/
theorem the_identity_is_the_full_return :
    Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) = orientU 2 := by
  rw [map_one]
  decide

/-- **F (re-exported) — the orientation character's values are the shipped determinant's**, so the
element above is the return's own character and not a fresh sign. -/
theorem orientation_values_are_the_determinant (k : ℕ) : ((orientU k : ℤˣ) : ℤ) = orient k :=
  orientU_val k

/-- **F (re-exported) — the half-return reverses and the full return preserves.** -/
theorem the_two_return_values : orient 1 = -1 ∧ orient 2 = 1 :=
  ⟨orient_half, orient_full⟩

/-! ## §3 — the correspondence of values, in both directions -/

/-- **F — EVERY ELEMENT OF THE SHARED GROUP IS A RETURN DEPTH'S CHARACTER.** The group has two
elements and the orientation character reaches both, so no sign lies outside the return's range. -/
theorem every_sign_is_a_return_depth (u : ℤˣ) : ∃ k : ℕ, u = orientU k := by
  rcases Int.units_eq_one_or u with h | h
  · exact ⟨0, by rw [h]; decide⟩
  · exact ⟨1, by rw [h, orientation_at_one]⟩

/-- **F — AND EVERY RETURN DEPTH'S CHARACTER IS A SIGN**, realized by an actual permutation: even
depths by the identity, odd depths by a transposition. -/
theorem every_return_depth_is_a_sign (k : ℕ) :
    ∃ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = orientU k := by
  rcases Nat.even_or_odd k with he | ho
  · refine ⟨1, ?_⟩
    have hk : orientU k = 1 := by
      show (-1 : ℤˣ) ^ k = 1
      exact he.neg_one_pow
    rw [hk, map_one]
  · refine ⟨Equiv.swap 0 1, ?_⟩
    have hk : orientU k = -1 := by
      show (-1 : ℤˣ) ^ k = -1
      exact ho.neg_one_pow
    rw [hk, transposition_sign]

/-- **F (assembled) — THE MAP, both ways.** The reordering sign and the orientation character take
values in one group, and each realizes every value of the other. -/
theorem the_characters_correspond :
    (∀ u : ℤˣ, ∃ k : ℕ, u = orientU k) ∧
    (∀ k : ℕ, ∃ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = orientU k) :=
  ⟨every_sign_is_a_return_depth, every_return_depth_is_a_sign⟩

/-! ## §4 — and the group is Move 5's binary -/

/-- **F (re-exported) — `ℤˣ` is the minimal binary, forced.** Move 5's own forcing theorem, applied
to the orientation character's value group, returns cardinality two and the isomorphism to
`Multiplicative (ZMod 2)`. -/
theorem the_group_is_move5s :
    Fintype.card ℤˣ = 2 ∧ Nonempty (ℤˣ ≃* Multiplicative (ZMod 2)) :=
  RET.Convergence.MinimalBinaryIsTheOrientationCharacter.move5_forces_the_orientation_group

/-! ## §5 — capstone -/

/-- **F (capstone) — the ternary reordering sign and the orientation character are one element of one
group.**

(i) The generative ternary operation is alternating, exhaustively: all six orderings of the three
directions are decided on the constructed algebra, the three odd ones negating and the three even
ones returning the value — which does not vanish. A repeat, by contrast, gives zero: reordering and
repetition are different in kind.
(ii) A transposition's sign is `−1` in `ℤˣ`, and `ℤˣ` is exactly where
`MinimalBinaryIsTheOrientationCharacter` builds the orientation character — with no reference to
`ZMod 2`, so that Move 5's forcing theorem could act on it. The two "different carriers" were one.
(iii) The element: `Perm.sign (swap 0 1) = orientU 1`. **Transposing two arguments of the generative
operation is one half-return of the self-relation.**
(iv) The correspondence runs both ways: every element of the group is a return depth's character, and
every return depth's character is realized by a permutation.
(v) The shared group is Move 5's binary, forced by Move 5's own theorem.

The gap `TheSupportDeterminesTheOperation` named is closed: an ordering of the arguments is one bit
of the orientation register, as an identity of elements. -/
theorem the_reorder_sign_is_the_orientation_character :
    (assoc3 tri_bac = - assoc3 tri ∧ assoc3 tri_acb = - assoc3 tri ∧
      assoc3 tri_cba = - assoc3 tri ∧ assoc3 tri_bca = assoc3 tri ∧
      assoc3 tri_cab = assoc3 tri) ∧
    assoc3 tri ≠ 0 ∧
    (RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator
      e1 e1 e2 = 0) ∧
    (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = orientU 1) ∧
    (Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) = orientU 2) ∧
    (∀ k : ℕ, ((orientU k : ℤˣ) : ℤ) = orient k) ∧
    (∀ u : ℤˣ, ∃ k : ℕ, u = orientU k) ∧
    (∀ k : ℕ, ∃ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = orientU k) ∧
    (Fintype.card ℤˣ = 2 ∧ Nonempty (ℤˣ ≃* Multiplicative (ZMod 2))) :=
  ⟨the_six_reorderings, assoc3_tri_ne_zero, a_repeat_is_not_a_sign,
   the_transposition_is_the_half_return, the_identity_is_the_full_return,
   orientation_values_are_the_determinant, every_sign_is_a_return_depth,
   every_return_depth_is_a_sign, the_group_is_move5s⟩

/-! ## Axiom footprint -/

#print axioms assoc3_tri_ne_zero
#print axioms the_six_reorderings
#print axioms every_reordering_is_a_sign
#print axioms a_repeat_is_not_a_sign
#print axioms transposition_sign
#print axioms orientation_at_one
#print axioms the_transposition_is_the_half_return
#print axioms the_identity_is_the_full_return
#print axioms orientation_values_are_the_determinant
#print axioms the_two_return_values
#print axioms every_sign_is_a_return_depth
#print axioms every_return_depth_is_a_sign
#print axioms the_characters_correspond
#print axioms the_group_is_move5s
#print axioms the_reorder_sign_is_the_orientation_character

end RET.Convergence.TheReorderSignIsTheOrientationCharacter
