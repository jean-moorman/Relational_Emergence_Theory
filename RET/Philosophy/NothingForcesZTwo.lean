/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Philosophy.NothingForcesZTwo — the headline capstone: the group of permutations of Nothing's two
  legs, and the monoid of the reversal's iterates under composition, are each `ℤ/2` and are isomorphic,
  with no hypothesis

> "Within this formalism, Nothing is the arrow from the initial object to the terminal object, and
> Something emerges from the non-triviality of its stabilized self-relation, whose first non-trivial
> invariant is the group Z/2." — `00_RESEARCH_GUIDE.md` Part IV

The capstone composes three modules:

1. **Nothing is the arrow** `Source → Sink` (`PriorityFromInitiality`): inhabited, with exactly one
   element, whose one self-relation is the identity, and which bears no distinguishing structure.
2. **The legs are the automatic pairs** (`TheTwoLegsAreTheMinimalBinary`): maps out of a type exist at
   every carrier exactly when it is empty and maps into it exactly when it is inhabited, so of the
   arrow's four (end, direction) pairs exactly two are automatic; the legs are those pairs, and
   there are two (`leg_card`).
3. **The table at two is forced** (`TheMinimalGroupLawIsTheReturn`): three cells are the identity law
   and the fourth is the non-identity element composed with itself returning to the identity.

So the group of the legs' permutations has two elements (`nothing_forces_z2_cardinality`) and is
`Multiplicative (ZMod 2)` (`nothing_forces_z2`), by an isomorphism that is unique
(`the_isomorphism_is_unique`). Its non-identity element moves every leg
(`the_other_element_moves_each_leg`).

The traversals — the iterates of the reversal of end and direction among the maps of the legs to
themselves, under composition, with no inverse adjoined — are the identity and the reversal; each
composed with itself is the identity, so they form a two-element group, `ℤ/2` by the forced table
(`nothing_forces_z2_by_traversal`). Reading each traversal as the permutation it is gives an
isomorphism onto the legs' permutation group (`the_traversals_are_the_permutations`). No leg departs
from where it arrives, and the one leg departing from where the forward leg arrives is the return leg
(`TheTwoLegsAreTheMinimalBinary.no_leg_follows_itself`, `the_leg_after_the_forward_leg`).

Every distinction on a carrier of any universe is the legs' distinction carried onto it, and its sides
are the legs (`every_distinction_bears_the_binary`). A group acting faithfully on the legs with an
element moving one is `ℤ/2` as well (`nothing_forces_z2_of_faithful`).
-/

import RET.Philosophy.PriorityFromInitiality
import RET.Philosophy.TheMinimalGroupLawIsTheReturn
import RET.Philosophy.TheTwoLegsAreTheMinimalBinary

namespace RET.Philosophy.NothingForcesZTwo

universe u v

open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped (DistinguishingStructure)
open RET.Philosophy.PriorityFromInitiality
  (Source Sink Nothing nothing_nonempty nothing_self_relation_is_identity
   nothing_bears_no_distinguishing_structure)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary
  (Leg End Dir Automatic automatic_iff forward_leg_is_automatic return_leg_is_automatic leg_card
   legPerm_card legPerm_is_z2 legPerm_ne_one_moves_each_leg legs_force_z2_of_faithful legStructure
   no_leg_follows_itself the_leg_after_the_forward_leg nothing_departs_from_the_sink traversals
   traversalPerm the_traversal_monoid_is_z2 every_distinction_bears_the_legs Sides
   the_sides_are_the_legs)
open RET.Philosophy.TheMinimalGroupLawIsTheReturn (the_other_mode_is_unique)

/-! ## Headline capstone -/

/-- **`nothing_forces_z2`** — the group of the permutations of Nothing's two legs is
`Multiplicative (ZMod 2)`. No hypothesis. -/
theorem nothing_forces_z2 : Nonempty (Equiv.Perm Leg ≃* Multiplicative (ZMod 2)) :=
  legPerm_is_z2

/-- **The degree, computed**: the legs' permutations number two. -/
theorem nothing_forces_z2_cardinality : Fintype.card (Equiv.Perm Leg) = 2 :=
  legPerm_card

/-- **The isomorphism is unique.** An isomorphism of two-element groups sends the identity to the
identity, and so the one other element to the one other element. -/
theorem the_isomorphism_is_unique (e₁ e₂ : Equiv.Perm Leg ≃* Multiplicative (ZMod 2)) : e₁ = e₂ := by
  have hH : Fintype.card (Multiplicative (ZMod 2)) = 2 := rfl
  refine MulEquiv.ext (fun σ => ?_)
  by_cases hσ : σ = 1
  · rw [hσ, map_one, map_one]
  · have h1 : e₁ σ ≠ 1 := fun h => hσ (e₁.injective (h.trans (map_one e₁).symm))
    have h2 : e₂ σ ≠ 1 := fun h => hσ (e₂.injective (h.trans (map_one e₂).symm))
    exact the_other_mode_is_unique hH h1 h2

/-- **The non-identity element moves every leg.** -/
theorem the_other_element_moves_each_leg (σ : Equiv.Perm Leg) (hσ : σ ≠ 1) (l : Leg) : σ l ≠ l :=
  legPerm_ne_one_moves_each_leg σ hσ l

/-- **The traversals are `ℤ/2`**: the reversal's iterates under composition, by the forced table. -/
theorem nothing_forces_z2_by_traversal : Nonempty (traversals ≃* Multiplicative (ZMod 2)) :=
  the_traversal_monoid_is_z2

/-- **The traversals are the permutations of the legs**: reading each traversal as the permutation it
is, is a bijective monoid map onto the permutation group. -/
theorem the_traversals_are_the_permutations :
    Function.Bijective traversalPerm ∧ ∀ (x : traversals) (l : Leg), traversalPerm x l = x.1 l :=
  RET.Philosophy.TheTwoLegsAreTheMinimalBinary.the_traversals_are_the_permutations

/-- **Every distinction bears the binary**: on a carrier of any universe, a distinction is the legs'
distinction pulled back along a map onto the legs, and its sides are the legs. -/
theorem every_distinction_bears_the_binary {X : Type u} (D : DistinguishingStructure X) :
    (∃ s : X → Leg, Function.Surjective s ∧ ∀ x, D.predicate x ↔ legStructure.predicate (s x)) ∧
    (∃ e : Sides D ≃ Leg, ∀ x : X, e (Quotient.mk _ x) = .back ↔ D.predicate x) :=
  ⟨every_distinction_bears_the_legs D, the_sides_are_the_legs D⟩

/-- **A group acting faithfully on the legs, with an element moving one, is `ℤ/2`.** -/
theorem nothing_forces_z2_of_faithful {G : Type v} [Group G] [MulAction G Leg] [FaithfulSMul G Leg]
    (hmove : ∃ g : G, ∃ l : Leg, g • l ≠ l) : Nonempty (G ≃* Multiplicative (ZMod 2)) :=
  legs_force_z2_of_faithful hmove

/-! ## The full capstone -/

/-- **The full capstone, composed.**

(i) Nothing is the arrow `Source → Sink`: inhabited, its one self-relation the identity, bearing no
distinguishing structure.
(ii) At every carrier both legs exist — out of the source and into the sink — and of the arrow's four
(end, direction) pairs exactly these two are automatic; the legs are those pairs, two of them.
(iii) The group of the legs' permutations has two elements and is `ℤ/2`, by a unique isomorphism; its
non-identity element moves every leg.
(iv) No leg departs from where it arrives; the one leg departing from where the forward leg arrives is
the return leg, and none departs from the sink. The traversals are `ℤ/2` and are the legs'
permutations, traversal by traversal.
(v) Every distinction on a carrier is the legs' distinction pulled back along a map onto the legs. -/
theorem nothing_forces_z2_full_capstone :
    (Nonempty Nothing.{u} ∧ (∀ f : Nothing.{u} → Nothing.{u}, f = id) ∧
      ¬ Nonempty (DistinguishingStructure Nothing.{u})) ∧
    ((∀ β : Type u, Nonempty (Source.{u} → β) ∧ Nonempty (β → Sink.{u})) ∧
      (∀ e d, Automatic.{u} e d ↔ (e = .source ∧ d = .out) ∨ (e = .sink ∧ d = .into)) ∧
      Fintype.card Leg = 2) ∧
    Fintype.card (Equiv.Perm Leg) = 2 ∧
    Nonempty (Equiv.Perm Leg ≃* Multiplicative (ZMod 2)) ∧
    (∀ e₁ e₂ : Equiv.Perm Leg ≃* Multiplicative (ZMod 2), e₁ = e₂) ∧
    (∀ σ : Equiv.Perm Leg, σ ≠ 1 → ∀ l : Leg, σ l ≠ l) ∧
    ((∀ l : Leg, l.departure ≠ l.arrival) ∧
      (∀ l : Leg, l.departure = Leg.forward.arrival ↔ l = .back) ∧
      (∀ l : Leg, l.departure ≠ Leg.back.arrival) ∧
      Nonempty (traversals ≃* Multiplicative (ZMod 2)) ∧
      (Function.Bijective traversalPerm ∧
        ∀ (x : traversals) (l : Leg), traversalPerm x l = x.1 l)) ∧
    (∀ (X : Type u) (D : DistinguishingStructure X),
      ∃ s : X → Leg, Function.Surjective s ∧ ∀ x, D.predicate x ↔ legStructure.predicate (s x)) :=
  ⟨⟨nothing_nonempty, nothing_self_relation_is_identity, nothing_bears_no_distinguishing_structure⟩,
   ⟨fun β => ⟨forward_leg_is_automatic β, return_leg_is_automatic β⟩, automatic_iff, leg_card⟩,
   nothing_forces_z2_cardinality, nothing_forces_z2, the_isomorphism_is_unique,
   the_other_element_moves_each_leg,
   ⟨no_leg_follows_itself, the_leg_after_the_forward_leg, nothing_departs_from_the_sink,
    nothing_forces_z2_by_traversal, the_traversals_are_the_permutations⟩,
   fun _ D => every_distinction_bears_the_legs D⟩

/-! ## Axiom footprint -/

#print axioms nothing_forces_z2
#print axioms nothing_forces_z2_cardinality
#print axioms the_isomorphism_is_unique
#print axioms the_other_element_moves_each_leg
#print axioms nothing_forces_z2_by_traversal
#print axioms the_traversals_are_the_permutations
#print axioms every_distinction_bears_the_binary
#print axioms nothing_forces_z2_of_faithful
#print axioms nothing_forces_z2_full_capstone

end RET.Philosophy.NothingForcesZTwo
