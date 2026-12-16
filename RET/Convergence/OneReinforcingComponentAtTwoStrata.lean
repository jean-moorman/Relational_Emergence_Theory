/-
Copyright (c) 2026 RET program. GPL-3.0.

# OneReinforcingComponentAtTwoStrata — at each stratum the carrier splits into one reinforcing element,
  whose action is the identity, and a non-reinforcing component; so the trinary is `2² − 1` and the
  septet is `2³ − 1` by one counting law

## The two strata

**Stratum one — the square of the two end values.** The four depth-2 addresses `Bool × Bool` act on
the depth-2 algebra by left multiplication (`TrinaryIsTheDepthTwoBitAddress.leftAct`). Exactly one of
them acts as the identity — the null address, the real unit — and every other moves something
(`the_reinforcing_address`, re-exported from `leftAct_nonReinforcing_empty_iff`). That address is the
ambient's position profile (`the_ambient_realizes_the_null_profile`), the cell with both ends at
Nothing, which is Nothing's arrow, whose one self-relation is the identity. The trinary's three
vertices carry the three others: the position profile is a bijection from the trinary onto the
non-reinforcing addresses (`trinaryProfile_bijective`), so `card TrinaryVertex = 2² − 1`.

**Stratum two — the subsets of the trinary.** A subset `s` acts on subsets by symmetric difference,
`t ↦ s ∆ t` (`symmAct`). The empty subset acts as the identity, and every non-empty subset moves every
subset (`symmAct_moves_everything`); so the empty subset is exactly the reinforcing element
(`subset_action_reinforcing_iff`). The septet's operations are the non-empty subsets
(`ElementaryOperationsAreTheTrinarySubsets.ElemOp`), which are exactly the subsets whose action is not
the identity (`elemOp_iff_nonreinforcing`), so `card ElemOp = 2³ − 1`.

**One law.** At both strata the non-reinforcing component is the carrier other than one element, and
`card_otherThan` counts it: the carrier's cardinality less one
(`one_reinforcing_component_at_two_strata`).

## The modulus

`modulus := Fintype.card TrinaryVertex` is `2² − 1` (`modulus_is_derived`), the depth-2 stem
(`modulus_is_the_depth_two_stem`), and equal to both shipped moduli named `base`
(`the_shipped_moduli_agree`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.ElementaryOperationsAreTheTrinarySubsets
import RET.Convergence.TrinaryIsTheDepthTwoBitAddress
import RET.Foundations.GroundedRoutes.Correspondences.TowerLimitOnlyScope
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.OneReinforcingComponentAtTwoStrata

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Neuro.DualScopeIsTheRegisterExchange
  (profile isolated_profile_is_not_realized the_ambient_realizes_the_null_profile profile_bijective)
open RET.Convergence.ElementaryOperationsAreTheTrinarySubsets
  (TrinaryVertex ElemOp card_trinary_is_three seven_is_two_pow_trinary_minus_one)
open RET.Convergence.TheCollapseReinforcesExactlyOnTheWeld
  (NonReinforcingLocus nonReinforcingLocus_empty_iff_identity)
open RET.Convergence.TrinaryIsTheDepthTwoBitAddress
  (leftAct leftAct_nonReinforcing_empty_iff nonnull_address_acts_nontrivially)

/-! ## §1 — the counting law: the elements other than one -/

/-- The elements of a carrier other than a given one. -/
abbrev OtherThan (α : Type) (a : α) : Type := {x : α // ¬ (x = a)}

/-- **F — the elements other than one number one fewer**, over an arbitrary finite carrier. -/
theorem card_otherThan {α : Type} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card (OtherThan α a) = Fintype.card α - 1 := by
  classical
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-! ## §2 — stratum one: the depth-2 addresses -/

/-- **F (re-exported) — exactly one depth-2 address acts as the identity: the null one.** Its action's
non-reinforcing locus is empty; every other address's is inhabited. -/
theorem the_reinforcing_address (p : Bool × Bool) :
    IsEmpty (NonReinforcingLocus (leftAct p)) ↔ p = (false, false) :=
  leftAct_nonReinforcing_empty_iff p

/-- **F — the reinforcing address is the ambient's profile.** The profile is a bijection from the
four vertices onto the four addresses; the ambient carries the null one, its action is the identity,
and Nothing's one self-relation is the identity. -/
theorem the_reinforcing_address_is_the_ambients :
    Function.Bijective profile ∧
    profile Vertex.A = (false, false) ∧
    IsEmpty (NonReinforcingLocus (leftAct (profile Vertex.A))) ∧
    (∀ f : RET.Philosophy.PriorityFromInitiality.Nothing.{0} →
      RET.Philosophy.PriorityFromInitiality.Nothing.{0}, f = id) :=
  ⟨profile_bijective, the_ambient_realizes_the_null_profile,
   (the_reinforcing_address _).mpr the_ambient_realizes_the_null_profile,
   RET.Philosophy.PriorityFromInitiality.nothing_self_relation_is_identity⟩

/-- The position profile of a trinary vertex, as a non-reinforcing address. -/
def trinaryProfile (v : TrinaryVertex) : OtherThan (Bool × Bool) (false, false) :=
  ⟨profile v.val, isolated_profile_is_not_realized v.val v.property⟩

/-- **F — every trinary vertex's profile acts non-trivially.** -/
theorem trinary_profiles_act_nontrivially (v : TrinaryVertex) :
    Nonempty (NonReinforcingLocus (leftAct (trinaryProfile v).val)) :=
  nonnull_address_acts_nontrivially _ (trinaryProfile v).property

/-- **F — the profile is injective on the trinary.** -/
theorem trinaryProfile_injective : Function.Injective trinaryProfile := by decide

/-- **F — and onto the non-reinforcing addresses.** -/
theorem trinaryProfile_surjective : Function.Surjective trinaryProfile := by decide

/-- **F — so the trinary IS the non-reinforcing component of the depth-2 addresses.** -/
theorem trinaryProfile_bijective : Function.Bijective trinaryProfile :=
  ⟨trinaryProfile_injective, trinaryProfile_surjective⟩

theorem card_trinary_eq_nonreinforcing_addresses :
    Fintype.card TrinaryVertex = Fintype.card (OtherThan (Bool × Bool) (false, false)) :=
  Fintype.card_of_bijective trinaryProfile_bijective

/-- **F — two bits give four addresses.** -/
theorem card_bool_square : Fintype.card (Bool × Bool) = 2 ^ 2 := by decide

/-- **F — THE TRINARY'S CARDINALITY IS `2² − 1`**: the four addresses less the reinforcing one. -/
theorem trinary_card_is_two_pow_two_minus_one :
    Fintype.card TrinaryVertex = 2 ^ 2 - 1 := by
  rw [card_trinary_eq_nonreinforcing_addresses, card_otherThan, card_bool_square]

/-- **F — and it agrees with the decided count.** -/
theorem agrees_with_the_decided_count : Fintype.card TrinaryVertex = 3 := card_trinary_is_three

/-- **F — the count is the cells other than the ambient cell**
(`TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.positions_card`). -/
theorem the_count_is_the_cells_other_than_the_ambient :
    Fintype.card TrinaryVertex =
      Fintype.card {c : Bool × Bool //
        c ≠ RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.ambientCell} := by
  rw [RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.positions_card,
    trinary_card_is_two_pow_two_minus_one]

/-! ## §3 — stratum two: the subsets of the trinary, acting by symmetric difference -/

/-- The **action of a subset** on subsets: symmetric difference. -/
def symmAct {X : Type} [DecidableEq X] (s t : Finset X) : Finset X := symmDiff s t

/-- **F — the empty subset acts as the identity.** -/
theorem symmAct_empty_is_identity {X : Type} [DecidableEq X] (t : Finset X) :
    symmAct ∅ t = t := by
  unfold symmAct
  rw [← Finset.bot_eq_empty, bot_symmDiff]

/-- **F — a non-empty subset moves every subset.** -/
theorem symmAct_moves_everything {X : Type} [DecidableEq X] (s t : Finset X) (hs : s ≠ ∅) :
    symmAct s t ≠ t := by
  unfold symmAct
  intro h
  have h2 : symmDiff (symmDiff s t) t = symmDiff t t := by rw [h]
  rw [symmDiff_symmDiff_cancel_right, symmDiff_self] at h2
  exact hs (h2.trans Finset.bot_eq_empty)

/-- **F — THE EMPTY SUBSET IS EXACTLY THE REINFORCING ELEMENT.** A subset's action has empty
non-reinforcing locus exactly when the subset is empty. -/
theorem subset_action_reinforcing_iff {X : Type} [DecidableEq X] (s : Finset X) :
    IsEmpty (NonReinforcingLocus (symmAct s)) ↔ s = ∅ := by
  rw [nonReinforcingLocus_empty_iff_identity]
  constructor
  · intro h
    by_contra hs
    exact symmAct_moves_everything s ∅ hs (h ∅)
  · rintro rfl t
    exact symmAct_empty_is_identity t

/-- **F — the septet's operations are exactly the subsets whose action is not the identity.** -/
theorem elemOp_iff_nonreinforcing (s : Finset TrinaryVertex) :
    s.Nonempty ↔ Nonempty (NonReinforcingLocus (symmAct s)) := by
  rw [Finset.nonempty_iff_ne_empty, ← not_isEmpty_iff, subset_action_reinforcing_iff]

/-- **F — so the septet is the non-reinforcing component of the subsets.** -/
theorem septet_is_the_nonreinforcing_component :
    Fintype.card ElemOp = Fintype.card (OtherThan (Finset TrinaryVertex) ∅) :=
  Fintype.card_congr (Equiv.subtypeEquivRight (fun s => Finset.nonempty_iff_ne_empty))

/-- **F — and its size is the same law**: the subsets less the reinforcing one. -/
theorem septet_by_the_same_law :
    Fintype.card ElemOp = Fintype.card (Finset TrinaryVertex) - 1 := by
  rw [septet_is_the_nonreinforcing_component, card_otherThan]

/-- **F (re-exported) — the shipped form.** -/
theorem septet_is_two_pow_trinary_minus_one :
    Fintype.card ElemOp = 2 ^ Fintype.card TrinaryVertex - 1 :=
  seven_is_two_pow_trinary_minus_one

/-! ## §4 — one reinforcing component, two strata -/

/-- **F — AT EACH STRATUM THE REINFORCING ELEMENT IS ONE.** The null address is the only depth-2
address acting as the identity, and the empty subset the only subset doing so. -/
theorem the_reinforcing_element_at_each_stratum :
    (∀ p : Bool × Bool, IsEmpty (NonReinforcingLocus (leftAct p)) ↔ p = (false, false)) ∧
    (∀ s : Finset TrinaryVertex, IsEmpty (NonReinforcingLocus (symmAct s)) ↔ s = ∅) :=
  ⟨the_reinforcing_address, subset_action_reinforcing_iff⟩

/-- **F — ONE REINFORCING COMPONENT AT TWO STRATA.** Both cardinalities are the carrier less its one
reinforcing element: the trinary from the square of the two end values, the septet from the subsets
of the trinary. -/
theorem one_reinforcing_component_at_two_strata :
    Fintype.card TrinaryVertex = Fintype.card (Bool × Bool) - 1 ∧
    Fintype.card ElemOp = Fintype.card (Finset TrinaryVertex) - 1 ∧
    Fintype.card (Bool × Bool) = 2 ^ 2 ∧
    Fintype.card (Finset TrinaryVertex) = 2 ^ Fintype.card TrinaryVertex := by
  refine ⟨?_, septet_by_the_same_law, card_bool_square, Fintype.card_finset⟩
  rw [card_trinary_eq_nonreinforcing_addresses, card_otherThan]

/-- **F — the two counts are one lemma, instantiated twice.** -/
theorem both_strata_are_card_otherThan :
    Fintype.card (OtherThan (Bool × Bool) (false, false)) = Fintype.card (Bool × Bool) - 1 ∧
    Fintype.card (OtherThan (Finset TrinaryVertex) ∅)
      = Fintype.card (Finset TrinaryVertex) - 1 :=
  ⟨card_otherThan _, card_otherThan _⟩

/-! ## §5 — the modulus -/

/-- The modulus: the trinary's cardinality. -/
abbrev modulus : ℕ := Fintype.card TrinaryVertex

theorem modulus_is_derived : modulus = 2 ^ 2 - 1 := trinary_card_is_two_pow_two_minus_one

theorem modulus_eq_three : modulus = 3 := card_trinary_is_three

/-- **F — the modulus is the depth-2 stem** `hopfStem 2`, the non-null address count at depth 2. -/
theorem modulus_is_the_depth_two_stem :
    modulus = RET.Convergence.HopfStemFromDoublingDepth.hopfStem 2 := by
  rw [modulus_eq_three, RET.Convergence.TrinaryIsTheDepthTwoBitAddress.depth_two_has_three_positions]

/-- **F — the modulus is `WeldIsCarryNotErasure.base`.** -/
theorem modulus_eq_weld_base : modulus = RET.Neuro.WeldIsCarryNotErasure.base := by
  rw [modulus_eq_three, RET.Neuro.WeldIsCarryNotErasure.base_eq_three]

/-- **F — and `TowerLimitOnlyScope.base`.** -/
theorem modulus_eq_tower_base :
    modulus =
      RET.Foundations.GroundedRoutes.Correspondences.TowerLimitOnlyScope.base := by
  rw [modulus_eq_three,
    RET.Foundations.GroundedRoutes.Correspondences.TowerLimitOnlyScope.base_eq_three]

/-- **F (assembled) — both shipped moduli equal the modulus, which is `2² − 1`.** -/
theorem the_shipped_moduli_agree :
    modulus = RET.Neuro.WeldIsCarryNotErasure.base ∧
    modulus = RET.Foundations.GroundedRoutes.Correspondences.TowerLimitOnlyScope.base ∧
    modulus = 2 ^ 2 - 1 :=
  ⟨modulus_eq_weld_base, modulus_eq_tower_base, modulus_is_derived⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — one reinforcing component at two strata.**

(i) The elements of a finite carrier other than one number one fewer.
(ii) Exactly one depth-2 address acts as the identity, the null one, which is the ambient's profile;
the position profile carries the trinary bijectively onto the other three, so
`card TrinaryVertex = 2² − 1`.
(iii) Exactly one subset of the trinary acts as the identity under symmetric difference, the empty
one; the septet's operations are the others, so `card ElemOp = card (Finset TrinaryVertex) − 1`.
(iv) The modulus is `2² − 1`, the depth-2 stem, and both shipped `base`s. -/
theorem one_reinforcing_component_at_two_strata_capstone :
    (∀ {α : Type} [Fintype α] [DecidableEq α] (a : α),
      Fintype.card (OtherThan α a) = Fintype.card α - 1) ∧
    (∀ p : Bool × Bool, IsEmpty (NonReinforcingLocus (leftAct p)) ↔ p = (false, false)) ∧
    (Function.Bijective profile ∧ profile Vertex.A = (false, false)) ∧
    Function.Bijective trinaryProfile ∧
    Fintype.card TrinaryVertex = 2 ^ 2 - 1 ∧
    (∀ s : Finset TrinaryVertex, IsEmpty (NonReinforcingLocus (symmAct s)) ↔ s = ∅) ∧
    (∀ s : Finset TrinaryVertex, s.Nonempty ↔ Nonempty (NonReinforcingLocus (symmAct s))) ∧
    Fintype.card ElemOp = Fintype.card (Finset TrinaryVertex) - 1 ∧
    Fintype.card ElemOp = 2 ^ Fintype.card TrinaryVertex - 1 ∧
    (modulus = RET.Convergence.HopfStemFromDoublingDepth.hopfStem 2 ∧
      modulus = RET.Neuro.WeldIsCarryNotErasure.base ∧
      modulus = RET.Foundations.GroundedRoutes.Correspondences.TowerLimitOnlyScope.base) :=
  ⟨fun a => card_otherThan a,
   the_reinforcing_address,
   ⟨profile_bijective, the_ambient_realizes_the_null_profile⟩,
   trinaryProfile_bijective,
   trinary_card_is_two_pow_two_minus_one,
   subset_action_reinforcing_iff,
   elemOp_iff_nonreinforcing,
   septet_by_the_same_law,
   septet_is_two_pow_trinary_minus_one,
   ⟨modulus_is_the_depth_two_stem, modulus_eq_weld_base, modulus_eq_tower_base⟩⟩

/-! ## Axiom footprint -/

#print axioms card_otherThan
#print axioms the_reinforcing_address
#print axioms the_reinforcing_address_is_the_ambients
#print axioms trinary_profiles_act_nontrivially
#print axioms trinaryProfile_injective
#print axioms trinaryProfile_surjective
#print axioms trinaryProfile_bijective
#print axioms card_trinary_eq_nonreinforcing_addresses
#print axioms trinary_card_is_two_pow_two_minus_one
#print axioms the_count_is_the_cells_other_than_the_ambient
#print axioms symmAct_empty_is_identity
#print axioms symmAct_moves_everything
#print axioms subset_action_reinforcing_iff
#print axioms elemOp_iff_nonreinforcing
#print axioms septet_is_the_nonreinforcing_component
#print axioms septet_by_the_same_law
#print axioms the_reinforcing_element_at_each_stratum
#print axioms one_reinforcing_component_at_two_strata
#print axioms both_strata_are_card_otherThan
#print axioms modulus_is_the_depth_two_stem
#print axioms the_shipped_moduli_agree
#print axioms one_reinforcing_component_at_two_strata_capstone

end RET.Convergence.OneReinforcingComponentAtTwoStrata
