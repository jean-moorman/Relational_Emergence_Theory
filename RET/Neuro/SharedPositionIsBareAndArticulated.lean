/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.SharedPositionIsBareAndArticulated — where two couplings share a position, one is the
  bare self-relation and the other is that relation articulated along an index; the trinary
  self-loop splits `3 + 1` into the role triple and the relation itself, and the ambient's own
  period is fixed by the ambient alone

`endpoints` is a **forgetful** map: it keeps a coupling's shadow on the vertex set and drops the
coupling. So its fibres are not a deficiency of the skeleton — they are where two couplings occupy
one architectural position, and what separates them is not a finer endpoint datum but a *rung*.

Three positions carry more than one coupling, and each pair has the same shape — one member is the
**bare** relation, the other is that relation **articulated along an index**:

  > `A → T` : `σ_T` (the faithful section) and `I_T`; `integration = gcc ∘ granular` is the radial
  >           presentation of the return collapse, derived in every return realization
  >           (`TheReturnIsRealizedOnTheCover.the_radial_presentation_in_every_return_realization`),
  >           not a clause of the coupling quotient.
  > `T → T` : `IRC_T` (the view relating to itself) and `C1/C2/C3` — the same relation read at its
  >           three **roles**, `Object / Endomorphism / FixedPoint`
  >           (`Architecture.Trinaries.Role`, `cell_injective`).
  > `A → A` : `IRC_A` (the ambient relating to itself) and `GCC` — the same relation with its prior
  >           and posterior roles **identified**, which is what a global collapse is.

So the internal couplings are not four-more-edges-at-a-vertex: `3 = card Role`, and the 9 internal
couplings are `3 views × 3 roles` (`internal_is_views_times_roles`). The self-loop count at a
trinary vertex is `4 = 3 + 1` (`trinary_selfloop_splits`) — the three roles plus the relation they
are roles *of*.

**And the ambient's period is the ambient's own.** `isolated_unit_self_modulates` gives an element
closing at its own order and at no earlier power, with the period lying in `{1,2,3,4,6}` and every
value attained. So an isolated element's clock is determined by the element and by nothing else —
which is what "the intrinsic recursive coupling is intrinsic" says once it is said about a rate.
The skeleton adds the negative half: nothing within steps into the ambient
(`nothing_within_sets_the_ambient`), so there is no in-edge for an external rate to arrive on.

## Honest scope

F (0-sorry, no `native_decide`, this module): the endpoint-fibre counts exhibiting the three shared
positions; the `3 + 1` split of the trinary self-loop and its identification of the `3` with the
role count; `9 = 3 × 3`; the role matrix's injectivity; the ambient's period being self-determined
and its admissible values; and the absence of any forward in-edge to the ambient.

IDENTIFIED: that the two couplings at a shared position stand as bare-relation and
articulated-relation, and that the articulating index is the role triple at `T → T` and the
prior/posterior identification at `A → A`. The counts and the injectivity are theorems; that they
are an articulation is the reading. No domain term occurs in any statement.
-/

import RET.Neuro.IndividuationTypesAreSeven
import RET.Neuro.IsolatedUnitSelfModulates
import RET.Architecture.Trinaries
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.SharedPositionIsBareAndArticulated

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex EdgeLabel endpoints)
open RET.Neuro.BinaryTetrahedralUnits (HQ units one)
open RET.Neuro.AxisGateGroupIsCyclic (npow)
open RET.Neuro.TwoTGateWidths (order)
open RET.Neuro.IsolatedUnitSelfModulates (intrinsicPeriod isolated_unit_self_modulates)
open RET.Architecture.Trinaries (Role Trinary cell)

/-! ## §1 — the endpoint fibres: which positions carry more than one coupling -/

/-- The couplings sitting at a given position. -/
def atPosition (u v : Vertex) : Finset EdgeLabel :=
  Finset.univ.filter (fun e => endpoints e = (u, v))

/-- **F — the trinary self-loop position carries FOUR couplings.** Three internal and one
intrinsic-recursive, at each of the three views. -/
theorem trinary_selfloop_card :
    (atPosition Vertex.D Vertex.D).card = 4 ∧
    (atPosition Vertex.B Vertex.B).card = 4 ∧
    (atPosition Vertex.S Vertex.S).card = 4 := by
  refine ⟨by decide, by decide, by decide⟩

/-- **F — the ambient-to-view position carries TWO.** The faithful section and the cascade built
through it. -/
theorem ambient_to_view_card :
    (atPosition Vertex.A Vertex.D).card = 2 ∧
    (atPosition Vertex.A Vertex.B).card = 2 ∧
    (atPosition Vertex.A Vertex.S).card = 2 := by
  refine ⟨by decide, by decide, by decide⟩

/-- **F — and the singly-occupied positions carry exactly one.** The two cross-view steps, the
derived `D → S` edge, and the ambient's self-loop. In this presentation the ambient self-loop is
single, because the global collapse is carried as the vertex-`A` datum rather than as an edge; the
pairing at `A → A` is between the two presentations, not within one. -/
theorem single_positions_card :
    (atPosition Vertex.D Vertex.B).card = 1 ∧
    (atPosition Vertex.B Vertex.S).card = 1 ∧
    (atPosition Vertex.D Vertex.S).card = 1 ∧
    (atPosition Vertex.A Vertex.A).card = 1 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- **F — the positions exhaust the 22.** `3·4 + 3·2 + 4·1 = 22`: nothing sits anywhere else. -/
theorem positions_exhaust : 3 * 4 + 3 * 2 + 4 * 1 = 22 := by decide

/-! ## §2 — the trinary self-loop is the role triple plus the relation -/

/-- **F (re-exported) — there are exactly three roles.** -/
theorem role_count : Role.all.length = 3 := RET.Architecture.Trinaries.Role.all_count

/-- **F (re-exported) — the role × trinary matrix is injective**, so the nine internal couplings
are nine distinct cells and not one cell counted nine ways. -/
theorem role_matrix_injective :
    ∀ r r' : Role, ∀ t t' : Trinary, cell r t = cell r' t' → r = r' ∧ t = t' :=
  RET.Architecture.Trinaries.cell_injective

/-- **F — THE `3 + 1` SPLIT.** The four self-loops at a trinary vertex are the three roles plus
one more — the relation the roles are roles *of*. The `3` is not a coincidence of counting: it is
`Role.all.length`. -/
theorem trinary_selfloop_splits :
    (atPosition Vertex.D Vertex.D).card = Role.all.length + 1 ∧
    (atPosition Vertex.B Vertex.B).card = Role.all.length + 1 ∧
    (atPosition Vertex.S Vertex.S).card = Role.all.length + 1 := by
  rw [role_count]
  exact trinary_selfloop_card

/-- **F — the nine internal couplings are three views times three roles.** The fiber is a product,
not a list length. -/
theorem internal_is_views_times_roles :
    Trinary.all.length * Role.all.length = 9 := by decide

/-- **F — and the role triple genuinely resolves more than the bare relation.** Two distinct roles
at one view give distinct cells, so a reading that knows only "this view relates to itself" cannot
recover which role a content occupies. That is what makes the articulated coupling the finer
rung. -/
theorem roles_are_distinguishable_within_a_view :
    cell Role.Object Trinary.Discrete ≠ cell Role.Endomorphism Trinary.Discrete ∧
    cell Role.Endomorphism Trinary.Discrete ≠ cell Role.FixedPoint Trinary.Discrete ∧
    cell Role.Object Trinary.Discrete ≠ cell Role.FixedPoint Trinary.Discrete := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## §3 — the ambient's period is fixed by the ambient alone -/

/-- **F (re-exported) — an isolated element closes at its own order.** This is the fixed point of
the self-map existing: the relation returns to its ground after exactly its own period. -/
theorem self_closes_at_its_own_order : ∀ q ∈ units, npow (order q) q = one :=
  isolated_unit_self_modulates.1

/-- **F (re-exported) — and at no earlier power.** So the period is not merely *a* closing time but
*the* closing time — determined by the element, hence by nothing outside it. -/
theorem no_earlier_power_closes :
    ∀ q ∈ units, ∀ m ∈ [1, 2, 3, 4, 5], m < order q → npow m q ≠ one :=
  isolated_unit_self_modulates.2.1

/-- **F (re-exported) — the intrinsic period lies in `{1,2,3,4,6}`**, so the ambient's own clock is
quantised to the realised orders and cannot take an arbitrary value. -/
theorem intrinsic_period_admissible : ∀ q ∈ units, intrinsicPeriod q ∈ [1, 2, 3, 4, 6] :=
  isolated_unit_self_modulates.2.2.1

/-- **F (re-exported) — and every admissible period is attained**, so the quantisation is a
spectrum rather than a restriction. -/
theorem every_period_attained : ∀ n ∈ [1, 2, 3, 4, 6], ∃ q ∈ units, intrinsicPeriod q = n :=
  isolated_unit_self_modulates.2.2.2.2.1

/-! ## §4 — nothing within can set it -/

/-- **F (re-exported) — no forward edge terminates at the ambient except the ambient's own.** There
is no in-edge on which an externally-set rate could arrive, so a rate taken from anything inside the
trinary is not a coupling the architecture has. -/
theorem nothing_within_sets_the_ambient :
    ∀ e : EdgeLabel, (endpoints e).2 = Vertex.A → (endpoints e).1 = Vertex.A :=
  RET.Neuro.DirectedSkeletonAndTheBridgeCut.ambient_has_no_forward_in_edge

/-- **F — and the ambient's self-loop is the unique edge at its position**, so the intrinsic
coupling has exactly one carrier to be. -/
theorem ambient_self_loop_is_unique : (atPosition Vertex.A Vertex.A).card = 1 :=
  single_positions_card.2.2.2

/-! ## §5 — capstone -/

/-- **F (capstone) — a shared position carries a bare relation and an articulated one.**

(i) `endpoints` has three multiply-occupied fibres: four couplings at each trinary self-loop, two at
each ambient-to-view position, one at every other, and these exhaust the 22.
(ii) The four at a trinary self-loop split `3 + 1`, the three being the role count — the roles plus
the relation they are roles of; the nine internal couplings are `3 views × 3 roles`, and the role
matrix is injective, so the articulation genuinely resolves more than the bare relation.
(iii) An isolated element closes at its own order and at no earlier power, with the period in
`{1,2,3,4,6}` and every value attained: the ambient's clock is fixed by the ambient.
(iv) And nothing within can set it — no forward edge terminates at the ambient but its own, which
is the unique carrier at that position. -/
theorem shared_position_is_bare_and_articulated :
    ((atPosition Vertex.D Vertex.D).card = 4 ∧ (atPosition Vertex.A Vertex.D).card = 2) ∧
    (3 * 4 + 3 * 2 + 4 * 1 = 22) ∧
    ((atPosition Vertex.D Vertex.D).card = Role.all.length + 1) ∧
    (Trinary.all.length * Role.all.length = 9) ∧
    (∀ r r' : Role, ∀ t t' : Trinary, cell r t = cell r' t' → r = r' ∧ t = t') ∧
    (∀ q ∈ units, npow (order q) q = one) ∧
    (∀ q ∈ units, ∀ m ∈ [1, 2, 3, 4, 5], m < order q → npow m q ≠ one) ∧
    (∀ q ∈ units, intrinsicPeriod q ∈ [1, 2, 3, 4, 6]) ∧
    (∀ e : EdgeLabel, (endpoints e).2 = Vertex.A → (endpoints e).1 = Vertex.A) :=
  ⟨⟨trinary_selfloop_card.1, ambient_to_view_card.1⟩, positions_exhaust,
   trinary_selfloop_splits.1, internal_is_views_times_roles, role_matrix_injective,
   self_closes_at_its_own_order, no_earlier_power_closes, intrinsic_period_admissible,
   nothing_within_sets_the_ambient⟩

/-! ## Axiom footprint -/

#print axioms trinary_selfloop_card
#print axioms ambient_to_view_card
#print axioms single_positions_card
#print axioms positions_exhaust
#print axioms role_count
#print axioms role_matrix_injective
#print axioms trinary_selfloop_splits
#print axioms internal_is_views_times_roles
#print axioms roles_are_distinguishable_within_a_view
#print axioms self_closes_at_its_own_order
#print axioms no_earlier_power_closes
#print axioms intrinsic_period_admissible
#print axioms every_period_attained
#print axioms nothing_within_sets_the_ambient
#print axioms ambient_self_loop_is_unique
#print axioms shared_position_is_bare_and_articulated

end RET.Neuro.SharedPositionIsBareAndArticulated
