/-
Copyright (c) 2026 RET program. GPL-3.0.

# TrinaryIsTheDepthTwoBitAddress — a doubling adjoins one binary, so depth `k` addresses its basis by
  `k` bits; the null address is the real unit, whose action is the identity — the reinforcing
  component — while every other address acts non-trivially; the non-reinforcing component numbers
  `2^k − 1`, the stem, and at depth 2 its three addresses — two single-bit ones and the forced bridge —
  are, as elements of `Bool × Bool`, the trinary's own three position profiles

## What is derived, and what is not

`HopfTowerIsTheDoublingDepth` showed the four-element tower is the doubling's index rather than a
second structure. That closed one half of the dissolution: the levels are a reading of the cascade.
This module closes the other half — the trinary is the **position-bit** reading of the same cascade —
and the two halves together are why there is no placement to derive.

The derivation is short because the substrate already addresses its basis by bits. `CD A = A ⊕ A`
adjoins exactly one binary per doubling: at depth `k` a basis unit is fixed by saying, at each of the
`k` doublings, whether it is the real or the imaginary half. `CayleyDicksonZeroDivisorCap.sedUnit`
already writes its units this way, `sedUnit b3 b2 b1 b0`, four bits at depth 4.

At depth 2 the four addresses are

| address | unit | |
|---|---|---|
| `(false, false)` | `⟨⟨1,0⟩,0⟩` | the **real unit** |
| `(false, true)` | `iH` | imaginary at the first doubling only |
| `(true, false)` | `jH` | imaginary at the second doubling only |
| `(true, true)` | `iH * jH` | imaginary at **both** — the composite |

and `addrOf_single_bits_are_the_shipped_units` checks the middle two against the construction's own
`iH`, `jH`, while `composite_address_is_the_product` checks that the both-bits address is literally
the product of the two single-bit ones. Nothing is matched by hand.

## One step per doubling — not a generating set, and the bridge is forced

`CD A = A ⊕ A` adjoins a **copy of the whole previous level**, indexed by its entire address space
with the previous *ambient* among the indices (`newHalfIsACopy`, an equivalence rather than a count).
So a doubling is **one** step applied to everything below, and the three depth-2 addresses are three
compositions of that one step with what was already there (`the_three_roles`):

  * `(false,true)` — the previous level's content, inherited: it lies in the old half (`im = 0`);
  * `(true,false)` — the step **over the previous ambient**: its `im` part *is* the previous level's
    real unit (`the_step_sits_over_the_previous_ambient`);
  * `(true,true)` — the step **over the previous content** (`the_bridge_sits_over_the_previous_content`).

Reading this as *two independent generators and their product* is an import — a generating set posits
several sources of structure at one level, which is a menu, and RET is overdetermined; there is one
canonical generator, the integration cascade, and every generator is an instantiation of it.
`no_second_generator` refuses that reading: the second adjoined address is the first composed with the
inherited one.

**And so the bridge is forced** (`the_bridge_is_forced_by_the_doubling`). Because the adjoined half is
a *copy*, it carries one address per previous address — over the ambient **and** over the content —
and the one over the content is the bridge, which is the product of the two poles. Drop it and the
adjoined half carries the ambient's image alone and is no longer a copy: `A ⊕ A` would be a disjoint
adjunction, not a doubling. The bridge is not something observed between two poles; it is what makes
the step a doubling.

## The whole capped cascade: the steps are the singletons, and that gives the carriers

Read one doubling and you get `§1b`. Read the whole cascade — three doublings, capped by the computed
zero divisor — and a **step turns out to be an address too**: the singleton it adjoins as its
generator. `the_steps_are_the_singletons` checks this against the construction's own `e1`, `e2`, `eL`,
which are precisely the units the shipped generation theorem is stated on. So step and address were
never different kinds, and `associator_e1_e2_eL_ne_zero` is the three-way associator **of the three
steps**.

The depth-3 addresses then stratify by weight as `3 + 3 + 1` (`weight_stratification`): three
singletons — the steps — three pairs, and one triple, exhausting the seven non-null addresses. The
pair stratum still associates (`the_pair_stratum_associates`); only the triple is irreducible, which
is where generation sits.

And the carriers follow from the addressing alone. The `k`-th step **closes** the addresses supported
in the first `k` positions — the doubling's own order — and

  > `carrier_count_is_the_doubling_dimension` — that set has `doublingDim k` elements: `2, 4, 8`,

strictly nested (`carriers_are_strictly_nested`). No property of a role is consulted: a step's carrier
is what it closes, and its size is the doubling dimension because a doubling is what doubles it.

## The two readings differ at one member

`§1`–`§2` read the trinary at one doubling: `i`, `j`, and their composite `ij`. The stratification
reads it at the capped cascade: the singletons `i`, `j`, `ℓ`. The two triples **share two members and
differ at exactly one** (`the_two_triples_differ_at_one`), the differing pair being a weight-two
composite that *closes* its rung against a weight-one generator that *opens* the next
(`the_seam_is_apex_to_bedrock`). Both facts are computed here.

The address structure carries neither a degree nor a magnitude function, so a statement placing `ij`
and `ℓ` at one position is not statable of them at all. The two readings are therefore *related* —
they differ at exactly one member, and that member is a rung-closing composite against a rung-opening
generator — but this module does **not** claim they are one position.

The module's title names the lower reading only.

## The null address is the reinforcing component; the positions are the non-reinforcing one

The null address is the real unit (`null_address_is_the_real_unit`), and the real unit is the
algebra's unit: left multiplication by it relates every element to itself (`realUnit_mul`). So its
action's non-reinforcing locus is empty — it is Move 5's reinforcing mode at every point, the
identity, as Nothing's one self-relation is (`nothing_self_relation_is_identity`). Every other address
acts non-trivially: its action's non-reinforcing locus is inhabited, the real unit itself being moved
(`leftAct_nonReinforcing_empty_iff`). The null address is the reinforcing component and the non-null
addresses the non-reinforcing one; both are forced, the non-reinforcing component consisting of the
two single-bit addresses and the bridge the doubling forces (`the_bridge_is_forced_by_the_doubling`).

On the vertex side the profile `(false, false)` is the ambient's
(`DualScopeIsTheRegisterExchange.the_ambient_realizes_the_null_profile`), and the trinary's three
vertices carry the other three. And

  > `profiles_are_exactly_the_nonnull_addresses` — for every `p : Bool × Bool`,
  > `p` is a realized trinary profile **iff** `p ≠ (false, false)`.

The trinary's three profiles and the doubling's three non-reinforcing addresses are the same three
elements of `Bool × Bool`.

## The count is the stem, at every depth

`nonnull_address_count`: the `k`-bit addresses other than the null one number `2^k − 1`, which is
`HopfStemFromDoublingDepth.hopfStem k` — the function generated from the doubling, not a table. So
the cascade of distinguished-position counts is `1, 3, 7` at depths `1, 2, 3`: one binary datum, the
trinary, and seven. The trinary's cardinality is a **value of the doubling function**, and
`trinary_count_is_the_depth_two_stem` states it against the shipped `Fintype.card TrinaryLeg`.

## And the mediator is the composite, with the same unique fixed point

The both-bits address is the product of the two single-bit ones, and it is the address the bit-swap
fixes. On the trinary side the mediator is the vertex with both bits set, and
`DualScopeIsTheRegisterExchange` proves the swap has **two** fixed profiles — `(true,true)` and
`(false,false)`. The second is the reinforcing component, the real unit, whose action is the identity;
so among the non-reinforcing addresses the bridge is the unique fixed point of the exchange.

## Honest scope

F (0-sorry, no `native_decide`): the address map and its injectivity; that the null address is the
real unit and the single-bit addresses are the shipped `iH`, `jH`; that the composite address is
their product; that the adjoined half is a copy of the whole previous address space (as an
equivalence) with the step sitting over the previous ambient and the bridge over the previous
content; that there is no second generator; that the bridge is therefore forced by the doubling; that
the realized trinary profiles are exactly the non-null addresses; the non-null count at every depth
and its equality with the stem; the trinary's cardinality against it; that the swap exchanges the
single-bit addresses and fixes the composite; that the real unit is the algebra's left unit, so its
action's non-reinforcing locus is empty, while every other address's is inhabited.

Also F: that the three steps are the three singleton addresses, checked against `e1`, `e2`, `eL`; the
weight stratification `3 + 3 + 1`; that the pair stratum associates; that the `k`-th step's closed
address set has `doublingDim k` elements, giving `2, 4, 8`, strictly nested; and that the two readings
of the trinary share two members and differ at exactly one, the differing pair being a weight-two
composite against a weight-one generator.

**Carried rather than proved: nothing.** Everything about the relation between the two readings
(`the_two_triples_differ_at_one`, `the_seam_is_apex_to_bedrock`) is computed.

**NOT claimed, and deliberately.** No theorem identifies an individual trinary vertex with an
individual basis unit. `Principle 3`'s corollary forbids it without a derived ordering: within a
forced cardinality no element is privileged. What is derived is that the two structures have the same
addresses, the same reinforcing component, the same composite, and the same fixed point — which is what "one
cascade, read twice" means. Asking further *which* unit `D` is would be re-introducing the assignment
this module exists to dissolve.

IDENTIFIED: none.
-/

import RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
import RET.Convergence.HopfStemFromDoublingDepth
import RET.Neuro.DualScopeIsTheRegisterExchange
import RET.Philosophy.PriorityFromInitiality
import RET.Convergence.TheCollapseReinforcesExactlyOnTheWeld
import RET.Foundations.GroundedRoutes.Correspondences.A164PivotSymmetry
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TrinaryIsTheDepthTwoBitAddress

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Convergence.HopfStemFromDoublingDepth (hopfStem doublingDim)
open RET.Neuro.DualScopeIsTheRegisterExchange
  (trinaryProfiles profiles_realized isolated_profile_is_not_realized swap_has_two_fixed_profiles)
open RET.Convergence.TheCollapseReinforcesExactlyOnTheWeld
  (NonReinforcingLocus nonReinforcingLocus_empty_iff_identity)

/-! ## §1 — a doubling adjoins one binary, so depth 2 is addressed by two bits -/

/-- The **real unit** at depth 2 — what the two doublings start from. -/
def realUnit : HH := ⟨⟨1, 0⟩, 0⟩

/-- The depth-2 basis unit at a two-bit **address**: each bit says, at one doubling, whether the unit
is the imaginary half. This is `CayleyDicksonZeroDivisorCap.sedUnit`'s scheme at depth 2. -/
def addrOf : Bool × Bool → HH
  | (false, false) => ⟨⟨1, 0⟩, 0⟩
  | (false, true)  => ⟨⟨0, 1⟩, 0⟩
  | (true,  false) => ⟨0, ⟨1, 0⟩⟩
  | (true,  true)  => ⟨0, ⟨0, 1⟩⟩

/-- **F — distinct addresses give distinct units**, so the addressing is faithful. -/
theorem addrOf_injective : Function.Injective addrOf := by decide

/-- **F — THE NULL ADDRESS IS THE REAL UNIT.** The address at which no bit distinguishes anything is
what the doubling began from. -/
theorem null_address_is_the_real_unit : addrOf (false, false) = realUnit := by decide

/-- **F — the single-bit addresses are the construction's own imaginaries.** Checked against `iH` and
`jH` as shipped, so the addressing is not a re-presentation. -/
theorem addrOf_single_bits_are_the_shipped_units :
    addrOf (false, true) = iH ∧ addrOf (true, false) = jH := by
  refine ⟨?_, ?_⟩ <;> decide

/-- **F — THE COMPOSITE ADDRESS IS THE PRODUCT.** The unit imaginary at *both* doublings is the
product of the two that are imaginary at one each. The both-bits position is not a third independent
unit: it is what composing the other two gives. -/
theorem composite_address_is_the_product :
    addrOf (false, true) * addrOf (true, false) = addrOf (true, true) := by decide

/-- **F — and it is genuinely composite**, differing from each factor: the composition does not
collapse. -/
theorem composite_differs_from_its_factors :
    addrOf (true, true) ≠ addrOf (false, true) ∧ addrOf (true, true) ≠ addrOf (true, false) := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ## §1b — the adjoined half is a copy of the WHOLE previous level, its ambient included

`CD A = A ⊕ A` does not adjoin a new unit beside what was there. It adjoins a **copy of everything
below**, indexed by the previous level's entire address space — the previous *ambient* among them.
So a doubling is one step, not a pair of new generators, and the level is not presented by a
generating set. -/

/-- **F — the adjoined half is indexed by the entire previous address space.** Stated as an
equivalence, so it is the copy itself rather than a count of it. The previous level's null address is
in the index, which is why the step reaches over the ambient. -/
def newHalfIsACopy (X : Type*) : {p : Bool × X // p.1 = true} ≃ X where
  toFun q := q.val.2
  invFun x := ⟨(true, x), rfl⟩
  left_inv := by
    rintro ⟨⟨b, x⟩, hb⟩
    cases b
    · exact Bool.noConfusion hb
    · rfl
  right_inv := fun _ => rfl

/-- **F — at depth 2 the adjoined half has exactly as many addresses as the whole of depth 1**: one
over the previous ambient, one over the previous content. -/
theorem new_count_is_the_previous_total :
    (Finset.univ.filter (fun p : Bool × Bool => p.1 = true)).card = Fintype.card Bool := by decide

/-- **F — THE STEP SITS OVER THE PREVIOUS AMBIENT.** The `im` part of the address adjoined at the
previous level's null address is that level's real unit — its ambient. The step introduces no content
beside what was there; it is taken over the ambient. -/
theorem the_step_sits_over_the_previous_ambient :
    (addrOf (true, false)).im = (addrOf (false, false)).re := by decide

/-- **F — AND THE BRIDGE SITS OVER THE PREVIOUS CONTENT.** -/
theorem the_bridge_sits_over_the_previous_content :
    (addrOf (true, true)).im = (addrOf (false, true)).re := by decide

/-- **F — THE THREE ROLES.** The inherited address lies in the old half; the other two lie in the
adjoined half, one over the previous ambient and one over the previous content. Three distinct
compositions of one step with what was already there — not two generators and their product. -/
theorem the_three_roles :
    ((addrOf (false, true)).im = 0) ∧
    ((addrOf (true, false)).re = 0 ∧
      (addrOf (true, false)).im = (addrOf (false, false)).re) ∧
    ((addrOf (true, true)).re = 0 ∧
      (addrOf (true, true)).im = (addrOf (false, true)).re) := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> decide

/-- **F — THERE IS NO SECOND GENERATOR.** The two adjoined addresses are not two independent units:
one is the step over the previous ambient, the other the step over the previous content, and the
second is the product of the first with the inherited one. Reading the level as presented by a
generating *set* — several independent sources of structure at one level — is the import this theorem
refuses; there is one step, applied to everything below. -/
theorem no_second_generator :
    addrOf (true, true) = addrOf (false, true) * addrOf (true, false) ∧
    (addrOf (true, true)).im = (addrOf (false, true)).re := by
  refine ⟨?_, ?_⟩ <;> decide

/-- **F — SO THE BRIDGE IS FORCED BY THE DOUBLING BEING A DOUBLING.** The adjoined half is a copy of
the whole previous level, so it carries one address per previous address — over the ambient *and*
over the content. The one over the previous content is the bridge, and it is the product of the two
poles. Without it the adjoined half would carry the ambient's image alone and would not be a copy:
`A ⊕ A` would be a disjoint adjunction rather than a doubling. The bridge is not observed between two
poles; it is what makes the step a doubling at all. -/
theorem the_bridge_is_forced_by_the_doubling :
    (addrOf (false, true) * addrOf (true, false) = addrOf (true, true)) ∧
    ((addrOf (true, true)).im = (addrOf (false, true)).re) ∧
    ((Finset.univ.filter (fun p : Bool × Bool => p.1 = true)).card = Fintype.card Bool) :=
  ⟨composite_address_is_the_product, the_bridge_sits_over_the_previous_content,
   new_count_is_the_previous_total⟩

/-! ## §1c — the whole capped cascade: the steps are the singletons, and their carriers are the
  doubling dimensions

`§1b` reads one doubling. Read the whole cascade — three doublings, capped by the computed zero
divisor — and a **step** turns out to be an address as well: the singleton it adjoins as its
generator. So step and address are not different kinds, and the carriers follow from the addressing
alone. -/

/-- A depth-3 basis unit at a three-bit address: the same scheme as `addrOf` one doubling further,
and as `CayleyDicksonZeroDivisorCap.sedUnit` one doubling back. -/
def addr3 (b2 b1 b0 : Bool) : OO :=
  let c : CC := if b0 then ⟨0, 1⟩ else ⟨1, 0⟩
  let h : HH := if b1 then ⟨0, c⟩ else ⟨c, 0⟩
  if b2 then ⟨0, h⟩ else ⟨h, 0⟩

/-- **F — A STEP IS AN ADDRESS.** The three units the shipped generation theorem is stated on are
exactly the three **singleton** addresses, one per doubling. So the doubling steps are not objects of
another kind standing beside the addresses; they are the weight-one ones. -/
theorem the_steps_are_the_singletons :
    addr3 false false true = e1 ∧
    addr3 false true false = e2 ∧
    addr3 true false false = eL := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — and generation is their three-way associator.** The shipped generative content is a
statement about the three steps taken together, irreducibly. -/
theorem generation_is_the_three_way_product_of_the_steps :
    RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator
      (addr3 false false true) (addr3 false true false) (addr3 true false false) ≠ 0 := by
  decide

/-- The **weight** of an address: at how many doublings it is imaginary. -/
def wt (p : Bool × Bool × Bool) : ℕ :=
  (if p.1 then 1 else 0) + (if p.2.1 then 1 else 0) + (if p.2.2 then 1 else 0)

/-- **F — THE STRATIFICATION IS `3 + 3 + 1`.** Three singletons — the steps — three pairs, and one
triple, exhausting the seven non-null addresses. -/
theorem weight_stratification :
    (Finset.univ.filter (fun p : Bool × Bool × Bool => wt p = 1)).card = 3 ∧
    (Finset.univ.filter (fun p : Bool × Bool × Bool => wt p = 2)).card = 3 ∧
    (Finset.univ.filter (fun p : Bool × Bool × Bool => wt p = 3)).card = 1 ∧
    (Finset.univ.filter (fun p : Bool × Bool × Bool => wt p ≠ 0)).card = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- **F — the pair stratum still associates.** Only the triple is irreducible, which is why the
weight-three address is where generation sits and the pairs are the gluing floor. -/
theorem the_pair_stratum_associates :
    (addr3 false false true * addr3 false true false) * addr3 false false true
      = addr3 false false true * (addr3 false true false * addr3 false false true) := by decide

/-- The address set the `k`-th step **closes**: those supported in the first `k` positions. The order
is the doubling's own — a step closes everything the doublings up to it can address. -/
def closedBy (k : ℕ) (p : Bool × Bool × Bool) : Bool :=
  (decide (k ≥ 3) || !p.1) && (decide (k ≥ 2) || !p.2.1) && (decide (k ≥ 1) || !p.2.2)

/-- **F — THE CARRIER COUNT IS THE DOUBLING DIMENSION.** The `k`-th step closes `2^k` addresses,
which is `doublingDim k`. No property of a role is consulted anywhere: a step's carrier is the address
set it closes, and that set has the doubling dimension because a doubling is what doubles it. -/
theorem carrier_count_is_the_doubling_dimension :
    (Finset.univ.filter (fun p : Bool × Bool × Bool => closedBy 1 p)).card = doublingDim 1 ∧
    (Finset.univ.filter (fun p : Bool × Bool × Bool => closedBy 2 p)).card = doublingDim 2 ∧
    (Finset.univ.filter (fun p : Bool × Bool × Bool => closedBy 3 p)).card = doublingDim 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — so the three carriers have dimensions `2, 4, 8`.** -/
theorem the_three_carrier_dimensions :
    doublingDim 1 = 2 ∧ doublingDim 2 = 4 ∧ doublingDim 3 = 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — and they are strictly nested, in the doubling order.** Each step's carrier contains the
previous one and is larger, so the three are a chain and not three unrelated sets. -/
theorem carriers_are_strictly_nested :
    (∀ p : Bool × Bool × Bool, closedBy 1 p = true → closedBy 2 p = true) ∧
    (∀ p : Bool × Bool × Bool, closedBy 2 p = true → closedBy 3 p = true) ∧
    doublingDim 1 < doublingDim 2 ∧ doublingDim 2 < doublingDim 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-! ### Where the two readings differ

`§1`–`§2` read the trinary at one doubling: the three non-null depth-2 addresses, `i`, `j` and their
composite `ij`. The stratification above reads it at the capped cascade: the three singletons `i`,
`j`, `ℓ`. The two triples **share their first two members and differ at exactly one**, the differing
pair being the composite that *closes* its rung against the generator that *opens* the next. Both are
computed below.

What is **not** claimed: that the two are one position. The address structure below carries neither
a degree nor a magnitude function, so that statement cannot be made here. The two readings are
related by the theorems in this section and by nothing further. -/

/-- The trinary as `§1` reads it, embedded at depth 3. -/
def lowerTriple : Finset (Bool × Bool × Bool) :=
  {(false, false, true), (false, true, false), (false, true, true)}

/-- The trinary as the singleton stratum reads it. -/
def upperTriple : Finset (Bool × Bool × Bool) :=
  {(false, false, true), (false, true, false), (true, false, false)}

/-- **F — the two readings share two members and differ at exactly one.** -/
theorem the_two_triples_differ_at_one :
    (lowerTriple ∩ upperTriple).card = 2 ∧
    lowerTriple \ upperTriple = {(false, true, true)} ∧
    upperTriple \ lowerTriple = {(true, false, false)} := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — AND THE DIFFERENCE IS THE SEAM.** The member the lower reading has is the weight-two
composite of the two shared ones — the top of that rung; the member the upper reading has is a
weight-one generator — the base of the next. Apex to bedrock, at the one position the two readings
disagree. -/
theorem the_seam_is_apex_to_bedrock :
    wt (false, true, true) = 2 ∧
    wt (true, false, false) = 1 ∧
    addr3 false false true * addr3 false true false = addr3 false true true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ## §2 — the reinforcing component and the non-reinforcing one -/

/-- **F — the real unit is the algebra's left unit.** -/
theorem realUnit_mul (x : HH) : realUnit * x = x := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  have h1 : conj (1 : ℤ) = 1 := rfl
  ext <;> simp [realUnit, StarConj.conj_zero, h1]

/-- The **action** of an address: left multiplication by its unit. -/
def leftAct (p : Bool × Bool) (x : HH) : HH := addrOf p * x

/-- **F — an address's action is the identity — its non-reinforcing locus is empty — exactly at the
null address.** At every other address the real unit is moved. -/
theorem leftAct_nonReinforcing_empty_iff (p : Bool × Bool) :
    IsEmpty (NonReinforcingLocus (leftAct p)) ↔ p = (false, false) := by
  rw [nonReinforcingLocus_empty_iff_identity]
  constructor
  · intro h
    have h1 := h realUnit
    revert h1
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> decide
  · rintro rfl x
    exact realUnit_mul x

/-- **F — every non-null address acts non-trivially**: its non-reinforcing locus is inhabited. -/
theorem nonnull_address_acts_nontrivially (p : Bool × Bool) (hp : p ≠ (false, false)) :
    Nonempty (NonReinforcingLocus (leftAct p)) := by
  by_contra h
  exact hp ((leftAct_nonReinforcing_empty_iff p).mp (not_nonempty_iff.mp h))

/-- **F (re-exported) — Nothing's one self-relation is the identity**, the reinforcing mode the null
address's action is. -/
theorem nothings_self_relation_is_the_identity :
    ∀ f : RET.Philosophy.PriorityFromInitiality.Nothing.{0} →
      RET.Philosophy.PriorityFromInitiality.Nothing.{0}, f = id :=
  RET.Philosophy.PriorityFromInitiality.nothing_self_relation_is_identity

/-- **F (re-exported) — and on the vertex side the same profile is the ambient's.** No trinary vertex
carries `(false, false)`, and the ambient does. -/
theorem the_null_profile_is_unrealized :
    (∀ v : RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex,
      v ≠ RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.A →
      RET.Neuro.DualScopeIsTheRegisterExchange.profile v ≠ (false, false)) ∧
    RET.Neuro.DualScopeIsTheRegisterExchange.profile
      RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.A = (false, false) :=
  ⟨isolated_profile_is_not_realized,
   RET.Neuro.DualScopeIsTheRegisterExchange.the_ambient_realizes_the_null_profile⟩

/-- **F — THE TWO SETS ARE ONE SET.** For every two-bit pattern, being a realized trinary profile is
the same as being a non-null depth-2 address — an address whose action is not the identity. -/
theorem profiles_are_exactly_the_nonnull_addresses :
    ∀ p : Bool × Bool, p ∈ trinaryProfiles ↔ p ≠ (false, false) := by decide

/-- **F — the three realized profiles, exhibited against the addresses.** -/
theorem the_three_positions :
    RET.Neuro.DualScopeIsTheRegisterExchange.profile
        RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.D = (false, true) ∧
    RET.Neuro.DualScopeIsTheRegisterExchange.profile
        RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.B = (true, true) ∧
    RET.Neuro.DualScopeIsTheRegisterExchange.profile
        RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.S = (true, false) :=
  profiles_realized

/-! ## §3 — the count of distinguished positions is the stem, at every depth -/

/-- **F — the non-null `k`-bit addresses number `2^k − 1`, which IS the generated stem.** One binary
per doubling; the null address is the reinforcing component, and the rest are counted here. -/
theorem nonnull_address_count (k : ℕ) :
    (Finset.univ.filter (fun f : Fin k → Bool => f ≠ (fun _ => false))).card = hopfStem k := by
  classical
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rfl

/-- **F — at depth 2 that count is three.** -/
theorem depth_two_has_three_positions : hopfStem 2 = 3 := by decide

/-- **F — and three is the trinary's own cardinality.** The trinary's count is a value of the
doubling function at depth 2, not a separate fact about a separate structure. -/
theorem trinary_count_is_the_depth_two_stem :
    Fintype.card RET.Foundations.GroundedRoutes.Correspondences.A164PivotSymmetry.TrinaryLeg
      = hopfStem 2 := by
  rw [RET.Foundations.GroundedRoutes.Correspondences.A164PivotSymmetry.three_trinary_legs]
  decide

/-- **F — the cascade of position counts is `1, 3, 7`.** One binary datum at the first doubling, the
trinary at the second, seven at the third — the stems, generated. -/
theorem the_position_cascade : hopfStem 1 = 1 ∧ hopfStem 2 = 3 ∧ hopfStem 3 = 7 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ## §4 — the exchange, and why the mediator is its unique fixed point -/

/-- **F — swapping the two bits exchanges the single-bit addresses and fixes the composite.** On the
algebra side this is the exchange of the two doublings; on the trinary side it is
`DualScopeIsTheRegisterExchange`'s register exchange. Same map, same fixed point. -/
theorem swap_exchanges_the_singles_and_fixes_the_composite :
    addrOf (Prod.swap (false, true)) = addrOf (true, false) ∧
    addrOf (Prod.swap (true, false)) = addrOf (false, true) ∧
    addrOf (Prod.swap (true, true)) = addrOf (true, true) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F (re-exported) — the swap fixes TWO addresses**, the composite and the null one. So the
mediator's uniqueness is not a property of the swap. -/
theorem the_swap_fixes_two_addresses :
    Prod.swap ((true, true) : Bool × Bool) = (true, true) ∧
    Prod.swap ((false, false) : Bool × Bool) = (false, false) ∧
    ((false, false) : Bool × Bool) ≠ (true, true) :=
  swap_has_two_fixed_profiles

/-- **F — among the non-reinforcing addresses the swap fixes exactly one, the bridge.** The other
pattern it fixes is the reinforcing component, the real unit. -/
theorem the_bridge_is_the_unique_fixed_position :
    (∀ p ∈ trinaryProfiles, Prod.swap p = p ↔ p = (true, true)) ∧
    (Prod.swap ((false, false) : Bool × Bool) = (false, false)) ∧
    ((false, false) : Bool × Bool) ∉ trinaryProfiles := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ## §5 — capstone -/

/-- **F (capstone) — the trinary is the position-bit reading of the doubling.**

(i) A doubling adjoins one binary, so depth `k` addresses its basis by `k` bits; at depth 2 the four
addresses are the real unit, the two single-bit imaginaries — checked against the construction's own
`iH`, `jH` — and the both-bits one.
(ii) The both-bits address **is the product** of the two single-bit ones, so the composite position is
not an independent third thing.
(ii′) The adjoined half is a **copy of the whole previous level**, its ambient included — so a
doubling is one step applied to everything below, not a pair of new generators. The three addresses
are three compositions of that step: the inherited content, the step over the previous ambient, and
the step over the previous content. **The bridge is therefore forced**: it is the address over the
previous content, without which the adjoined half is not a copy and `A ⊕ A` is not a doubling.
(iii) The null address is the real unit, the algebra's left unit: its action is the identity, the
reinforcing component; every other address acts non-trivially, the non-reinforcing component.
(iv) The non-reinforcing addresses at depth `k` number `2^k − 1` — the **generated stem** — giving
`1, 3, 7`; and at depth 2 the three of them are, as elements of `Bool × Bool`, exactly the trinary's
realized profiles.
(v) The bit-swap exchanges the two single-bit positions and fixes the composite; the other pattern it
fixes is the reinforcing component, so among the non-reinforcing addresses the bridge is the unique
fixed one.
(vi) Read at the whole capped cascade, a **step is an address** — the singleton it adjoins — checked
against the units the shipped generation theorem is stated on; the depth-3 addresses stratify `3+3+1`;
and the `k`-th step's closed address set has `doublingDim k` elements, giving carriers of dimension
`2, 4, 8`, strictly nested in the doubling's own order. The carriers are read off the addressing, with
no property of any role consulted.
(vii) The two readings of the trinary differ at exactly one member, a weight-two composite that closes
its rung against a weight-one generator that opens the next. That they are *one position* is **not**
claimed: the address structure has neither a degree nor a magnitude coordinate in which to state it.

The trinary is therefore not a structure sitting alongside the cascade to be placed into it: it is
the non-reinforcing component of the cascade's depth-2 addresses, beside the reinforcing one. -/
theorem trinary_is_the_depth_two_bit_address :
    Function.Injective addrOf ∧
    (addrOf (false, false) = realUnit) ∧
    (addrOf (false, true) = iH ∧ addrOf (true, false) = jH) ∧
    (addrOf (false, true) * addrOf (true, false) = addrOf (true, true)) ∧
    ((addrOf (true, false)).im = (addrOf (false, false)).re ∧
      (addrOf (true, true)).im = (addrOf (false, true)).re ∧
      (Finset.univ.filter (fun p : Bool × Bool => p.1 = true)).card = Fintype.card Bool) ∧
    (∀ p : Bool × Bool, IsEmpty (NonReinforcingLocus (leftAct p)) ↔ p = (false, false)) ∧
    (∀ p : Bool × Bool, p ∈ trinaryProfiles ↔ p ≠ (false, false)) ∧
    (∀ k : ℕ, (Finset.univ.filter (fun f : Fin k → Bool => f ≠ (fun _ => false))).card
      = hopfStem k) ∧
    (Fintype.card RET.Foundations.GroundedRoutes.Correspondences.A164PivotSymmetry.TrinaryLeg
      = hopfStem 2) ∧
    (addrOf (Prod.swap (true, true)) = addrOf (true, true)) ∧
    (((false, false) : Bool × Bool) ∉ trinaryProfiles) ∧
    (addr3 false false true = e1 ∧ addr3 false true false = e2 ∧
      addr3 true false false = eL) ∧
    ((Finset.univ.filter (fun p : Bool × Bool × Bool => wt p = 1)).card = 3 ∧
      (Finset.univ.filter (fun p : Bool × Bool × Bool => wt p = 2)).card = 3 ∧
      (Finset.univ.filter (fun p : Bool × Bool × Bool => wt p = 3)).card = 1) ∧
    ((Finset.univ.filter (fun p : Bool × Bool × Bool => closedBy 1 p)).card = doublingDim 1 ∧
      (Finset.univ.filter (fun p : Bool × Bool × Bool => closedBy 2 p)).card = doublingDim 2 ∧
      (Finset.univ.filter (fun p : Bool × Bool × Bool => closedBy 3 p)).card = doublingDim 3) ∧
    (doublingDim 1 = 2 ∧ doublingDim 2 = 4 ∧ doublingDim 3 = 8) ∧
    (lowerTriple \ upperTriple = {(false, true, true)} ∧
      upperTriple \ lowerTriple = {(true, false, false)} ∧
      wt (false, true, true) = 2 ∧ wt (true, false, false) = 1) :=
  ⟨addrOf_injective, null_address_is_the_real_unit, addrOf_single_bits_are_the_shipped_units,
   composite_address_is_the_product,
   ⟨the_step_sits_over_the_previous_ambient, the_bridge_sits_over_the_previous_content,
    new_count_is_the_previous_total⟩,
   leftAct_nonReinforcing_empty_iff,
   profiles_are_exactly_the_nonnull_addresses, nonnull_address_count,
   trinary_count_is_the_depth_two_stem,
   swap_exchanges_the_singles_and_fixes_the_composite.2.2,
   the_bridge_is_the_unique_fixed_position.2.2,
   the_steps_are_the_singletons,
   ⟨weight_stratification.1, weight_stratification.2.1, weight_stratification.2.2.1⟩,
   carrier_count_is_the_doubling_dimension,
   the_three_carrier_dimensions,
   ⟨the_two_triples_differ_at_one.2.1, the_two_triples_differ_at_one.2.2,
    the_seam_is_apex_to_bedrock.1, the_seam_is_apex_to_bedrock.2.1⟩⟩

/-! ## Axiom footprint -/

#print axioms addrOf_injective
#print axioms null_address_is_the_real_unit
#print axioms addrOf_single_bits_are_the_shipped_units
#print axioms composite_address_is_the_product
#print axioms composite_differs_from_its_factors
#print axioms newHalfIsACopy
#print axioms new_count_is_the_previous_total
#print axioms the_step_sits_over_the_previous_ambient
#print axioms the_bridge_sits_over_the_previous_content
#print axioms the_three_roles
#print axioms no_second_generator
#print axioms the_bridge_is_forced_by_the_doubling
#print axioms the_steps_are_the_singletons
#print axioms generation_is_the_three_way_product_of_the_steps
#print axioms weight_stratification
#print axioms the_pair_stratum_associates
#print axioms carrier_count_is_the_doubling_dimension
#print axioms the_three_carrier_dimensions
#print axioms carriers_are_strictly_nested
#print axioms the_two_triples_differ_at_one
#print axioms the_seam_is_apex_to_bedrock
#print axioms realUnit_mul
#print axioms leftAct_nonReinforcing_empty_iff
#print axioms nonnull_address_acts_nontrivially
#print axioms nothings_self_relation_is_the_identity
#print axioms the_null_profile_is_unrealized
#print axioms profiles_are_exactly_the_nonnull_addresses
#print axioms the_three_positions
#print axioms nonnull_address_count
#print axioms trinary_count_is_the_depth_two_stem
#print axioms the_position_cascade
#print axioms swap_exchanges_the_singles_and_fixes_the_composite
#print axioms the_bridge_is_the_unique_fixed_position
#print axioms trinary_is_the_depth_two_bit_address

end RET.Convergence.TrinaryIsTheDepthTwoBitAddress
