/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheRankIsTheNumberOfLegsCarried — the weight of a depth-2 address is the number of the arrow's legs
  it carries; it runs `0, 1, 2` over the real unit, the two single-bit units and their product, is
  bounded by the leg count, and weight `3` first occurs at depth 3, as the address whose generator
  triple has nonzero associator while every depth-2 triple associates

## §1 — the weight of a depth-2 address

`wt2 p` counts the bits of `p : Bool × Bool` that are set: at how many of the two doublings the unit
`addrOf p` is the imaginary half (`TrinaryIsTheDepthTwoBitAddress.addrOf`). The weights sort the four
units into three rungs (`weights_are_the_rungs`):

* weight `0` exactly at the real unit `oneH`;
* weight `1` exactly at `iH` and `jH`;
* weight `2` exactly at `iH * jH`,

with counts `1, 2, 1`, summing to `2²`. On the views `A, D, S, B`, carried to cells by
`TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.ends`, the weights are `0, 1, 1, 2` (`views_weights`).

## §2 — the weight is the number of legs carried

`legAddr s` is the cell whose in-end is within when the return leg is in `s` and whose out-end is
within when the forward leg is in `s`. It is a bijection `Finset Leg ≃ Bool × Bool`
(`legAddr_bijective`); it sends the empty set to the ambient's cell, each single leg to that leg's
cell (`legAddr_singleton`) and both legs to the bridge's cell (`legAddr_empty_and_univ`). Then

  > `weight_is_legs_carried` — `wt2 (legAddr s) = s.card`,

so every depth-2 weight is at most the number of legs, `Fintype.card Leg = 2`
(`weight_le_leg_card`). The units of the two single-leg addresses multiply to the unit of the
both-legs address (`the_two_legs_compose_to_the_bridge`).

## §3 — weight three is the depth-3 break

At depth 3 (`TrinaryIsTheDepthTwoBitAddress.addr3`, `wt`) exactly one address has weight `3`, the
all-bits address (`the_weight_three_address_is_unique`). Its generator triple — the three weight-one
addresses, which are the steps `e1, e2, eL` — has nonzero associator, while every triple of depth-2
elements associates (`weight_three_is_the_break`, from
`CayleyDicksonLevelAlgebra.level_two_associative` and
`TrinaryIsTheDepthTwoBitAddress.generation_is_the_three_way_product_of_the_steps`).

## §4 — at every depth

`wtk f` counts the set bits of `f : Fin k → Bool`. The weight strata partition the `2^k` addresses
(`weight_strata_partition`). Every depth-`k` weight is at most the leg count exactly when `k ≤ 2`
(`weights_within_the_legs_iff`), and the non-null count `hopfStem k = 2^k − 1` equals the number
`k + 1` of weights exactly at `k = 2` (`stem_eq_weight_count_iff`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TrinaryIsTheDepthTwoBitAddress
import RET.Convergence.ThePositionsAreTheAnticommutingUnits
import RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
import RET.Convergence.CayleyDicksonLevelAlgebra
import RET.Philosophy.TheTwoLegsAreTheMinimalBinary
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheRankIsTheNumberOfLegsCarried

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Convergence.TrinaryIsTheDepthTwoBitAddress (addrOf addr3 wt)
open RET.Convergence.ThePositionsAreTheAnticommutingUnits (kH oneH)
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds (Cell ends legCell)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg leg_card)
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Convergence.HopfStemFromDoublingDepth (hopfStem)

/-- The shipped associator `(xy)z − x(yz)` on the depth-3 level. -/
abbrev assoc3 (x y z : OO) : OO :=
  RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator x y z

/-! ## §1 — the weight of a depth-2 address -/

/-- The **weight** of a depth-2 address: the number of its set bits. -/
def wt2 (p : Bool × Bool) : ℕ := p.1.toNat + p.2.toNat

/-- **F — weight `0` exactly at the real unit.** -/
theorem weight_zero_iff (p : Bool × Bool) : wt2 p = 0 ↔ addrOf p = oneH := by
  revert p; decide

/-- **F — weight `1` exactly at `iH` and `jH`.** -/
theorem weight_one_iff (p : Bool × Bool) : wt2 p = 1 ↔ addrOf p = iH ∨ addrOf p = jH := by
  revert p; decide

/-- **F — weight `2` exactly at `iH * jH`.** -/
theorem weight_two_iff (p : Bool × Bool) : wt2 p = 2 ↔ addrOf p = iH * jH := by
  revert p; decide

/-- **F — the weight strata number `1, 2, 1`, and together they are the `2²` addresses.** -/
theorem weight_counts :
    (Finset.univ.filter (fun p : Bool × Bool => wt2 p = 0)).card = 1 ∧
    (Finset.univ.filter (fun p : Bool × Bool => wt2 p = 1)).card = 2 ∧
    (Finset.univ.filter (fun p : Bool × Bool => wt2 p = 2)).card = 1 ∧
    1 + 2 + 1 = Fintype.card (Bool × Bool) ∧ Fintype.card (Bool × Bool) = 2 ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **F — THE WEIGHTS ARE THE RUNGS.** Weight `0` is the real unit, weight `1` the two single-bit units,
weight `2` their product; the strata number `1, 2, 1`. -/
theorem weights_are_the_rungs :
    (∀ p : Bool × Bool, wt2 p = 0 ↔ addrOf p = oneH) ∧
    (∀ p : Bool × Bool, wt2 p = 1 ↔ addrOf p = iH ∨ addrOf p = jH) ∧
    (∀ p : Bool × Bool, wt2 p = 2 ↔ addrOf p = iH * jH) ∧
    (Finset.univ.filter (fun p : Bool × Bool => wt2 p = 0)).card = 1 ∧
    (Finset.univ.filter (fun p : Bool × Bool => wt2 p = 1)).card = 2 ∧
    (Finset.univ.filter (fun p : Bool × Bool => wt2 p = 2)).card = 1 :=
  ⟨weight_zero_iff, weight_one_iff, weight_two_iff, weight_counts.1, weight_counts.2.1,
   weight_counts.2.2.1⟩

/-- **F — the views' weights are `0, 1, 1, 2` at `A, D, S, B`.** -/
theorem views_weights :
    wt2 (ends .A) = 0 ∧ wt2 (ends .D) = 1 ∧ wt2 (ends .S) = 1 ∧ wt2 (ends .B) = 2 := by
  decide

/-! ## §2 — the weight is the number of legs carried -/

/-- The cell **carrying** a set of legs: in-end within when the return leg is carried, out-end within
when the forward leg is carried. -/
def legAddr (s : Finset Leg) : Bool × Bool :=
  (decide (Leg.back ∈ s), decide (Leg.forward ∈ s))

/-- **F — a single leg is carried by its own cell.** -/
theorem legAddr_singleton (l : Leg) : legAddr {l} = legCell l := by
  cases l <;> decide

/-- **F — no leg is carried by the ambient's cell, both legs by the bridge's cell.** -/
theorem legAddr_empty_and_univ : legAddr ∅ = ends .A ∧ legAddr Finset.univ = ends .B := by
  decide

/-- **F — every cell carries exactly one set of legs.** -/
theorem legAddr_bijective : Function.Bijective legAddr := by
  decide

/-- **F — THE WEIGHT IS THE NUMBER OF LEGS CARRIED.** -/
theorem weight_is_legs_carried (s : Finset Leg) : wt2 (legAddr s) = s.card := by
  revert s; decide

/-- **F — so every depth-2 weight is at most the leg count.** -/
theorem weight_le_leg_card (p : Bool × Bool) : wt2 p ≤ Fintype.card Leg := by
  obtain ⟨s, rfl⟩ := legAddr_bijective.2 p
  rw [weight_is_legs_carried]
  exact Finset.card_le_univ s

/-- **F — the leg count is attained, at the bridge's cell alone.** -/
theorem weight_eq_leg_card_iff (p : Bool × Bool) : wt2 p = Fintype.card Leg ↔ p = ends .B := by
  rw [leg_card]; revert p; decide

/-- **F — the units of the two single-leg cells multiply to the unit of the both-legs cell.** -/
theorem the_two_legs_compose_to_the_bridge :
    addrOf (legAddr {Leg.forward}) * addrOf (legAddr {Leg.back}) = addrOf (legAddr Finset.univ) ∧
    addrOf (legAddr Finset.univ) = kH := by
  decide

/-! ## §3 — weight three is the depth-3 break -/

/-- **F — exactly one depth-3 address has weight `3`: the all-bits address.** -/
theorem the_weight_three_address_is_unique :
    Finset.univ.filter (fun p : Bool × Bool × Bool => wt p = 3) = {(true, true, true)} := by
  decide

/-- **F — the weight-one addresses are the three single-bit addresses below it, and they are the
steps `e1, e2, eL`.** -/
theorem its_generators_are_the_steps :
    Finset.univ.filter (fun p : Bool × Bool × Bool => wt p = 1) =
      {(false, false, true), (false, true, false), (true, false, false)} ∧
    addr3 false false true = e1 ∧ addr3 false true false = e2 ∧ addr3 true false false = eL := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- **F — WEIGHT THREE IS THE BREAK.** Every triple of depth-2 elements associates; exactly one depth-3
address has weight `3`; and its generator triple, the three weight-one addresses, has nonzero
associator. -/
theorem weight_three_is_the_break :
    (∀ x y z : HH, (x * y) * z = x * (y * z)) ∧
    Finset.univ.filter (fun p : Bool × Bool × Bool => wt p = 3) = {(true, true, true)} ∧
    assoc3 (addr3 false false true) (addr3 false true false) (addr3 true false false) ≠ 0 :=
  ⟨RET.Convergence.CayleyDicksonLevelAlgebra.level_two_associative,
   the_weight_three_address_is_unique,
   RET.Convergence.TrinaryIsTheDepthTwoBitAddress.generation_is_the_three_way_product_of_the_steps⟩

/-- **F — no depth-2 address reaches weight `3`, while a depth-3 address does.** -/
theorem weight_three_first_at_depth_three :
    (∀ p : Bool × Bool, wt2 p < 3) ∧ wt (true, true, true) = 3 := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ## §4 — at every depth -/

/-- The **weight** of a depth-`k` address: the number of its set bits. -/
def wtk {k : ℕ} (f : Fin k → Bool) : ℕ := (Finset.univ.filter (fun i => f i = true)).card

theorem wtk_le {k : ℕ} (f : Fin k → Bool) : wtk f ≤ k := by
  unfold wtk
  calc (Finset.univ.filter (fun i => f i = true)).card ≤ (Finset.univ : Finset (Fin k)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = k := by simp

theorem wtk_all_true (k : ℕ) : wtk (fun _ : Fin k => true) = k := by
  simp [wtk]

/-- **F — the weight strata partition the `2^k` addresses.** -/
theorem weight_strata_partition (k : ℕ) :
    ∑ w ∈ Finset.range (k + 1),
      (Finset.univ.filter (fun f : Fin k → Bool => wtk f = w)).card = 2 ^ k := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k → Bool)))
    (t := Finset.range (k + 1)) (f := wtk)
    (fun f _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (wtk_le f)))
  rw [← h, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **F — EVERY DEPTH-`k` WEIGHT IS AT MOST THE LEG COUNT EXACTLY WHEN `k ≤ 2`.** -/
theorem weights_within_the_legs_iff (k : ℕ) :
    (∀ f : Fin k → Bool, wtk f ≤ Fintype.card Leg) ↔ k ≤ 2 := by
  rw [leg_card]
  constructor
  · intro h
    have := h (fun _ => true)
    rwa [wtk_all_true] at this
  · intro hk f
    exact (wtk_le f).trans hk

theorem add_three_le_two_pow (k : ℕ) (hk : 3 ≤ k) : k + 3 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      rw [pow_succ]
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega

/-- **F — the non-null count `2^k − 1` equals the number `k + 1` of weights exactly at `k = 2`.** -/
theorem stem_eq_weight_count_iff (k : ℕ) : hopfStem k = k + 1 ↔ k = 2 := by
  unfold RET.Convergence.HopfStemFromDoublingDepth.hopfStem
  constructor
  · intro h
    rcases Nat.lt_or_ge k 3 with hk | hk
    · interval_cases k <;> simp_all
    · have := add_three_le_two_pow k hk
      omega
  · rintro rfl; rfl

/-! ## §5 — capstone -/

/-- **F (capstone) — the weight of an address is the number of legs it carries.**

(i) The depth-2 weights are `0` at the real unit, `1` at `iH` and `jH`, `2` at `iH * jH`, with counts
`1, 2, 1`; on the views `A, D, S, B` they are `0, 1, 1, 2`.
(ii) The cell carrying a set of legs is a bijection onto the cells, and its weight is the number of
legs carried; so every depth-2 weight is at most `Fintype.card Leg = 2`, attained at the bridge's cell
alone.
(iii) Every depth-2 triple associates; at depth 3 exactly one address has weight `3`, and its generator
triple has nonzero associator.
(iv) The weight strata partition the `2^k` depth-`k` addresses; every depth-`k` weight is within the
leg count exactly when `k ≤ 2`; and `2^k − 1 = k + 1` exactly at `k = 2`. -/
theorem the_rank_is_the_number_of_legs_carried :
    ((∀ p : Bool × Bool, wt2 p = 0 ↔ addrOf p = oneH) ∧
      (∀ p : Bool × Bool, wt2 p = 1 ↔ addrOf p = iH ∨ addrOf p = jH) ∧
      (∀ p : Bool × Bool, wt2 p = 2 ↔ addrOf p = iH * jH)) ∧
    (wt2 (ends .A) = 0 ∧ wt2 (ends .D) = 1 ∧ wt2 (ends .S) = 1 ∧ wt2 (ends .B) = 2) ∧
    Function.Bijective legAddr ∧
    (∀ s : Finset Leg, wt2 (legAddr s) = s.card) ∧
    (∀ p : Bool × Bool, wt2 p ≤ Fintype.card Leg) ∧
    Fintype.card Leg = 2 ∧
    ((∀ x y z : HH, (x * y) * z = x * (y * z)) ∧
      Finset.univ.filter (fun p : Bool × Bool × Bool => wt p = 3) = {(true, true, true)} ∧
      assoc3 (addr3 false false true) (addr3 false true false) (addr3 true false false) ≠ 0) ∧
    (∀ k : ℕ, ∑ w ∈ Finset.range (k + 1),
      (Finset.univ.filter (fun f : Fin k → Bool => wtk f = w)).card = 2 ^ k) ∧
    (∀ k : ℕ, (∀ f : Fin k → Bool, wtk f ≤ Fintype.card Leg) ↔ k ≤ 2) ∧
    (∀ k : ℕ, hopfStem k = k + 1 ↔ k = 2) :=
  ⟨⟨weight_zero_iff, weight_one_iff, weight_two_iff⟩, views_weights, legAddr_bijective,
   weight_is_legs_carried, weight_le_leg_card, leg_card, weight_three_is_the_break,
   weight_strata_partition, weights_within_the_legs_iff, stem_eq_weight_count_iff⟩

/-! ## Axiom footprint -/

#print axioms weight_zero_iff
#print axioms weight_one_iff
#print axioms weight_two_iff
#print axioms weight_counts
#print axioms weights_are_the_rungs
#print axioms views_weights
#print axioms legAddr_singleton
#print axioms legAddr_empty_and_univ
#print axioms legAddr_bijective
#print axioms weight_is_legs_carried
#print axioms weight_le_leg_card
#print axioms weight_eq_leg_card_iff
#print axioms the_two_legs_compose_to_the_bridge
#print axioms the_weight_three_address_is_unique
#print axioms its_generators_are_the_steps
#print axioms weight_three_is_the_break
#print axioms weight_three_first_at_depth_three
#print axioms weight_strata_partition
#print axioms weights_within_the_legs_iff
#print axioms add_three_le_two_pow
#print axioms stem_eq_weight_count_iff
#print axioms the_rank_is_the_number_of_legs_carried

end RET.Convergence.TheRankIsTheNumberOfLegsCarried
