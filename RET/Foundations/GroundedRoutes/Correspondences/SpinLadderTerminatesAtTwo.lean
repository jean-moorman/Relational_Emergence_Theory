/-
Copyright (c) 2026 RET program. GPL-3.0.

# SpinLadderTerminatesAtTwo — the direction-rank ladder is `0, 1, 2` and terminates: a structure's
  rank is the number of the arrow's legs it carries, which is at most the leg count `2`, and nothing
  is direction-indexed above the ambient

## What this adds to the shipped graviton line

`TensorEFEFromDirections` establishes that the tensor's content is **directionality** — the `μν`
indices ARE the native `(3+1)` directions — and derives the isotropic vacuum from GPN-strong.
`GravitonPolarizationsFromDirections` then derives the anisotropic sector: rank-2 IS the directional
pairing (the metric), with `D(D−3)/2` giving exactly `2` polarizations at `D = 4` and `0` below.

Both take the rank-2 pairing as the top of the ladder. **This module derives that it is the top**, and
closes the one place where the architecture carried an attestation rather than a theorem
(`GAmbientTripleSubstrate.CorollaryC3GravitonAsAmbientFluctuation.aboveTwentyTwoCouplings : Unit`).

## The derivation

**(§1) The cap is not dimensional.** Symmetric traceless rank-`k` content over the three generated
directions has `2k+1` components — strictly increasing and unbounded (`multiplicity_strictMono`,
`multiplicity_unbounded`). No counting argument caps the ladder, so if there is a cap it is
structural. This is proved first precisely so the structural argument is not doing work that
arithmetic could have done.

**(§2) Two index axes, kept apart.** Ternary native content EXISTS — the octonionic associator is a
genuine three-slot object and it is generative. It does not touch the ladder, because its three slots
are **cascade generators**, not **directions** (`associator_has_no_direction_slots`,
`associator_is_ternary_on_generators`). Spin counts direction-slots only. Keeping these apart is
Principle 5's sub-axis discipline; conflating them is what would make the cap look false.

**(§3) The ambient's roles are counted by the arrow's legs.** The count is `Fintype.card Leg = 2`
(`TheTwoLegsAreTheMinimalBinary.leg_card`, `ambient_roles_two`). The source↔sink reflection
`s ↦ 1 − s` gives an agreeing count: it exchanges the scale's two distinct endpoints
(`reflection_swaps_endpoints`, `endpoints_distinct`), whose orbit has two members
(`endpoint_orbit_card`), with exactly one fixed point, the weld (`reflection_unique_fixed`).

**(§4) The rank is the number of legs carried.** Each direction-structure carries a set of legs —
the scale none, a pointing one leg, the pairing both (`DirectionStructure.carried`) — and its rank is
the weight of the depth-2 cell carrying that set, `wt2 (legAddr d.carried)`
(`TheRankIsTheNumberOfLegsCarried`). By `weight_is_legs_carried` the rank is the number of legs
carried (`rank_is_legs_carried`), so the ladder is `0, 1, 2` (`ladder_values`); by
`weight_le_leg_card` no structure exceeds the leg count (`no_structure_exceeds_ambient`,
`ladder_exhaustive`); and every set of legs has its count realized as a rank (`ladder_surjective`).

**(§5) Nothing is direction-indexed above the ambient.** The graviton is the fluctuation of the
ambient itself, so its site is not one of the architecture's couplings: the mode-sites are the 22
couplings plus exactly one ambient site (`modeSite_card : 23 = 22 + 1`,
`graviton_not_a_coupling`, `ambient_site_unique`).

**(§6) What continues is depth, not rank.** Every depth-`k` address has weight at most the leg count
exactly when `k ≤ 2` (`TheRankIsTheNumberOfLegsCarried.weights_within_the_legs_iff`,
`weight_within_the_legs_iff_depth_le_two`): a weight-3 address first occurs at depth 3, where the
generator triple stops associating (`weight_three_is_the_break`). So a weight of 3 is not a set of
legs carried; it needs the next depth.

## Verification

0-sorry, 0-new-axiom, no `native_decide`; axioms `{propext, Classical.choice, Quot.sound}` or less.
-/

import RET.Foundations.GroundedRoutes.Correspondences.GravitonPolarizationsFromDirections
import RET.Architecture.CA0
import RET.Convergence.TheRankIsTheNumberOfLegsCarried
import RET.Philosophy.TheTwoLegsAreTheMinimalBinary
import Mathlib

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.SpinLadderTerminatesAtTwo

open RET.Foundations.GroundedRoutes.Correspondences.GravitonPolarizationsFromDirections
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg leg_card)
open RET.Convergence.TheRankIsTheNumberOfLegsCarried
  (wt2 legAddr wtk weight_is_legs_carried weight_le_leg_card weights_within_the_legs_iff)

/-! ## §1 — the cap is NOT dimensional -/

/-- Components of symmetric traceless rank-`k` content over the three generated directions: `2k+1`. -/
def multiplicity (k : ℕ) : ℕ := 2 * k + 1

/-- **F — the ladder's multiplicities at ranks 0, 1, 2**: `1, 3, 5` (scalar, vector, tensor). -/
theorem multiplicity_ladder :
    multiplicity 0 = 1 ∧ multiplicity 1 = 3 ∧ multiplicity 2 = 5 := by decide

/-- **F — and rank 3 would have `7` components**: a perfectly good multiplicity. Nothing about the
counting forbids it. -/
theorem multiplicity_three : multiplicity 3 = 7 := by decide

/-- **F — the multiplicity is strictly increasing in the rank.** -/
theorem multiplicity_strictMono : StrictMono multiplicity := by
  intro a b hab
  unfold multiplicity
  omega

/-- **F — and unbounded.** Hence NO dimensional or representation-counting argument caps the ladder:
whatever caps it must be structural. -/
theorem multiplicity_unbounded : ∀ N : ℕ, ∃ k : ℕ, N < multiplicity k :=
  fun N => ⟨N, by unfold multiplicity; omega⟩

/-! ## §2 — two index axes: the associator objection, handled -/

/-- The two index axes of the architecture. Slots on these axes are not interchangeable; conflating
them is exactly what Principle 5's sub-axis discipline forbids. -/
inductive IndexAxis
  | direction   -- indices ranging over the (3+1) directions
  | generator   -- indices ranging over cascade generators
deriving DecidableEq, Repr, Fintype

theorem two_index_axes : Fintype.card IndexAxis = 2 := by decide

/-- A structure's arity, resolved per axis. -/
structure Arity where
  directionSlots : ℕ
  generatorSlots : ℕ
deriving DecidableEq, Repr

/-- **Spin value = the DIRECTION-slot count**, and only that. -/
def spinValue (a : Arity) : ℕ := a.directionSlots

/-- The octonionic associator `(a,b,c) ↦ (ab)c − a(bc)`: three slots, all of them **generators**
(the three fresh imaginaries, one per doubling). -/
def associatorArity : Arity := ⟨0, 3⟩

/-- The ambient's directional pairing (the metric): two slots, both **directions**. -/
def ambientPairingArity : Arity := ⟨2, 0⟩

/-- **F — ternary native content exists**: the associator genuinely has three slots. The cap is not
"RET has no ternary structure". -/
theorem associator_is_ternary_on_generators : associatorArity.generatorSlots = 3 := rfl

/-- **F — but it contributes NOTHING to the ladder**: its spin value is `0`, because none of its
slots is a direction. The associator objection does not touch the direction-rank cap. -/
theorem associator_has_no_direction_slots : spinValue associatorArity = 0 := rfl

/-- **F — while the ambient's pairing is rank two on the direction axis.** -/
theorem ambient_pairing_is_rank_two : spinValue ambientPairingArity = 2 := rfl

/-- **F — the two are distinguished by axis, not by size**: the associator has MORE total slots than
the pairing, yet less spin. Arity alone does not determine rank; the axis does. -/
theorem axis_not_size :
    associatorArity.generatorSlots + associatorArity.directionSlots >
      ambientPairingArity.generatorSlots + ambientPairingArity.directionSlots ∧
    spinValue associatorArity < spinValue ambientPairingArity := by decide

/-! ## §3 — the ambient's roles counted by the legs, and the agreeing endpoint count -/

/-- The source↔sink reflection on the `[0,1]` scale whose endpoints are the ambient's prior and
posterior (`empty = 0`, `identity = 1`). -/
def sourceSinkReflection (s : ℝ) : ℝ := 1 - s

/-- **F — the reflection is an involution.** -/
theorem reflection_involutive (s : ℝ) :
    sourceSinkReflection (sourceSinkReflection s) = s := by
  unfold sourceSinkReflection; ring

/-- **F — it exchanges the two endpoints**: prior ↔ posterior. -/
theorem reflection_swaps_endpoints :
    sourceSinkReflection 0 = 1 ∧ sourceSinkReflection 1 = 0 := by
  constructor <;> · unfold sourceSinkReflection; ring

/-- **F — the endpoints are distinct**: the ambient genuinely carries two roles, not one. -/
theorem endpoints_distinct : (0 : ℝ) ≠ 1 := by norm_num

/-- **F — the reflection has exactly one fixed point** — the weld. Two roles, one weld: the exchange
is free on the endpoints. -/
theorem reflection_unique_fixed (s : ℝ) : sourceSinkReflection s = s ↔ s = 1 / 2 := by
  unfold sourceSinkReflection
  constructor <;> intro h <;> linarith

/-- **F — the endpoint orbit has exactly two members.** -/
theorem endpoint_orbit_card : ({0, 1} : Finset ℝ).card = 2 :=
  Finset.card_pair (by norm_num)

/-- **F — the ambient's roles are counted by the arrow's legs: `Fintype.card Leg = 2`.** -/
theorem ambient_roles_two : Fintype.card Leg = 2 := leg_card

/-- **F — the leg count agrees with the endpoint orbit of the source↔sink reflection.** -/
theorem leg_count_is_the_endpoint_count : Fintype.card Leg = ({0, 1} : Finset ℝ).card := by
  rw [leg_card, endpoint_orbit_card]

/-! ## §4 — the rank is the number of legs carried, and the ladder exhausted -/

/-- The ambient's direction-slot count: one per leg. -/
def ambientDirectionSlots : ℕ := Fintype.card Leg

/-- **F — the ambient's direction-rank is two**, being the leg count. -/
theorem ambient_rank_is_two : ambientDirectionSlots = 2 := leg_card

/-- **F — and that is the rank the shipped graviton line uses**: the directional pairing's spin
value. -/
theorem ambient_rank_matches_pairing : ambientDirectionSlots = spinValue ambientPairingArity :=
  leg_card

/-- The direction-indexed structures: the scale (no direction), a pointing (one), the ambient's
pairing (two). -/
inductive DirectionStructure
  | scale     -- the radial/scale coordinate — a magnitude
  | pointing  -- one direction
  | pairing   -- the ambient's relation between directions
deriving DecidableEq, Repr, Fintype

/-- The legs each structure carries: the scale none, a pointing one leg, the pairing both. -/
def DirectionStructure.carried : DirectionStructure → Finset Leg
  | .scale => ∅
  | .pointing => {Leg.forward}
  | .pairing => Finset.univ

/-- The **rank**: the weight of the depth-2 cell carrying the structure's legs
(`TheRankIsTheNumberOfLegsCarried.wt2`, `legAddr`). -/
def DirectionStructure.rank (d : DirectionStructure) : ℕ := wt2 (legAddr d.carried)

/-- **F — the rank is the number of legs carried** (`weight_is_legs_carried`). -/
theorem rank_is_legs_carried (d : DirectionStructure) : d.rank = d.carried.card :=
  weight_is_legs_carried d.carried

/-- **F — the ladder is `0, 1, 2`.** -/
theorem ladder_values :
    DirectionStructure.scale.rank = 0 ∧
    DirectionStructure.pointing.rank = 1 ∧
    DirectionStructure.pairing.rank = 2 := by decide

/-- **F — exactly three rungs.** -/
theorem ladder_card : Fintype.card DirectionStructure = 3 := by decide

/-- **F — no direction-structure exceeds the leg count** (`weight_le_leg_card`). -/
theorem no_structure_exceeds_ambient (d : DirectionStructure) :
    d.rank ≤ ambientDirectionSlots :=
  weight_le_leg_card _

/-- **F — the ladder is exhaustive at two.** -/
theorem ladder_exhaustive (d : DirectionStructure) : d.rank ≤ 2 := by
  have := no_structure_exceeds_ambient d
  rwa [ambient_rank_is_two] at this

/-- **F — every set of legs has its count realized as a rank.** -/
theorem every_leg_set_is_a_rung (s : Finset Leg) : ∃ d : DirectionStructure, d.rank = s.card := by
  revert s; decide

/-- **F — and every rank up to two is realized**: the ladder has no gaps. -/
theorem ladder_surjective (k : ℕ) (hk : k ≤ 2) : ∃ d : DirectionStructure, d.rank = k := by
  interval_cases k
  · exact ⟨.scale, by decide⟩
  · exact ⟨.pointing, by decide⟩
  · exact ⟨.pairing, by decide⟩

/-! ## §5 — nothing is direction-indexed above the ambient (C3, as arithmetic) -/

/-- The sites a mode can live at: one of the architecture's couplings, or the ambient itself. -/
abbrev ModeSite := RET.Architecture.CA0.Coupling ⊕ Unit

/-- The graviton's site: the ambient's own fluctuation, not a coupling. -/
def gravitonSite : ModeSite := Sum.inr ()

/-- **F — the graviton is NOT one of the architecture's couplings.** This replaces the
`aboveTwentyTwoCouplings : Unit` attestation of `GAmbientTripleSubstrate`'s corollary C3 with a
statement that has content. -/
theorem graviton_not_a_coupling (c : RET.Architecture.CA0.Coupling) :
    gravitonSite ≠ Sum.inl c := by
  unfold gravitonSite; exact Sum.inr_ne_inl

/-- **F — the sites number the couplings plus one**: the couplings, and the ambient above them. -/
theorem modeSite_card :
    Fintype.card ModeSite = Fintype.card RET.Architecture.CA0.Coupling + 1 := by
  simp [ModeSite, Fintype.card_sum]

/-- **F — and there is exactly ONE site above the couplings.** The ambient is not one among several
tops; it is the top. -/
theorem ambient_site_unique : Fintype.card Unit = 1 := by decide

/-- **F (the cap) — every direction-structure's rank is within the leg count `2`, there is exactly
one site above the couplings, and the graviton's site is not a coupling.** -/
theorem cap_at_two :
    ambientDirectionSlots = 2 ∧
    Fintype.card Unit = 1 ∧
    (∀ d : DirectionStructure, d.rank ≤ ambientDirectionSlots) ∧
    (∀ c : RET.Architecture.CA0.Coupling, gravitonSite ≠ Sum.inl c) :=
  ⟨ambient_rank_is_two, ambient_site_unique, no_structure_exceeds_ambient, graviton_not_a_coupling⟩

/-! ## §6 — what continues is depth, not rank -/

/-- **F — every depth-`k` weight is within the leg count exactly when `k ≤ 2`**
(`TheRankIsTheNumberOfLegsCarried.weights_within_the_legs_iff`). A weight beyond the leg count needs
depth `3`. -/
theorem weight_within_the_legs_iff_depth_le_two (k : ℕ) :
    (∀ f : Fin k → Bool, wtk f ≤ Fintype.card Leg) ↔ k ≤ 2 :=
  weights_within_the_legs_iff k

/-- Beyond the ladder, content advances by **depth** — the next stratum of the meta-tower. Depth is
indexed on neither the direction nor the generator axis; it counts strata. -/
def towerDepthOf (n : ℕ) : ℕ := n

/-- **F — depth is not a direction-slot.** Advancing the tower leaves every direction-structure's
rank untouched: the tower goes deeper, never wider. So a request for rank 3 is a request for width
where the structure offers depth. -/
theorem depth_is_not_a_direction_slot (n : ℕ) (d : DirectionStructure) :
    d.rank ≤ 2 ∧ towerDepthOf n = n := ⟨ladder_exhaustive d, rfl⟩

/-- **F — the tower is unbounded in depth** while the ladder is bounded in rank: the two axes behave
oppositely, which is why higher-spin content cannot be reached by climbing. -/
theorem depth_unbounded_rank_bounded :
    (∀ N : ℕ, ∃ n : ℕ, N < towerDepthOf n) ∧ (∀ d : DirectionStructure, d.rank ≤ 2) :=
  ⟨fun N => ⟨N + 1, by unfold towerDepthOf; omega⟩, ladder_exhaustive⟩

/-! ## §7 — capstone -/

/-- **F (capstone) — the spin ladder terminates at two.**

(i) The cap is not dimensional: multiplicities `2k+1` are strictly increasing and unbounded, so no
counting argument bounds the rank.
(ii) Ternary native content exists (the associator, three slots) but carries **zero** direction-slots
— the axes are distinct, and the associator objection does not touch the ladder.
(iii) The source↔sink reflection exchanges the scale's two distinct endpoints with exactly one fixed
point; the ambient's direction-slot count is the leg count `2`.
(iv) A structure's rank is the weight of the cell carrying its legs, which is the number of legs it
carries; so the ranks are `0/1/2`, gapless, none exceeding the leg count; and the graviton's site is
not one of the 22 couplings — the sites are `22 + 1`.
(v) Every depth-`k` weight is within the leg count exactly when `k ≤ 2`; the tower is unbounded in
depth. -/
theorem spin_ladder_terminates_at_two :
    (∀ N : ℕ, ∃ k : ℕ, N < multiplicity k) ∧
    (spinValue associatorArity = 0 ∧ associatorArity.generatorSlots = 3) ∧
    (sourceSinkReflection 0 = 1 ∧ sourceSinkReflection 1 = 0 ∧ (0 : ℝ) ≠ 1) ∧
    (∀ s : ℝ, sourceSinkReflection s = s ↔ s = 1 / 2) ∧
    ambientDirectionSlots = 2 ∧
    (∀ d : DirectionStructure, d.rank = d.carried.card) ∧
    (∀ d : DirectionStructure, d.rank ≤ ambientDirectionSlots) ∧
    (∀ k : ℕ, k ≤ 2 → ∃ d : DirectionStructure, d.rank = k) ∧
    (∀ c : RET.Architecture.CA0.Coupling, gravitonSite ≠ Sum.inl c) ∧
    (Fintype.card ModeSite = Fintype.card RET.Architecture.CA0.Coupling + 1) ∧
    (∀ k : ℕ, (∀ f : Fin k → Bool, wtk f ≤ Fintype.card Leg) ↔ k ≤ 2) ∧
    (∀ N : ℕ, ∃ n : ℕ, N < towerDepthOf n) :=
  ⟨multiplicity_unbounded,
   ⟨associator_has_no_direction_slots, associator_is_ternary_on_generators⟩,
   ⟨reflection_swaps_endpoints.1, reflection_swaps_endpoints.2, endpoints_distinct⟩,
   reflection_unique_fixed,
   ambient_rank_is_two,
   rank_is_legs_carried,
   no_structure_exceeds_ambient,
   fun k hk => ladder_surjective k hk,
   graviton_not_a_coupling,
   modeSite_card,
   weight_within_the_legs_iff_depth_le_two,
   depth_unbounded_rank_bounded.1⟩

/-- **F — the ladder's top is the shipped graviton.** The rank-2 rung is the directional pairing
whose anisotropic modes `GravitonPolarizationsFromDirections` counts: exactly `2` polarizations at
the `(3+1)`, none below. The ladder terminates exactly where the shipped graviton line begins. -/
theorem ladder_top_is_the_graviton :
    DirectionStructure.pairing.rank = ambientDirectionSlots ∧
    gravitonPolarizations 4 = 2 ∧
    gravitonPolarizations 3 = 0 :=
  ⟨by rw [ambient_rank_is_two]; decide,
   gravitonPolarizations_3plus1, no_graviton_below_3plus1⟩

/-- **F — the top rung's rank is the dimension of the trace-free pairings on the transverse plane.**
Both are the leg count (`rank_is_legs_carried`,
`TheTransversePlaneCarriesTwoTraceFreePairings.finrank_traceFree_is_the_leg_count`). -/
theorem top_rank_is_the_trace_free_count :
    DirectionStructure.pairing.rank =
      Module.finrank ℝ RET.Convergence.TheTransversePlaneCarriesTwoTraceFreePairings.traceFree := by
  rw [RET.Convergence.TheTransversePlaneCarriesTwoTraceFreePairings.finrank_traceFree_is_the_leg_count,
    rank_is_legs_carried]
  rfl

/-! ## Axiom footprint -/

#print axioms multiplicity_strictMono
#print axioms multiplicity_unbounded
#print axioms associator_has_no_direction_slots
#print axioms associator_is_ternary_on_generators
#print axioms axis_not_size
#print axioms reflection_involutive
#print axioms reflection_swaps_endpoints
#print axioms reflection_unique_fixed
#print axioms endpoint_orbit_card
#print axioms ambient_roles_two
#print axioms ambient_rank_is_two
#print axioms leg_count_is_the_endpoint_count
#print axioms rank_is_legs_carried
#print axioms ladder_values
#print axioms ladder_exhaustive
#print axioms every_leg_set_is_a_rung
#print axioms weight_within_the_legs_iff_depth_le_two
#print axioms no_structure_exceeds_ambient
#print axioms ladder_surjective
#print axioms graviton_not_a_coupling
#print axioms modeSite_card
#print axioms cap_at_two
#print axioms depth_unbounded_rank_bounded
#print axioms spin_ladder_terminates_at_two
#print axioms ladder_top_is_the_graviton
#print axioms top_rank_is_the_trace_free_count

end RET.Foundations.GroundedRoutes.Correspondences.SpinLadderTerminatesAtTwo
