0 → 1: Nothing is an arrow, not an empty set.
- Saying Nothing lacks things already gives it a property, so it can only be characterized positively, as undifferentiated relation.
- Undifferentiated relation has exactly one way to relate to itself: the identity.
- Read that way, Nothing is the unique arrow from the empty type to that type relating to itself, Empty → (Empty → Empty). The second end is the endomorphism type of the empty type, which has exactly one element, so the empty type is the only primitive.
- 0 and 1 are that arrow's two ends. 0 is the source, which satisfies the privative conception. 1 is the sink, and every positive conception of Nothing is equivalent to it.
- So 1 is not built out of 0. Both are the ends of the one relation that Nothing is.

2: the two legs.
- A map out of a type exists everywhere exactly when the type is empty. A map into it exists everywhere exactly when it is inhabited.
- So exactly two of the arrow's (end, direction) pairs are automatic: out of the source, and into the sink. These are the forward leg and the return leg.
- The least carrier that separates the legs has two elements, and its group law is the return closing: the non-identity element squared is the identity. That is ℤ/2.
- Its two elements are the binary's two modes: reinforcing (the identity) and non-reinforcing (the half-turn, −1).

3: the binary at both ends.
- A relating has two ends, and each end is either at Nothing or within. That gives four cells, Bool × Bool.
- One cell is Nothing's own arrow, whose action is the identity, the reinforcing component. The positions are the other three: pure source, mediator, pure sink.
- So 3 = 2² − 1, a non-identity count. The next stratum gives 7 = 2³ − 1 by the same law.
- A different 3 is also forced: the least trace a genuine expanding pair can have, 2 + 1.

ℕ and ℤ: the loop and its carry.
- The legs generate a loop. Count +1 for each forward step and −1 for each return. This degree is invariant under the closure (forward followed by return is nothing) and reaches every integer, so ℤ is the loop's degree spectrum.
- The naturals are the forward-only part, the count of completed passages. The carry is forced: the passage cannot stop, cannot take its next bedrock from outside itself, and cannot destroy content. So the sink end of one rung is the bedrock of the next, and each completed passage carries exactly one.
- One precision: Lean's ℕ and ℤ are Mathlib's types. What RET derives is that the self-relation's own counts land exactly on them, plus the forced carry that is succession.

ℝ: the limit of the halvings.
- The ends' exchange of the arrow, σ ↦ 1 − σ, is forced with no continuity assumed, and its one fixed depth is ½: the weld.
- Halving produces dyadic depths. No finite stage pins down a depth, but the whole tower does. That is the continuum's characteristic content, the limit-only scope.

ℂ: the first doubling (the first lift).
- The return's two branches {φ, ψ} multiply to −1, and no ordered register contains an element squaring to −1. So the register cannot host the mediator of its own binary.
- That mediator is i, the quarter-turn, and its square is the half-turn. ℂ is proved to be the initial algebra hosting it: any algebra containing such an element receives exactly one map from ℂ.

ℍ and 𝕆: the iterated lift, now forced. At each further doubling, take the old level plus a new unit ℓ. Demand that:
- the old half multiplies as before;
- the new half is the copy of the old (a·ℓ = (0, a));
- the new unit composed with its reversal is the unit, ℓ·ℓ̄ = 1 — the lift's 1;
- a passage composed with its reversal, x·x̄, is real and multiplicative (a reading).

These force the Cayley–Dickson product on ℍ and on 𝕆; proved in Lean, with the converse. The twist comes out as a consequence:
- the reversal negates the new unit, so ℓ² = −1;
- crossing the new unit conjugates what crosses;
- any two elements associate (alternativity).

A second set of demands, built on the pairwise floor, forces the same product, and the two sets are proved equivalent.

The cap. Associativity is lost first at three generators (depth 3, the octonion associator), while pairs still associate. One more doubling loses even that pairwise floor and acquires zero divisors; that much is proved for the sedenion product the doubling produces. No sedenion product meets either set of demands: keeping the floor forces `associator e₁ e₂ eL = 0`, against the depth-3 break.
Lean citations for the breakdown

Paths are under lean/RET/.

0 → 1: Nothing is an arrow

- Nothing can only be characterized positively:
  - Philosophy/Q1ImpossibilityOfAbsence.GPNStrong_of_Predication
  - typed form: Philosophy/Q1ImpossibilityOfAbsenceTyped.GPNStrong_typed
- Undifferentiated relation:
  - undifferentiated means subsingleton: Philosophy/Q2Undifferentiated.Q2_no_DS_implies_Undifferentiated
  - its one self-relation is the identity: Philosophy/Q3SelfRelation.Q3_self_relation_is_identity
- Q1's refutation is the arrow: Philosophy/TheRefutationIsTheArrow
  - Refutation, Refutation.ofPrivative, Refutation.canonical
  - endo_of_privative_is_positive, endo_of_privative_is_terminal
  - Code.generated_dichotomy, Code.inhabited_iff_val, Code.self_is_least_inhabited
  - carries_the_legs_iff
  - capstone the_refutation_is_the_arrow
- Nothing is the arrow Source → Sink, with Sink = Source → Source: Philosophy/PriorityFromInitiality
  - Nothing
  - nothing_unique (an instance: Unique Nothing)
  - source_prior_of_inhabited
  - capstone priority_from_initiality
- 0 and 1 are the two ends.
  - in Philosophy/Q1ImpossibilityOfAbsencePositive: privation_iff_empty, positiveNothing_iff
  - in Philosophy/PriorityFromInitiality: source_is_privative, positive_nothing_is_the_sink,
    capstone the_two_conceptions_are_the_arrows_two_ends

  In Philosophy/MinimalityIsTheArrowsTwoEnds: source_degree (= 0) and sink_degree (= 1).

2: the two legs

- Automaticity: Philosophy/TheTwoLegsAreTheMinimalBinary
  - out_automatic_iff_isEmpty
  - in_automatic_iff_nonempty
  - automatic_iff
  - leg_bijective_onto_automatic
- The least separating carrier has two elements: in Philosophy/MinimalityIsTheArrowsTwoEnds, trivial_degree_iff_is_an_end, two_is_the_sink_plus_the_step and minimalSeparating_iff_card_two; in Philosophy/NothingForcesZTwo, nothing_forces_z2 and nothing_forces_z2_cardinality.
- The group law is the return closing: Philosophy/TheMinimalGroupLawIsTheReturn.the_minimal_group_law_is_the_return.
- The two modes:
  - Convergence/MinimalBinaryIsTheOrientationCharacter.move5_forces_the_orientation_group
  - Convergence/MinimalBinaryIsTheOrientationCharacter.the_identity_unit_acts_reinforcingly
  - Convergence/OrientationBinaryAndSystoleDoubling.orient_eq_neg_one_pow
- No leg follows itself: Convergence/TheLegsForceTheDoubling.traversal_closes_iff_even.

3: the binary at both ends

- The cells and the positions: Convergence/TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
  - the_four_cells
  - the_ambient_is_nothings_arrow
  - positions_card (= 2² − 1)
  - rev_fixed_iff_degree_zero
- Three positions, the ambient's profile apart: Neuro/ScopeIsIndexedByTheVertex.no_isolated_trinary_vertex.
- The null address is the reinforcing component: Convergence/TrinaryIsTheDepthTwoBitAddress.leftAct_nonReinforcing_empty_iff.
- The same law at the next stratum (3, then 7):
  - Convergence/OneReinforcingComponentAtTwoStrata.trinary_card_is_two_pow_two_minus_one
  - Convergence/OneReinforcingComponentAtTwoStrata.septet_by_the_same_law
  - Convergence/TrinaryIsTheDepthTwoBitAddress.the_position_cascade (1, 3, 7)
- The other 3, the trace 2 + 1: Convergence/RadialBinaryCollapseIsTheTraceBoundary
  - the_boundary_is_two
  - genuinelyTwo_iff_exceeds_boundary
  - minimal_trace_is_boundary_plus_one
  - phiSq_trace_is_three
  - schemes_diverge_at_one_bit (the two 3s are distinct)

ℕ and ℤ: the loop and its carry

- ℤ as the loop's degree: Convergence/GPNStrongIntegerBase
  - degree, degree_irc, degree_fwd, degree_ret
  - degree_respects (invariant under the closure)
  - degree_surjective
  - degree_iterFwd (forward-only: n forward steps have degree n)
- The spectrum is all of ℤ: Convergence/StemsAreTheReturnDegree.degreeSpectrumEquivInt.
- The forced carry:
  - Convergence/TheCarryAndTheGluingAreForced: the_sink_end_passes_to_the_next_bedrock, the_advance_is_the_carry, capstone the_carry_is_forced
  - Convergence/TheLegsForceTheDoubling.completion_carries_and_rebases
  - Convergence/TheThreeLivesWithinTheRung.the_sink_end_is_the_next_bedrock

ℝ: the limit of the halvings

- The ends' exchange is forced; the weld is ½:
  - on the dyadic ruler, with no continuity: Convergence/TheEndsExchangeIsForcedOnTheDyadicRuler
    - the_exchange_is_forced
    - the_weld_is_forced
    - ends_swap_alone_does_not_force
    - one_end_alone_does_not_force
  - on the whole ruler: Convergence/TheEndsExchangeIsForcedOnTheRuler.the_exchange_is_forced and the_weld_is_forced
- Limit-only content: Convergence/TheRadialRegisterIsTheLimitOfTheHalvings
  - the_mediator_is_the_midpoint
  - no_stage_determines
  - the_whole_tower_determines
  - dyadic_content_is_pinned
  - limit_only_content_exists

ℂ: the first doubling

- The branches multiply to −1: Convergence/GL2ZMobiusOrbits.phi_mul_psi (and phi_add_psi).
- No ordered register hosts the mediator:
  - Convergence/MutualForcingNoSelfMediation.no_real_radial_mediator
  - Convergence/RegisterArithmeticIsDerivedNotRead.no_mediator_in_any_ordered_field
- The mediator is i, the quarter-turn: Convergence/MutualForcingNoSelfMediation
  - radial_mediator_in_phase
  - radial_mediator_is_quarter_turn
  - quarter_sq_is_half_turn
- ℂ is initial: Convergence/TheArenaIsTheRadialRegisterWithItsMediator
  - the_arena_is_initial
  - exactly_two_mediators
  - the_symmetries_are_the_mediator_exchange
  - the_mediator_squared_is_the_radial_sign

ℍ and 𝕆: the iterated lift, forced

- The norm route: Convergence/TheDoublingProductIsForcedByItsNormReading
  - the demands: NormDemands
  - the product is forced: the_product_is_forced_by_its_norm_reading_HH and _OO
  - the converse: cd_meets_norm_HH, cd_meets_norm_OO
  - derived from the demands: norm_forces_half_turn_HH/_OO (ℓ² = −1, from the lift), norm_forces_reversal_HH/_OO (crossing the new unit conjugates)
  - the lift is needed: the_split_doubling_drops_only_the_lift_HH/_OO
  - capstone the_doubling_product_is_forced_by_its_norm_reading
- The floor route: Convergence/TheDoublingProductIsForced
  - the demands: Demands, LeftFloor, RightFloor
  - the product is forced: the_product_is_forced_HH, the_product_is_forced_OO
  - the new unit and its reversal: ellH_mul_conj, conj_ellH, ellH_sq and the ellO_* versions
  - a passage composed with its reversal is real: mul_conj_HH, mul_conj_OO
  - each demand is needed: the_central_product_drops_only_the_reversal, the_floor_is_load_bearing_HH/_OO
  - capstone the_doubling_product_is_forced
- The two routes are equivalent: Convergence/TheDoublingProductIsForcedByItsNormReading.norm_iff_floor_HH and norm_iff_floor_OO.
- The product they characterize: Foundations/GroundedRoutes/Correspondences/OctonionGeneratedAssociator (CD; its docstring names the three modules as its native source).
- The pairwise floor holds; the levels' algebra:
  - Convergence/TheGluingFloorHoldsForEveryPair: left_alternative, right_alternative, flexible
  - Convergence/CayleyDicksonLevelAlgebra: level_one_commutative, level_two_associative, level_two_not_commutative

The cap

- Associativity breaks first at three generators: Foundations/GroundedRoutes/Correspondences/OctonionGeneratedAssociator.associator_e1_e2_eL_ne_zero.
- The cap for the doubling's own product:
  - Convergence/CayleyDicksonZeroDivisorCap.cascade_caps_at_octonion
  - Convergence/CayleyDicksonZeroDivisorCap.sedenion_not_division_algebra
  - Convergence/TheBreakIsWhatTheNextDoublingLoses.sedenion_defect_is_the_octonion_associator
  - Convergence/TheBreakIsWhatTheNextDoublingLoses.the_break_makes_the_sedenions_non_alternative
- No sedenion product meets either set of demands: Convergence/TheDoublingCannotKeepTheFloorPastTheBreak
  - the_floor_defect_is_the_old_associator
  - the_kept_floor_forces_the_old_level_to_associate
  - the_floor_cannot_be_kept_past_the_break
  - no_norm_reading_past_the_break
  - capstone the_doubling_cannot_keep_the_floor_past_the_break

One precision on ℕ: the list cites what is proved, namely forward-only degrees (degree_iterFwd) and the forced carry. ℕ itself is Mathlib's type, used as an index.
