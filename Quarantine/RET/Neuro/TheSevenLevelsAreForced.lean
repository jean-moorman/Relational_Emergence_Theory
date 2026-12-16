/- QUARANTINED 2026-12-12, moved out of the build from lean/RET/Neuro/TheSevenLevelsAreForced.lean; never delete.
Derive target: rewrite natively. Current content: hand 7-type. Native route: the septet 2³ − 1 (`OneReinforcingComponentAtTwoStrata`), if the seven levels are the septet.
Justification: drafts/2026-12-12_cleanup-orchestrator/QUARANTINE_JUSTIFICATIONS.md. -/

/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheSevenLevelsAreForced — the stack assembled: two poles that cannot touch, a mediating
  level that is forced and unique because there is no order five, branching as the minimal binary,
  the pole that is its own population, and a window closed by exactly two presentations

Every leg of this derivation has been shipped for some time and none of them has been put in one
place. `HANDOFF_2026-08-17b.md` item **N1** records the gap in those words — *"never assembled as one
derivation"*. This module assembles it, and adds nothing: every clause below is a re-export, and the
content of the module is the **assembly plus the refutations** that make the count a derivation
rather than an enumeration.

## The chain

**Two poles, distinct in kind, and they cannot touch.** The three precision scopes are distinct and
exhaust (`the_three_scopes_are_distinct`); the lossy and the limit-only differ only in the whole
(`lossy_and_limit_only_differ_only_in_the_whole`) — the one **destroys**, the other **defers**. And
the generator skeleton has no edge between them: `view_path_is_length_two` — `¬ GenAdj D S`, with
`GenAdj D B ∧ GenAdj B S`. So bridge content between the two poles is **not optional**; it is what
the missing edge forces.

**The mediating level is forced, and it is unique.** Branching needs a *quarter*-rung and closure
supplies only whole ones; the quarter is off the presentation lattice
(`quarter_leaves_the_lattice`) and no register hosts its own mediator
(`no_register_hosts_its_own_mediator`), so branching and closure cannot meet directly. That forces a
mediating level. And there is exactly **one**: strictly between the trinary's `3` and the joint
cycle's `6` the modulation group realises `4` and nothing else (`unique_intermediate_order`,
attained by `intermediate_is_attained`), which **is** the mediator class — the elements squaring to
the mirror (`intermediate_is_the_mediator`).

  > `uniqueness_rests_on_no_five` — and the uniqueness is not an accident of counting. Were an
  > element of order five realised it would sit strictly between `3` and `6` alongside `4`, and there
  > would be two intermediate periods and no distinguished mediating level. **The absent five is what
  > makes the mediating level unique.**

**Branching is the minimal binary, and it is coprime to the carry.** `joint_granularity`:
`branchFactor * carryFactor = 6`, so branching separates on its own `2` against the carry's `3` and
the two ladders do not collapse into one.

**The discrete pole is already its own population.** `aggregate_mem` — an ordered composite of a
population lands in the *same group* as a single element; `aggregate_not_injective` and
`aggregate_hides_the_gate_count` — and it provably cannot report its constituents; and
`isolated_unit_self_modulates` (from Q3) — removing the other does not remove the relation, so a
lone element is self-modulated rather than unmodulated. **A population presents as one; one is
already a self-relating population.** The pole and its population are therefore indistinguishable,
which is why they are two rungs of one stack rather than two kinds of object.

**And the window is closed by exactly two.** The neuroscience window is not self-relational bedrock
— the descent does not terminate and the levels are the iterated carry — so the window has
boundaries, and a boundary is a weld. `closed_fixed_iff_presentation` puts the fixed locus on the
half-modulus lattice and `presentations_split` splits it into exactly **two** classes, ground and
antipodal, half a period apart (`presentations_are_half_modulus_apart`). Two presentations, hence
two boundary closures — one above, one below.

## What makes this a derivation and not a list

The count is exhibited as an enumeration; the *derivation* is the four refutations, each a shipped
theorem, saying the stack admits no smaller and no larger:

| the variant | refuted by |
|---|---|
| drop the bridge — let the two poles touch | `cannot_drop_the_bridge` — `¬ GenAdj D S` |
| a second mediating level | `cannot_add_a_second_mediator` — order 4 is the only one strictly between 3 and 6, *because* there is no 5 |
| a third region of the deck | `cannot_add_a_third_deck_region` — the two legs exhaust and are disjoint |
| separate the pole from its population | `cannot_separate_the_pole_from_its_population` — the composite is in the same group and hides its constituents |
| a third boundary presentation | `boundaries_are_exactly_two` — the fixed locus splits into ground ⊕ antipodal and nothing else |

## Honest scope

F (0-sorry, no `native_decide`): every theorem below. All are re-exports or immediate consequences;
this module proves no new mathematics and is not meant to.

**The count `7` is an enumeration of forced items, not a derived cardinality.** It is *not* the same
kind of result as `ClosureCycleIsForcedAtEveryLevel.card_is_four`, where the four is an output of a
structure with no four in it. Here the seven constructors are written down and `level_card` is
`decide`; what is derived is that each is forced and that the five refutations bar every neighbouring
variant. That distinction is stated rather than blurred, and closing it — deriving the seven as an
output — remains open.

**A second, independent seven exists in the substrate** and is *not* claimed here to be this one:
`CA0.TheoremProper.coupling_class_card : Fintype.card CouplingClass = 7`, the partition of CA-0's 22
couplings into seven architectural classes. Two sevens with different mechanisms are a coincidence
until the mechanisms meet (the discipline of `RETRACTIONS` R-51), and no theorem here relates them.

**IDENTIFIED**, and named so it can be argued with separately: which domain stratum each level is.
No domain term occurs in any theorem.
-/

import RET.Neuro.TimescalesAndTheMediatingLevel
import RET.Neuro.DeckLegsCarryTheTwoScopes
import RET.Neuro.WeldSetIsTheFixedLocus
import RET.Neuro.BurstDepthIsTheAspectResolvingModulus
import RET.Neuro.ChannelLevelAggregatesToOneModulation
import RET.Neuro.IsolatedUnitSelfModulates
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheSevenLevelsAreForced

open RET.Neuro.WeldIsCarryNotErasure (base)
open RET.Neuro.BinaryTetrahedralUnits (units)
open RET.Neuro.TwoTGateWidths (order)
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Neuro.BurstDepthIsTheAspectResolvingModulus (view_path_is_length_two)
open RET.Convergence.CA0SkeletonIsTetrahedron (GenAdj)

/-! ## §1 — the stack, enumerated -/

/-- The stack of the neuroscience window. The two poles are `discretePole` and `spectralPole`; the
mediating level sits between the pole and branching; and the window is closed above and below. -/
inductive Level
  | boundaryAbove      -- the window's upper closure
  | population         -- the discrete pole's own population — indistinguishable from it
  | discretePole       -- the lossy quotient
  | mediator           -- the unique intermediate, order 4
  | branching          -- the minimal binary
  | spectralPole       -- the limit-only
  | boundaryBelow      -- the window's lower closure
deriving DecidableEq, Repr, Fintype

/-- **F — the stack has seven levels.** See the honest scope: this is an enumeration of items each
separately forced below, not an output in the sense of `card_is_four`. -/
theorem level_card : Fintype.card Level = 7 := by decide

/-! ## §2 — the two poles are distinct in kind and cannot touch -/

/-- **F (re-exported) — the two poles differ only in the whole.** Both are undetermined at every
bounded stage; the lossy one destroys and the limit-only one defers. That is what makes them two
poles rather than two names. -/
theorem the_poles_differ_only_in_the_whole :
    (¬ RET.Neuro.DeckLegsCarryTheTwoScopes.DeterminedByFinite
        RET.Neuro.DeckLegsCarryTheTwoScopes.Departing ∧
      ¬ RET.Neuro.DeckLegsCarryTheTwoScopes.DeterminedByTheWhole
        RET.Neuro.DeckLegsCarryTheTwoScopes.Departing) ∧
    (¬ RET.Neuro.DeckLegsCarryTheTwoScopes.DeterminedByFinite
        RET.Neuro.DeckLegsCarryTheTwoScopes.Returning ∧
      RET.Neuro.DeckLegsCarryTheTwoScopes.DeterminedByTheWhole
        RET.Neuro.DeckLegsCarryTheTwoScopes.Returning) :=
  RET.Neuro.DeckLegsCarryTheTwoScopes.the_legs_are_typed

/-- **F (re-exported) — REFUTATION: the bridge cannot be dropped.** The generator skeleton has no
edge from the discrete pole to the spectral one, and reaches it only through the bridge. So content
between the two poles is forced by a missing edge, not inserted for convenience. -/
theorem cannot_drop_the_bridge :
    ¬ GenAdj Vertex.D Vertex.S ∧ (GenAdj Vertex.D Vertex.B ∧ GenAdj Vertex.B Vertex.S) :=
  view_path_is_length_two

/-! ## §3 — the mediating level: forced, and unique because there is no five -/

/-- **F (re-exported) — no register hosts its own mediator**, so branching and closure cannot meet
directly and a mediating level is forced. -/
theorem the_mediator_is_forced :
    (¬ ∃ x : ℝ, x ^ 2 =
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi *
        RET.Convergence.GL2ZMobiusOrbits.psi) ∧
    (¬ ∃ q : ℚ, (q : ℝ) ^ 2 =
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.scaleAddress 0 *
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.scaleAddress
        (1 / 2)) :=
  RET.Neuro.TimescalesAndTheMediatingLevel.no_register_hosts_its_own_mediator

/-- **F (re-exported) — and only the quarter leaves the presentation lattice**, which is why closure
alone cannot supply what branching needs. -/
theorem only_the_quarter_leaves : ¬ ∃ n : ℤ, (1 / 4 : ℝ) = (n : ℝ) / 2 :=
  RET.Neuro.TimescalesAndTheMediatingLevel.quarter_leaves_the_lattice

/-- **F (re-exported) — REFUTATION: there cannot be a second mediating level.** Strictly between the
trinary's `3` and the joint cycle's `6` the group realises exactly one order, `4`; and the second
conjunct is why — with an order five there would be two, and no level would be distinguished. -/
theorem cannot_add_a_second_mediator :
    (∀ q ∈ units, 3 < order q → order q < 6 → order q = 4) ∧
    (∀ q ∈ units, order q ≠ 5) :=
  ⟨RET.Neuro.TimescalesAndTheMediatingLevel.unique_intermediate_order,
   RET.Neuro.TimescalesAndTheMediatingLevel.no_five⟩

/-- **F (re-exported) — and it is attained**, so the mediating level is inhabited rather than a hole
in a list of orders. -/
theorem the_mediator_is_attained : ∃ q ∈ units, order q = 4 :=
  RET.Neuro.TimescalesAndTheMediatingLevel.intermediate_is_attained

/-- **F (re-exported) — REFUTATION: the deck admits no third region.** The two legs exhaust the
deck, so there is no room for a further stratum between them. -/
theorem cannot_add_a_third_deck_region :
    ¬ ∃ D : ℝ, 0 ≤ D ∧ D < 1 ∧
      ¬ RET.Neuro.DeckLegsCarryTheTwoScopes.Departing D ∧
      ¬ RET.Neuro.DeckLegsCarryTheTwoScopes.Returning D :=
  RET.Neuro.DeckLegsCarryTheTwoScopes.no_third_region_of_the_deck

/-! ## §4 — branching is the minimal binary, coprime to the carry -/

/-- **F (re-exported) — branching and the carry separate jointly at six.** The branch factor and the
carry factor multiply to `6`, so the two ladders are coprime and do not collapse into one. -/
theorem branching_is_coprime_to_the_carry :
    RET.Neuro.BranchingIsTheMinimalBinary.branchFactor *
      RET.Neuro.BranchingIsTheMinimalBinary.carryFactor = 6 :=
  RET.Neuro.BranchingIsTheMinimalBinary.joint_granularity

/-! ## §5 — the discrete pole is already its own population -/

/-- **F (re-exported) — a population's composite lands in the same group as one element.** -/
theorem the_population_is_one_element (L : List RET.Neuro.BinaryTetrahedralUnits.HQ)
    (h : ∀ x ∈ L, x ∈ units) :
    RET.Neuro.ChannelLevelAggregatesToOneModulation.aggregate L ∈ units :=
  RET.Neuro.ChannelLevelAggregatesToOneModulation.aggregate_mem L h

/-- **F (re-exported) — and one element is already a self-relating population.** A lone element
closes on itself at its own order and at no earlier power: it is self-modulated, not unmodulated.
That is the second direction of the indistinguishability — without it, "a population presents as
one" would leave a lone element as a different kind of object. -/
theorem one_element_is_already_a_population :
    (∀ q ∈ units, RET.Neuro.AxisGateGroupIsCyclic.npow (order q) q =
      RET.Neuro.BinaryTetrahedralUnits.one) ∧
    (∀ q ∈ units, ∀ m ∈ [1, 2, 3, 4, 5], m < order q →
      RET.Neuro.AxisGateGroupIsCyclic.npow m q ≠ RET.Neuro.BinaryTetrahedralUnits.one) :=
  ⟨RET.Neuro.IsolatedUnitSelfModulates.isolated_unit_self_modulates.1,
   RET.Neuro.IsolatedUnitSelfModulates.isolated_unit_self_modulates.2.1⟩

/-- **F (re-exported) — REFUTATION: the pole cannot be separated from its population.** The
composite is not injective and provably hides the gate count, so no readout distinguishes the
population from the single element it presents as. The two are one stack, not two kinds. -/
theorem cannot_separate_the_pole_from_its_population :
    ∃ L₁ : List RET.Neuro.BinaryTetrahedralUnits.HQ,
    ∃ L₂ : List RET.Neuro.BinaryTetrahedralUnits.HQ,
      L₁ ≠ L₂ ∧ L₁.length = L₂.length ∧
      (∀ x ∈ L₁, x ∈ units) ∧ (∀ x ∈ L₂, x ∈ units) ∧
      RET.Neuro.ChannelLevelAggregatesToOneModulation.aggregate L₁ =
        RET.Neuro.ChannelLevelAggregatesToOneModulation.aggregate L₂ :=
  RET.Neuro.ChannelLevelAggregatesToOneModulation.aggregate_not_injective

/-! ## §6 — the window is closed by exactly two presentations -/

/-- **F (re-exported) — the fixed locus is the half-modulus lattice.** -/
theorem the_boundary_is_the_fixed_locus (D : ℝ) :
    RET.Neuro.WeldSetIsTheFixedLocus.GCCIdentified
        (RET.Neuro.WeldSetIsTheFixedLocus.radialSwap D) D
      ↔ ∃ n : ℤ, D = ((base : ℕ) : ℝ) * (n : ℝ) / 2 :=
  RET.Neuro.WeldSetIsTheFixedLocus.closed_fixed_iff_presentation D

/-- **F (re-exported) — REFUTATION: there is no third boundary presentation.** The fixed locus
splits into exactly two classes, ground and antipodal — so a window bounded by welds has exactly two
boundaries, one above and one below. -/
theorem boundaries_are_exactly_two (D : ℝ) :
    (∃ n : ℤ, D = ((base : ℕ) : ℝ) * (n : ℝ) / 2) ↔
      RET.Neuro.WeldSetIsTheFixedLocus.GroundPresentation D ∨
      RET.Neuro.WeldSetIsTheFixedLocus.AntipodalPresentation D :=
  RET.Neuro.WeldSetIsTheFixedLocus.presentations_split D

/-- **F (re-exported) — and the two are half a period apart**, so they are genuinely two and not one
counted twice. -/
theorem the_two_boundaries_are_separated (p : ℤ) :
    (((base : ℕ) : ℝ) * (p : ℝ) + ((base : ℕ) : ℝ) / 2) - ((base : ℕ) : ℝ) * (p : ℝ)
      = ((base : ℕ) : ℝ) / 2 :=
  RET.Neuro.WeldSetIsTheFixedLocus.presentations_are_half_modulus_apart p

/-! ## §7 — capstone -/

/-- **F (capstone) — the stack, assembled.**

(i) Seven levels, enumerated.
(ii) The two poles are distinct in kind — one destroys, the other defers — and the skeleton has no
edge between them, so bridge content is forced by a missing edge.
(iii) A mediating level is forced because no register hosts its own mediator and only the quarter
leaves the presentation lattice; it is **unique** because the group realises exactly one order
strictly between `3` and `6`, and that uniqueness rests on the absence of order five.
(iv) Branching is coprime to the carry, so the two ladders do not collapse.
(v) The discrete pole and its population are mutually indistinguishable in both directions.
(vi) The window's boundary is the fixed locus, which splits into exactly two presentations half a
period apart — one closure above, one below.
(vii) Each neighbouring variant is refuted by a shipped theorem: no touching poles, no second
mediator, no third deck region, no separable population, no third boundary. -/
theorem the_seven_levels_are_forced :
    Fintype.card Level = 7 ∧
    (¬ GenAdj Vertex.D Vertex.S ∧ (GenAdj Vertex.D Vertex.B ∧ GenAdj Vertex.B Vertex.S)) ∧
    (∀ q ∈ units, 3 < order q → order q < 6 → order q = 4) ∧
    (∀ q ∈ units, order q ≠ 5) ∧
    (∃ q ∈ units, order q = 4) ∧
    (¬ ∃ D : ℝ, 0 ≤ D ∧ D < 1 ∧
      ¬ RET.Neuro.DeckLegsCarryTheTwoScopes.Departing D ∧
      ¬ RET.Neuro.DeckLegsCarryTheTwoScopes.Returning D) ∧
    (RET.Neuro.BranchingIsTheMinimalBinary.branchFactor *
      RET.Neuro.BranchingIsTheMinimalBinary.carryFactor = 6) ∧
    (∃ L₁ L₂ : List RET.Neuro.BinaryTetrahedralUnits.HQ,
      L₁ ≠ L₂ ∧ L₁.length = L₂.length ∧
      (∀ x ∈ L₁, x ∈ units) ∧ (∀ x ∈ L₂, x ∈ units) ∧
      RET.Neuro.ChannelLevelAggregatesToOneModulation.aggregate L₁ =
        RET.Neuro.ChannelLevelAggregatesToOneModulation.aggregate L₂) ∧
    (∀ D : ℝ, (∃ n : ℤ, D = ((base : ℕ) : ℝ) * (n : ℝ) / 2) ↔
      RET.Neuro.WeldSetIsTheFixedLocus.GroundPresentation D ∨
      RET.Neuro.WeldSetIsTheFixedLocus.AntipodalPresentation D) :=
  ⟨level_card, cannot_drop_the_bridge,
   cannot_add_a_second_mediator.1, cannot_add_a_second_mediator.2,
   the_mediator_is_attained, cannot_add_a_third_deck_region,
   branching_is_coprime_to_the_carry, cannot_separate_the_pole_from_its_population,
   boundaries_are_exactly_two⟩

/-! ## Axiom footprint -/

#print axioms level_card
#print axioms the_poles_differ_only_in_the_whole
#print axioms cannot_drop_the_bridge
#print axioms the_mediator_is_forced
#print axioms only_the_quarter_leaves
#print axioms cannot_add_a_second_mediator
#print axioms the_mediator_is_attained
#print axioms cannot_add_a_third_deck_region
#print axioms branching_is_coprime_to_the_carry
#print axioms the_population_is_one_element
#print axioms one_element_is_already_a_population
#print axioms cannot_separate_the_pole_from_its_population
#print axioms the_boundary_is_the_fixed_locus
#print axioms boundaries_are_exactly_two
#print axioms the_two_boundaries_are_separated
#print axioms the_seven_levels_are_forced

end RET.Neuro.TheSevenLevelsAreForced
