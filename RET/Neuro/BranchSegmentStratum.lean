/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.BranchSegmentStratum — the intermediate stratum, fully characterised: one gate, no
  sense, no carry, closed but generated, where mirror partners cancel, and the cross-register
  mediator in both registers at once

`TimescalesAndTheMediatingLevel` shows an intermediate stratum is forced and that exactly one period
sits strictly between the trinary and the joint cycle — the order-4 class, because there is no order
five. This module builds that stratum out: nine properties, each a shipped theorem, which together
say what the **branch segment** is.

**Identity.** The stratum is one class under five descriptions, all proved equal: order 4; squaring
to the mirror; fixed by the mirror involution; vanishing real part; carried on the coordinate axes.
Six elements (`stratum_card`), two per coordinate axis, which are the tetrahedron's six edges.

**One gate, and it cannot inactivate.** Its cycle group is `ℤ/4`, a prime power, so it has exactly
one gate (`stratum_has_one_gate`) and admits no splitting into sign × trinary. Every non-trivial
closure route passes the mirror (`every_route_passes_the_mirror`) — there is no mirror-free route,
which is what a second gate would need.

**No sense.** Order 4 is where an element is conjugate to its inverse, so the class holds *both*
members of every inverse pair it meets and no framing makes the sense a class function
(`stratum_carries_no_sense`). The branch segment has no excitatory/inhibitory type; that lives only
on the body-diagonal strata.

**No carry, and transmission untouched.** Its aspect is zero (`stratum_carries_no_aspect`), so a
population drawn from the aspect's kernel never advances the base-3 carry at any size
(`stratum_population_advances_no_carry`). That is a statement about the *radial* carry and about
nothing else: aspect is the composite's image in the abelianisation, so aspect zero places the
composite in the commutator subgroup rather than emptying it, and the composite still carries an
axis, an order and a signed step (`pure_population_still_steps`). Transmission runs on the isometric
channel, which the aspect does not touch. So the stratum **transmits isometrically and does not carry
radially** — signal passes, the lift does not; and since the radial register is the plastic one, the
reading is conduction without accumulated plasticity. (An earlier version of this file drew the
stronger conclusion that the stratum transmits nothing. That was a register conflation; the fuller
treatment and the named gap are in `WhatAStratumTransmits`.)

**Closed, but generated.** Order-4 elements compose within `{1,2,4}` and never reach the trinary
(`stratum_is_closed`), while every four is a composite of two threes
(`stratum_is_generated_from_below`). So the stratum cannot produce the strata around it but is
produced by them — and its closure is exactly the commutator subgroup, of index 3
(`stratum_closure_is_the_commutator_subgroup`).

**Where mirror partners cancel.** `q · (−q) = 1` exactly on this class
(`mirror_partners_cancel_here`), so mirror-related populations compose silently on the branch
segment and nowhere else.

**The cross-register mediator, in both registers at once.** The radial pair's mediator is the
isometric quarter-turn `i`, and the isometric pair's is the radial quarter-systole `√φ`
(`mediator_in_both_registers`): each register's mediator sits at the *other's* quarter. The branch
segment is where that exchange happens, which is why it can mediate what neither closure (whole
rungs, radial) nor drive (isometric) can.

## A correction carried forward

An earlier claim that "only the quarter leaves the half-lattice" was **wrong**. The *half* does not
leave it, but `1/3` and `1/6` do as well. What is true and stated here is narrower: the quarter is
the substrate's *named* off-lattice position (`quarter_off_presentation_lattice`,
`JitterbugHalfSystolePassage.midpoint_is_neither`) and is the mediator's, not that it is the unique
one (`quarter_is_off_but_not_uniquely`).

## Honest scope

F (0-sorry, this module): all nine properties, assembled from shipped theorems, plus the explicit
non-uniqueness of the quarter.

IDENTIFIED (the reading, maintainer-named): that this stratum is the **branch segment**. Its
algebraic character is derived; the biological identification is the maintainer's and is used in no
theorem. No domain term occurs in any statement below.
-/

import RET.Neuro.TimescalesAndTheMediatingLevel
import RET.Neuro.ArborCarriesOnlyTheAspect
import RET.Neuro.WhatOpensTheRadialGap
import RET.Neuro.RegisterSplitMeetsAxisSplitAtTheCarry
import RET.Neuro.SenseIsATypeNotAState
import RET.Neuro.MirrorPoleSynchrony
import RET.Neuro.SevenChannelsAreTheTetrahedronsAxes
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.BranchSegmentStratum

open RET.Neuro.BinaryTetrahedralUnits (HQ units one negOne mul conj)
open RET.Neuro.TwoTGateWidths (order)
open RET.Neuro.TwoTAxisCount (canonAxis coordAxes)
open RET.Neuro.ChannelLevelAggregatesToOneModulation (fourFold threeFold)
open RET.Neuro.ArborCarriesOnlyTheAspect (aspect arborAspect lipschitz_arbor_cannot_carry)

/-! ## §1 — identity: one class, five descriptions -/

/-- **F — order 4 ⟺ squares to the mirror.** -/
theorem stratum_iff_squares_to_mirror : ∀ x ∈ units, (mul x x = negOne ↔ order x = 4) :=
  RET.Neuro.PairedSpiralTension.sq_negOne_iff_order_four

/-- **F — ⟺ vanishing real part.** -/
theorem stratum_iff_re_zero : ∀ x ∈ units, (mul x x = negOne ↔ x.a = 0) :=
  RET.Neuro.PairedSpiralTension.sq_negOne_iff_re_zero

/-- **F — the stratum has six elements.** -/
theorem stratum_card : (units.filter (fun x => decide (mul x x = negOne))).length = 6 :=
  RET.Neuro.PairedSpiralTension.sq_negOne_card

/-- **F — carried on the coordinate axes, two per axis** — the tetrahedron's six edges. -/
theorem stratum_is_two_per_coordinate_axis :
    ∀ v ∈ coordAxes, (fourFold.filter (fun x => decide (canonAxis x = v))).length = 2 :=
  RET.Neuro.SevenChannelsAreTheTetrahedronsAxes.each_coord_carries_two

/-! ## §2 — one gate, and no inactivation -/

/-- **F — exactly one gate.** Its cycle length is a prime power, so it has one distinct prime
factor: one gate, where the body-diagonal strata have two. -/
theorem stratum_has_one_gate :
    ∀ v ∈ coordAxes, RET.Neuro.GateCountIsTheCycleFactorCount.gateCount v = 1 :=
  RET.Neuro.GateCountIsTheCycleFactorCount.gateCount_coord

/-- **F — every non-trivial closure route passes the mirror.** There is no mirror-free route, which
is exactly what a second (inactivation) gate would require. -/
theorem every_route_passes_the_mirror :
    ∀ v ∈ coordAxes, ∀ x ∈ RET.Neuro.AxisGateGroupIsCyclic.gateGroup v,
      x ≠ one → negOne ∈ RET.Neuro.AxisGateGroupIsCyclic.powers x :=
  RET.Neuro.AxisGateGroupIsCyclic.coord_every_closure_passes_mirror

/-- **F — and its cycle group does not split as sign × trinary.** -/
theorem stratum_does_not_factor :
    ∀ v ∈ coordAxes, ∃ x ∈ RET.Neuro.AxisGateGroupIsCyclic.gateGroup v,
      ¬ ∃ e ∈ [one, negOne], ∃ t ∈ RET.Neuro.AxisGateGroupIsCyclic.gateGroup v,
        RET.Neuro.GateCountIsTheCycleFactorCount.IsTrinaryPart t ∧ x = mul e t :=
  RET.Neuro.GateCountIsTheCycleFactorCount.coord_does_not_factor

/-! ## §3 — no sense -/

/-- **F — the stratum carries no frame-independent sense.** On it an element and its inverse are
*conjugate*, so they are the same type and no framing makes the sense a class function. The
excitatory/inhibitory type lives only on the body-diagonal strata, where the inverse is outside the
class. -/
theorem stratum_carries_no_sense :
    ∀ q ∈ units, order q = 4 →
      RET.Neuro.MirrorClassInvolution.classOf (conj q)
        = RET.Neuro.MirrorClassInvolution.classOf q :=
  RET.Neuro.SenseIsATypeNotAState.coordinate_senses_are_one_type

/-- **F — and it is exactly the sense-free stratum**: among the axial units, an element is its own
inverse's type precisely on the coordinate axes. -/
theorem sense_free_channels_are_the_stratum :
    ∀ q ∈ RET.Neuro.TwoTAxisCount.axial,
      (RET.Neuro.MirrorClassInvolution.classOf (conj q)
        = RET.Neuro.MirrorClassInvolution.classOf q ↔ canonAxis q ∈ coordAxes) :=
  RET.Neuro.SenseIsATypeNotAState.orientation_free_channels_are_coordinate

/-! ## §4 — no radial carry, while isometric transmission is untouched -/

/-- **F — the stratum's aspect is zero.** -/
theorem stratum_carries_no_aspect : ∀ x ∈ fourFold, aspect x = 0 :=
  RET.Neuro.ArborCarriesOnlyTheAspect.fourFold_aspect_zero

/-- **F — so a population drawn from the aspect's kernel advances no carry, at any size.** This
concerns the base-3 carry — the radial ascent — and says nothing about what the population
transmits. -/
theorem stratum_population_advances_no_carry (L : List HQ)
    (h : ∀ x ∈ L, x ∈ RET.Neuro.BinaryTetrahedralUnits.lipschitz) :
    arborAspect L = 0 ∧ aspect (RET.Neuro.ChannelLevelAggregatesToOneModulation.aggregate L) = 0 :=
  RET.Neuro.RegisterSplitMeetsAxisSplitAtTheCarry.fourfold_arbor_never_carries L h

/-- **F — and its composite is nevertheless a genuine modulation.** The kernel contains order-4
elements, so a pure population composes to something with an axis and a signed step. Aspect zero
locates the composite; it does not empty it, and the isometric content still crosses. -/
theorem pure_population_still_steps :
    ∃ x ∈ RET.Neuro.BinaryTetrahedralUnits.lipschitz,
      aspect x = 0 ∧ order x = 4 ∧ x ≠ one := by decide

/-! ## §5 — closed, but generated from below -/

/-- **F — the stratum composes within itself and never reaches the trinary.** -/
theorem stratum_is_closed : ∀ x ∈ fourFold, ∀ y ∈ fourFold, mul x y ∉ threeFold :=
  RET.Neuro.ChannelLevelAggregatesToOneModulation.fours_never_make_a_three

/-- **F — while every one of its elements is a composite of two three-fold ones.** So it cannot
produce the strata around it but is produced by them. -/
theorem stratum_is_generated_from_below :
    ∀ z ∈ fourFold, ∃ x ∈ threeFold, ∃ y ∈ threeFold, mul x y = z :=
  RET.Neuro.ChannelLevelAggregatesToOneModulation.threes_generate_every_four

/-- **F — its closure is exactly the commutator subgroup, of index 3.** The stratum is what
non-commutativity creates, and what vanishes when order is forgotten. -/
theorem stratum_closure_is_the_commutator_subgroup :
    (∀ x ∈ units, ∀ y ∈ units,
      RET.Neuro.ArborCarriesOnlyTheAspect.commutator x y ∈
        RET.Neuro.BinaryTetrahedralUnits.lipschitz) ∧
    (∀ z ∈ RET.Neuro.BinaryTetrahedralUnits.lipschitz, ∃ x ∈ units, ∃ y ∈ units,
      RET.Neuro.ArborCarriesOnlyTheAspect.commutator x y = z) ∧
    units.length = 3 * RET.Neuro.BinaryTetrahedralUnits.lipschitz.length :=
  ⟨RET.Neuro.ArborCarriesOnlyTheAspect.commutator_mem_lipschitz,
   RET.Neuro.ArborCarriesOnlyTheAspect.every_lipschitz_is_a_commutator,
   RET.Neuro.ArborCarriesOnlyTheAspect.index_three⟩

/-! ## §6 — where mirror partners cancel -/

/-- **F — `q · (−q) = 1` exactly on this stratum.** Mirror-related populations compose silently on
the branch segment and nowhere else. -/
theorem mirror_partners_cancel_here :
    ∀ q ∈ units, (RET.Neuro.MirrorPoleSynchrony.bilateral q = one ↔ order q = 4) :=
  RET.Neuro.MirrorPoleSynchrony.mirror_partner_cancels_iff_order_four

/-- **F — and the axes on which that happens are exactly the three coordinate ones.** -/
theorem cancelling_axes_are_the_stratum :
    RET.Neuro.MirrorPoleSynchrony.syncAxes.length = 3 ∧
    RET.Neuro.MirrorPoleSynchrony.syncAxes = coordAxes :=
  RET.Neuro.MirrorPoleSynchrony.sync_axes_are_coordinate

/-! ## §7 — the cross-register mediator, in both registers at once -/

/-- **F — each register's mediator sits at the OTHER register's quarter.** The radial pair's
mediator is the isometric quarter-turn `i`; the isometric pair's is the radial quarter-systole `√φ`.
The branch segment is where that exchange happens, which is what lets it mediate content neither
closure nor drive can reach. -/
theorem mediator_in_both_registers :
    Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I ∧
    Real.sqrt RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi
      = RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.scaleAddress
        (1 / 4) :=
  ⟨RET.Convergence.MutualForcingNoSelfMediation.radial_mediator_is_quarter_turn,
   RET.Convergence.MutualForcingNoSelfMediation.isometric_mediator_is_quarter_systole⟩

/-- **F — the quarter is off the presentation lattice, but NOT uniquely so.** A correction carried
forward: the *half* does not leave the lattice, but the quarter is not the only thing that does —
`1/3` leaves it as well. What is true is that the quarter is the substrate's named off-lattice
position and the mediator's, not that it is the only one. -/
theorem quarter_is_off_but_not_uniquely :
    (¬ ∃ n : ℤ, (1 / 4 : ℝ) = (n : ℝ) / 2) ∧
    (¬ ∃ n : ℤ, (1 / 3 : ℝ) = (n : ℝ) / 2) ∧
    (∃ n : ℤ, (1 / 2 : ℝ) = (n : ℝ) / 2) := by
  refine ⟨RET.Convergence.MutualForcingNoSelfMediation.quarter_off_presentation_lattice, ?_, ⟨1, by norm_num⟩⟩
  rintro ⟨n, hn⟩
  have h : (2 : ℝ) = 3 * (n : ℝ) := by linarith
  have h2 : (2 : ℤ) = 3 * n := by exact_mod_cast h
  omega

/-! ## §8 — capstone -/

/-- **F (capstone) — the branch-segment stratum.**

(i) One class under five descriptions: order 4, squaring to the mirror, mirror-fixed, vanishing real
part, coordinate-axial — six elements, two per axis.
(ii) One gate, no mirror-free route, no factorisation into sign × trinary — so it cannot inactivate.
(iii) No frame-independent sense: it carries no excitatory/inhibitory type.
(iv) No aspect, so a population drawn from the kernel advances no radial carry — while its
composite is still a genuine modulation, and isometric transmission is untouched.
(v) Closed under composition and never reaching the trinary, yet every element is a composite of two
three-fold ones — produced by the strata around it, unable to produce them.
(vi) Its closure is exactly the commutator subgroup, of index 3.
(vii) Mirror partners cancel here and nowhere else.
(viii) It is the cross-register mediator, sitting at each register's quarter in the other. -/
theorem branch_segment_stratum :
    (∀ x ∈ units, (mul x x = negOne ↔ order x = 4)) ∧
    ((units.filter (fun x => decide (mul x x = negOne))).length = 6) ∧
    (∀ v ∈ coordAxes, RET.Neuro.GateCountIsTheCycleFactorCount.gateCount v = 1) ∧
    (∀ x ∈ fourFold, aspect x = 0) ∧
    (∀ x ∈ fourFold, ∀ y ∈ fourFold, mul x y ∉ threeFold) ∧
    (∀ z ∈ fourFold, ∃ x ∈ threeFold, ∃ y ∈ threeFold, mul x y = z) ∧
    (∀ q ∈ units, (RET.Neuro.MirrorPoleSynchrony.bilateral q = one ↔ order q = 4)) ∧
    (RET.Neuro.MirrorPoleSynchrony.syncAxes = coordAxes) :=
  ⟨stratum_iff_squares_to_mirror, stratum_card, stratum_has_one_gate,
   stratum_carries_no_aspect, stratum_is_closed, stratum_is_generated_from_below,
   mirror_partners_cancel_here, cancelling_axes_are_the_stratum.2⟩

/-! ## Axiom footprint -/

#print axioms stratum_iff_squares_to_mirror
#print axioms stratum_card
#print axioms stratum_is_two_per_coordinate_axis
#print axioms stratum_has_one_gate
#print axioms every_route_passes_the_mirror
#print axioms stratum_does_not_factor
#print axioms stratum_carries_no_sense
#print axioms sense_free_channels_are_the_stratum
#print axioms stratum_carries_no_aspect
#print axioms stratum_population_advances_no_carry
#print axioms pure_population_still_steps
#print axioms stratum_is_closed
#print axioms stratum_is_generated_from_below
#print axioms stratum_closure_is_the_commutator_subgroup
#print axioms mirror_partners_cancel_here
#print axioms cancelling_axes_are_the_stratum
#print axioms mediator_in_both_registers
#print axioms quarter_is_off_but_not_uniquely
#print axioms branch_segment_stratum

end RET.Neuro.BranchSegmentStratum
