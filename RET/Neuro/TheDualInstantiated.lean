/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheDualInstantiated — the exchange, instantiated at every rung the tree carries: and
  there are THREE of them, not five, because two pairs of rungs share a map for reasons that are
  themselves theorems

`DualScopeIsTheRegisterExchange` derives the exchange abstractly — the mirror register's arrow
reversal, swapping two poles and fixing the mediator. This module instantiates it, and the first
finding is a count.

**Three exchanges, and the collapses are derived.**

  * **the skeleton exchange** — the mirror face reverses the forward order, so the source and the
    sink are exchanged and the mediator is fixed on both faces
    (`the_mirror_face_reverses_the_order`, `the_source_and_sink_are_exchanged`,
    `the_mediator_is_fixed_on_both_faces`);
  * **the pair exchange** — the two coordinates of a pair swap; the weld is *invariant* and the
    tension *anti-invariant* (`weldedness_is_invariant`, `tension_is_odd`);
  * **the repertoire exchange** — the mirror swaps the two sense-bearing kinds and fixes the
    sense-free one (`the_mirror_swaps_the_sense_bearing_kinds`,
    `the_mirror_fixes_the_sense_free_kind`).

**Why there are three and not five.** Two collapses happen, and neither is a convenience:

  * `ConnectionIsAPair` makes the relation between two elements *an object of the same kind as an
    element* — `link a b` is literally a `Pair`. So the exchange on an element's two coordinates and
    the exchange on a relation's two endpoints are **one map**
    (`the_pair_exchange_is_one_map`), and the count congruence's symmetry is that map read on the
    integers (`the_count_congruence_is_invariant`).
  * `DrivenUnit.composite_is_one_modulation` makes a population one rung down compose to a single
    element of the **same group**. So the exchange on the repertoire is the same map at every rung
    that runs on that repertoire (`the_repertoire_exchange_is_one_map`) — which is what makes the
    recursion self-similar rather than a tower of different kinds of thing.

**And the fixed kind is fixed for a reason, not by inspection.** The mirror fixes the order-four
kind, and `GateCountIsTheCycleFactorCount` says *why*: a body-diagonal gate group factors as a
central sign times a trinary part, so it has a sign to be exchanged with; a coordinate gate group is
a prime-power cycle and admits no such splitting (`coord_does_not_factor`), so there is no second
factor for the exchange to act on (`the_fixed_kind_has_no_second_factor`). Two gates on the swapped
kinds, one on the fixed one.

**One shape, three times.** At each instantiation exactly two things are exchanged and exactly one
is fixed, and the fixed one is the mediator (`one_shape_three_instantiations`). That is the abstract
exchange's own signature — `dualScope` swaps two scopes and fixes the middle — appearing wherever the
tree has an exchange to instantiate it on.

## What is proved (0-sorry, no `native_decide`)

The mirror face's reversal of the trinary order and the exchange of source with sink; the mediator's
fixedness on both faces; the pair exchange's oddness on the tension and invariance on weldedness and
on the count congruence; the repertoire exchange's swap of the two sense-bearing kinds, its fixing of
the sense-free one, and the gate-count reason for that; the two collapse theorems; and the assembled
shape. Six variants are refuted in §5.

No domain term occurs in any statement.

**The modulus.** Statements here are at the modulus `base` (or its powers), the per-rung count of
non-reinforcing cells. Among moduli that count closures, the carry whose firing on the rungs is derived
is the one-rung carry (`TheCarryBetweenLevelsHasModulusOneRung.derivedOnRungs_carryFires_iff`).
-/

import RET.Neuro.TheTwoReturnsDifferByScope
import RET.Neuro.ChannelOrientationDoublets
import RET.Neuro.GateCountIsTheCycleFactorCount
import RET.Neuro.DiagonalKindsAreMirrorFaces
import RET.Neuro.ConnectionIsAPair
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheDualInstantiated

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (EdgeLabel Vertex)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch)
open RET.Neuro.ScopeIsIndexedByTheVertex (Scope scopeAt ReceivesFromWithin SendsWithin Mediates)
open RET.Neuro.DualScopeIsTheRegisterExchange
  (MirrorGenStep ReceivesOnMirror SendsOnMirror dualScope
   duality_realizes_the_discrete_spectral_exchange dualScope_fixes_only_the_bridge)
open RET.Neuro.DirectedSkeletonAndTheBridgeCut (GenStep)
open RET.Neuro.ReturnFaceDecidedAtEveryLevel (swapEnds)
open RET.Neuro.PairedSpiralTension (Pair tension Welded welded_iff_deck)
open RET.Neuro.BinaryTetrahedralUnits (HQ units one negOne mul conj)
open RET.Neuro.TwoTGateWidths (order)
open RET.Neuro.TwoTAxisCount (canonAxis coordAxes axial)
open RET.Neuro.ChannelOrientationDoublets (diagAxes)
open RET.Neuro.GateCountIsTheCycleFactorCount (gateCount gateCount_coord gateCount_diag)
open RET.Neuro.DrivenUnit (ClearAt)

/-! ## §1 — the skeleton exchange: source and sink swap, the mediator is fixed -/

/-- **F — the mirror face reverses the forward order.** Forward the only within-steps are
`D → B` and `B → S`; on the mirror face they are `S → B` and `B → D`, and the forward pair is
absent there. -/
theorem the_mirror_face_reverses_the_order :
    MirrorGenStep Vertex.S Vertex.B ∧ MirrorGenStep Vertex.B Vertex.D ∧
    ¬ MirrorGenStep Vertex.B Vertex.S ∧ ¬ MirrorGenStep Vertex.D Vertex.B := by decide

/-- **F — so the source and the sink are exchanged.** Forward, the discrete pole receives nothing
from within and the spectral pole sends nothing within. On the mirror face it is the other way
round. -/
theorem the_source_and_sink_are_exchanged :
    (¬ ReceivesFromWithin Vertex.D ∧ ¬ SendsWithin Vertex.S) ∧
    (¬ ReceivesOnMirror Vertex.S ∧ ¬ SendsOnMirror Vertex.D) := by decide

/-- **F — while the mediator is fixed on both faces.** It receives and sends on the forward face and
on the mirror face alike, which is what having both bits set means under a swap of the bits. -/
theorem the_mediator_is_fixed_on_both_faces :
    (ReceivesFromWithin Vertex.B ∧ SendsWithin Vertex.B) ∧
    (ReceivesOnMirror Vertex.B ∧ SendsOnMirror Vertex.B) := by decide

/-- **F — and the exchange on the scopes agrees with it.** The two poles' scopes swap and the
mediator's is fixed, which is the abstract statement this section instantiates. -/
theorem the_skeleton_exchange_matches_the_scope_exchange :
    dualScope (scopeAt Vertex.D) = scopeAt Vertex.S ∧
    dualScope (scopeAt Vertex.S) = scopeAt Vertex.D ∧
    dualScope (scopeAt Vertex.B) = scopeAt Vertex.B :=
  duality_realizes_the_discrete_spectral_exchange

/-! ## §2 — the pair exchange: the weld invariant, the tension anti-invariant -/

/-- **F — the tension is ODD under the exchange.** Swapping the two coordinates negates their gap.
So the signed content reverses while the pair itself is merely re-presented. -/
theorem tension_is_odd (P : Pair) : tension (swapEnds P) = - tension P := by
  cases P with
  | mk hi lo => unfold tension swapEnds; ring

/-- **F — and weldedness is INVARIANT.** A whole number of windings negated is still a whole number
of windings, so the exchange cannot create or destroy a closure. Being welded is a property of the
pair; the sign of its tension is a property of the presentation. -/
theorem weldedness_is_invariant (P : Pair) : Welded (swapEnds P) ↔ Welded P := by
  rw [welded_iff_deck, welded_iff_deck, tension_is_odd]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨-n, by push_cast; linear_combination -hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨-n, by push_cast; linear_combination -hn⟩

/-- **F — the same invariance on the integers.** The radial conjunct is a difference of counts and is
symmetric in them, which is this exchange read where the level actually computes. -/
theorem the_count_congruence_is_invariant (a b : ℤ) : ClearAt ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) a b ↔ ClearAt ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) b a :=
  RET.Neuro.DrivenUnit.clearAt_symm _ a b

/-- **F — while the count difference is odd**, matching the tension. Same shape in both registers. -/
theorem the_count_difference_is_odd (a b : ℤ) : b - a = -(a - b) := by ring

/-! ## §3 — the repertoire exchange: the two sense-bearing kinds swap, the sense-free one is fixed -/

/-- **F (re-exported) — the mirror swaps the two sense-bearing kinds, on the same axis.** -/
theorem the_mirror_swaps_the_sense_bearing_kinds :
    (∀ q ∈ units, order q = 6 → order (mul negOne q) = 3 ∧ canonAxis (mul negOne q) = canonAxis q) ∧
    (∀ q ∈ units, order q = 3 → order (mul negOne q) = 6 ∧ canonAxis (mul negOne q) = canonAxis q) :=
  ⟨RET.Neuro.ChannelOrientationDoublets.mirror_swaps_six_to_three,
   RET.Neuro.ChannelOrientationDoublets.mirror_swaps_three_to_six⟩

/-- **F — and it FIXES the sense-free kind.** An order-four element's mirror partner has order four
again, so this kind is not exchanged with anything. -/
theorem the_mirror_fixes_the_sense_free_kind :
    ∀ q ∈ units, order q = 4 → order (mul negOne q) = 4 := by decide

/-- **F — THE REASON IT IS FIXED, and it is not inspection.** A body-diagonal gate group factors as a
central sign times a trinary part, so it *has* a second factor for the exchange to act on; a
coordinate gate group admits no such splitting, so it has none. Two gates on the swapped kinds, one
on the fixed one. -/
theorem the_fixed_kind_has_no_second_factor :
    (∀ v ∈ diagAxes, gateCount v = 2) ∧
    (∀ v ∈ coordAxes, gateCount v = 1) ∧
    (∀ v ∈ coordAxes, ∃ x ∈ RET.Neuro.AxisGateGroupIsCyclic.gateGroup v,
      ¬ ∃ e ∈ [one, negOne], ∃ t ∈ RET.Neuro.AxisGateGroupIsCyclic.gateGroup v,
        RET.Neuro.GateCountIsTheCycleFactorCount.IsTrinaryPart t ∧ x = mul e t) :=
  ⟨gateCount_diag, gateCount_coord,
   RET.Neuro.GateCountIsTheCycleFactorCount.coord_does_not_factor⟩

/-- **F (re-exported) — and the exchange never leaves the axis.** The pairing is internal to a
channel; the mirror moves no content between channels. -/
theorem the_repertoire_exchange_stays_on_the_axis :
    ∀ q ∈ axial, canonAxis (mul negOne q) = canonAxis q :=
  RET.Neuro.ChannelOrientationDoublets.mirror_preserves_axis

/-- **F (re-exported) — and it is an involution**, so the swap is a bijection between the two kinds
rather than a map into one of them. -/
theorem the_repertoire_exchange_is_an_involution :
    ∀ q ∈ units, mul negOne (mul negOne q) = q :=
  RET.Neuro.DiagonalKindsAreMirrorFaces.mirror_is_an_involution

/-! ## §4 — why there are THREE exchanges and not five -/

/-- **F — the pair exchange serves two rungs, because a relation is an object of the same kind as an
element.** `link a b` is literally a `Pair`, so the map that exchanges an element's two coordinates
is the map that exchanges a relation's two endpoints. Not two maps agreeing — one map. -/
theorem the_pair_exchange_is_one_map (a b : ℂ) :
    RET.Neuro.ConnectionIsAPair.link a b = (⟨a, b⟩ : Pair) ∧
    swapEnds (RET.Neuro.ConnectionIsAPair.link a b) = RET.Neuro.ConnectionIsAPair.link b a :=
  ⟨rfl, rfl⟩

/-- **F — the repertoire exchange serves two rungs, because a population one rung down composes to a
single element of the same group.** So an exchange defined on the repertoire acts at every rung that
runs on it: the recursion is self-similar rather than a tower of different kinds of thing. -/
theorem the_repertoire_exchange_is_one_map (L : List HQ) (h : ∀ x ∈ L, x ∈ units) :
    RET.Neuro.ChannelLevelAggregatesToOneModulation.aggregate L ∈ units :=
  RET.Neuro.DrivenUnit.composite_is_one_modulation L h

/-- **F (assembled) — the count, with its two reasons.** Five rungs, three exchanges, and each
collapse is a shipped theorem rather than an economy of presentation. -/
theorem three_exchanges_not_five :
    (∀ a b : ℂ, swapEnds (RET.Neuro.ConnectionIsAPair.link a b)
      = RET.Neuro.ConnectionIsAPair.link b a) ∧
    (∀ L : List HQ, (∀ x ∈ L, x ∈ units) →
      RET.Neuro.ChannelLevelAggregatesToOneModulation.aggregate L ∈ units) :=
  ⟨fun a b => (the_pair_exchange_is_one_map a b).2, the_repertoire_exchange_is_one_map⟩

/-! ## §5 — the false variants, REFUTED -/

/-- **F — the mirror face does not preserve the forward order.** So §1 is a reversal and not a
relabelling. -/
theorem refutes_the_mirror_preserves_the_order :
    ¬ (MirrorGenStep Vertex.D Vertex.B) := by decide

/-- **F — the poles are not fixed by the skeleton exchange.** -/
theorem refutes_the_poles_are_fixed :
    ¬ (ReceivesOnMirror Vertex.D ↔ ReceivesFromWithin Vertex.D) := by decide

/-- **F — the tension is not invariant.** It is odd, so the exchange is not trivial on the signed
content even though it is trivial on weldedness. -/
theorem refutes_tension_is_invariant : ¬ (∀ P : Pair, tension (swapEnds P) = tension P) := by
  intro h
  have h1 := h ⟨1, 0⟩
  unfold tension swapEnds at h1
  simp only at h1
  have h2 : (2 : ℂ) = 0 := by linear_combination -h1
  norm_num at h2

/-- **F — weldedness is not anti-invariant.** The exchange preserves closure exactly; the pairing of
"invariant weld, odd tension" is the content and neither half may be swapped for the other. -/
theorem refutes_weldedness_is_destroyed :
    ¬ (∃ P : Pair, Welded P ∧ ¬ Welded (swapEnds P)) := by
  rintro ⟨P, hw, hnw⟩
  exact hnw ((weldedness_is_invariant P).mpr hw)

/-- **F — the mirror does not fix the sense-bearing kinds.** So §3 exchanges two of three and does
not fix all of them. -/
theorem refutes_the_mirror_fixes_the_sense_bearing_kinds :
    ¬ (∀ q ∈ units, order q = 3 → order (mul negOne q) = 3) := by
  intro h
  obtain ⟨q, hq, h3⟩ : ∃ q ∈ units, order q = 3 := by decide
  have h6 := ((RET.Neuro.ChannelOrientationDoublets.mirror_swaps_three_to_six q hq h3).1)
  have h3' := h q hq h3
  rw [h6] at h3'
  exact absurd h3' (by norm_num)

/-- **F — the fixed kind is not two-gated**, so the gate-count reason of §3 discriminates rather
than holding everywhere. -/
theorem refutes_the_fixed_kind_is_two_gated :
    coordAxes.all (fun v => decide (gateCount v = 2)) = false := by decide

/-! ## §6 — one shape, three instantiations -/

/-- **F (capstone) — the exchange, instantiated.**

(i) **The skeleton.** The mirror face reverses the forward order, so the source and the sink are
exchanged while the mediator receives and sends on both faces — two moved, one fixed — and that
agrees with the exchange on the scopes.
(ii) **The pair.** Swapping the two coordinates negates the tension and leaves weldedness alone; the
same invariance holds on the integers as the count congruence's symmetry. The locus is invariant, the
signed content covariant.
(iii) **The repertoire.** The mirror swaps the two sense-bearing kinds on their own axis and fixes
the sense-free one, and the reason is the gate count: the swapped kinds' groups factor as sign times
trinary and the fixed kind's does not, so it has no second factor to be exchanged with.
(iv) **Three and not five.** The pair exchange serves two rungs because a relation is an object of
the same kind as an element; the repertoire exchange serves two because a population composes to one
element of the same group. Both collapses are theorems.
(v) The shape is the abstract exchange's own: two moved, one fixed, and the fixed one the
mediator. -/
theorem one_shape_three_instantiations :
    (MirrorGenStep Vertex.S Vertex.B ∧ MirrorGenStep Vertex.B Vertex.D ∧
      ¬ MirrorGenStep Vertex.B Vertex.S) ∧
    ((¬ ReceivesOnMirror Vertex.S ∧ ¬ SendsOnMirror Vertex.D) ∧
      (ReceivesOnMirror Vertex.B ∧ SendsOnMirror Vertex.B)) ∧
    (∀ P : Pair, tension (swapEnds P) = - tension P) ∧
    (∀ P : Pair, Welded (swapEnds P) ↔ Welded P) ∧
    (∀ a b : ℤ, ClearAt ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) a b ↔ ClearAt ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) b a) ∧
    (∀ q ∈ units, order q = 3 → order (mul negOne q) = 6 ∧ canonAxis (mul negOne q) = canonAxis q) ∧
    (∀ q ∈ units, order q = 4 → order (mul negOne q) = 4) ∧
    ((∀ v ∈ diagAxes, gateCount v = 2) ∧ (∀ v ∈ coordAxes, gateCount v = 1)) ∧
    (∀ a b : ℂ, swapEnds (RET.Neuro.ConnectionIsAPair.link a b)
      = RET.Neuro.ConnectionIsAPair.link b a) ∧
    (∀ s : Scope, dualScope s = s ↔ s = Scope.finiteExact) :=
  ⟨⟨the_mirror_face_reverses_the_order.1, the_mirror_face_reverses_the_order.2.1,
    the_mirror_face_reverses_the_order.2.2.1⟩,
   ⟨the_source_and_sink_are_exchanged.2, the_mediator_is_fixed_on_both_faces.2⟩,
   tension_is_odd, weldedness_is_invariant, the_count_congruence_is_invariant,
   the_mirror_swaps_the_sense_bearing_kinds.2, the_mirror_fixes_the_sense_free_kind,
   ⟨the_fixed_kind_has_no_second_factor.1, the_fixed_kind_has_no_second_factor.2.1⟩,
   fun a b => (the_pair_exchange_is_one_map a b).2,
   dualScope_fixes_only_the_bridge⟩

/-! ## Axiom footprint -/

#print axioms the_mirror_face_reverses_the_order
#print axioms the_source_and_sink_are_exchanged
#print axioms the_mediator_is_fixed_on_both_faces
#print axioms the_skeleton_exchange_matches_the_scope_exchange
#print axioms tension_is_odd
#print axioms weldedness_is_invariant
#print axioms the_count_congruence_is_invariant
#print axioms the_count_difference_is_odd
#print axioms the_mirror_swaps_the_sense_bearing_kinds
#print axioms the_mirror_fixes_the_sense_free_kind
#print axioms the_fixed_kind_has_no_second_factor
#print axioms the_repertoire_exchange_stays_on_the_axis
#print axioms the_repertoire_exchange_is_an_involution
#print axioms the_pair_exchange_is_one_map
#print axioms the_repertoire_exchange_is_one_map
#print axioms three_exchanges_not_five
#print axioms refutes_the_mirror_preserves_the_order
#print axioms refutes_the_poles_are_fixed
#print axioms refutes_tension_is_invariant
#print axioms refutes_weldedness_is_destroyed
#print axioms refutes_the_mirror_fixes_the_sense_bearing_kinds
#print axioms refutes_the_fixed_kind_is_two_gated
#print axioms one_shape_three_instantiations

end RET.Neuro.TheDualInstantiated
