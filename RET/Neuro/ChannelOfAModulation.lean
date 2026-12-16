/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.ChannelOfAModulation — a modulation's channel is its axis, so the map to the Fano index
  is a computation; the segment stratum lands on the pairing line, and a triple drawn from it
  therefore generates nothing

## The gap this closes

`BranchShapeIsTheAssociator` proves two things about two different carriers and never joins them:
at `ν` it brackets **modulations** (`mul` over `units`, all `24³` triples associating), and at `σ`
it brackets **channels** (`chan i` for `i : Fin 7`, the shapes differing exactly on the generative
triples). The generation criterion lives on `Fin 7`; the objects that arrive and compose live in
`HQ`. Nothing sends one to the other — there is no `HQ → Fin 7` in the substrate.

Both halves of the composite are shipped, in the *same coordinates*:

* `TwoTAxisCount.canonAxis : HQ → ℤ × ℤ × ℤ` — a modulation's axis, sign-canonicalised;
* `SevenChannelsCarryTheFanoPlane.axisOf : Fin 7 → ℤ × ℤ × ℤ` — each channel's axis;
* and `SevenChannelsAreTheTetrahedronsAxes.canon3_agrees_with_canonAxis` certifies the two families
  are compared in one canonicalisation rather than two.

So the map is not an assignment: `channelOf x` is *found* by matching a modulation's own axis
against the seven, and `axisOf_injective` makes the match unique. Nothing is tabulated — the search
condition is an equation between two shipped functions.

## What it computes, and the consequence

The two families come out where the axis structure puts them: the six order-4 units land on the
three **pairing** channels (`fourFold_channels_are_pairing`) and the eight order-3 units on the four
**vertex** channels (`threeFold_channels_are_vertex`), two units per channel in each family
(`two_fourFold_per_pairing_channel`, `two_threeFold_per_vertex_channel`) — the shipped
`each_coord_carries_two` / `each_diag_carries_two` counts, now read through the index.

That fixes something immediately. Three *distinct* pairing channels are all three of them, and all
three of them are `pairingLine`, which is a line (`three_distinct_pairing_channels_are_the_line`).
Hence:

  > **`the_segment_stratum_cannot_generate`** — three modulations drawn from the order-4 stratum, on
  > three distinct channels, are collinear, so the two bracketings agree and nothing is generated.

This is not a new fact about the group; it is `BranchSegmentStratum.stratum_is_closed` (*"fours never
make a three"*) and `stratum_is_generated_from_below` (*"every four is a composite of two threes"*)
arriving through the incidence instead of through the multiplication table. Two routes with no
shared step, and the same verdict: **the stratum cannot produce content, it can only receive it.**
`SevenChannelsCarryTheFanoPlane` already names the same sector as the one `ArborCarriesOnlyTheAspect`
proves can never carry.

## Honest scope

F (0-sorry, no `native_decide`, this module): the map and its totality on the axial units; that it
recovers the axis and that the recovering channel is unique; the two families' images and their
two-per-channel counts; that three distinct pairing channels are the pairing line and that the line
is a line; that a collinear triple does not generate; and the composite — that a triple drawn from
the order-4 stratum on three distinct channels cannot generate.

**NOT built, and it is the other half of the step this was asked for.** This is
**modulation → channel**, not **synapse → channel**. A synapse is a `Pair` (`SynapseIsTheMediator`,
`ConnectionIsAPair.link a b = ⟨a, b⟩`), and nothing here sends a `Pair` to an `HQ`. Whether a
connection carries a modulation — and which one — is untouched, so the map from the synaptic carrier
is not closed by this module. What is closed is the half whose two ends were already shipped in one
coordinate system; the remaining half has no such pair of ends and should not be assumed to be a
lookup away.

No domain term occurs in any statement.
-/

import RET.Neuro.BranchShapeIsTheAssociator
import Mathlib

set_option linter.unusedVariables false
set_option maxRecDepth 40000

namespace RET.Neuro.ChannelOfAModulation

open RET.Neuro.BinaryTetrahedralUnits (HQ units)
open RET.Neuro.TwoTAxisCount (canonAxis axial)
open RET.Neuro.ChannelLevelAggregatesToOneModulation (threeFold fourFold)
open RET.Neuro.SevenChannelsCarryTheFanoPlane
  (axisOf Collinear pairingLine pairingChannels vertexChannels tetraLines)
open RET.Neuro.SevenChannelsAreTheTetrahedronsAxes (parallel3)
open RET.Neuro.GenerationIsNonCollinearity (Generates chan)
open RET.Neuro.BranchShapeIsTheAssociator
  (leftShape rightShape sigma_bracketings_differ_iff_generates shape_is_data_iff_not_collinear)

/-! ## §1 — the map: a modulation's channel is the channel with its axis -/

/-- The seven channel indices. An enumeration of `Fin 7`, not a table of assignments — the content
below is the matching condition, which is an equation between two shipped functions. -/
def allChannels : List (Fin 7) := [0, 1, 2, 3, 4, 5, 6]

/-- **F — the enumeration is complete.** -/
theorem allChannels_complete : ∀ c : Fin 7, c ∈ allChannels := by decide

/-- **The channel of a modulation**: the channel whose axis is *parallel to* the modulation's own
axis, found by matching `TwoTAxisCount.canonAxis` against `SevenChannelsCarryTheFanoPlane.axisOf`.

The comparison is `parallel3` and not equality, because a unit's canonicalised axis is a scaled
direction — `canonAxis` on a coordinate unit returns `(2,0,0)` where `axisOf` returns `(1,0,0)` —
and parallelism is the test `SevenChannelsAreTheTetrahedronsAxes` itself uses for "same axis"
(`pair_axes_are_coordinate`, `pair_axes_exhaust_coordinate`). Equality would make the map partial:
`decide` refutes totality outright. -/
def channelOf (x : HQ) : Option (Fin 7) :=
  allChannels.find? (fun c => decide (parallel3 (axisOf c) (canonAxis x)))

/-- **F — distinct channels have distinct axes.** -/
theorem axisOf_injective : ∀ c d : Fin 7, axisOf c = axisOf d → c = d := by decide

/-- **F — and distinct channels' axes are not parallel**, which is the form uniqueness needs once
the comparison is parallelism. -/
theorem axisOf_pairwise_not_parallel :
    ∀ c d : Fin 7, c ≠ d → ¬ parallel3 (axisOf c) (axisOf d) := by decide

/-- **F — the map is total on the axial units.** Every modulation with an axis has a channel. -/
theorem channelOf_isSome : ∀ x ∈ axial, (channelOf x).isSome = true := by decide

/-- **F — and it recovers the axis.** The channel it returns is one whose axis is parallel to the
modulation's: the map is a match against shipped geometry, not a labelling. -/
theorem channelOf_axis :
    ∀ x ∈ axial, ∀ c : Fin 7, channelOf x = some c → parallel3 (axisOf c) (canonAxis x) := by
  decide

/-- **F — the channel matching a modulation is unique**, so `channelOf` returns *the* channel and
not merely *a* channel. Decided over the axial units against every pair of channels. -/
theorem channelOf_unique :
    ∀ x ∈ axial, ∀ c d : Fin 7,
      parallel3 (axisOf c) (canonAxis x) → parallel3 (axisOf d) (canonAxis x) → c = d := by
  decide

/-! ## §2 — where the two families land -/

/-- **F — the order-4 stratum lands on the pairing channels.** The six units of the segment stratum
carry the three coordinate axes, so their channels are `{0, 1, 2}`. -/
theorem fourFold_channels_are_pairing :
    ∀ x ∈ fourFold, ∃ c : Fin 7, channelOf x = some c ∧ c ∈ pairingChannels := by decide

/-- **F — stated on whichever channel the map returns**, which is the form the composite needs. -/
theorem fourFold_channel_mem :
    ∀ x ∈ fourFold, ∀ c : Fin 7, channelOf x = some c → c ∈ pairingChannels := by decide

/-- **F — and the order-3 units land on the vertex channels.** The three-fold content carries the
body-diagonal axes, so its channels are `{3, 4, 5, 6}`. -/
theorem threeFold_channels_are_vertex :
    ∀ x ∈ threeFold, ∃ c : Fin 7, channelOf x = some c ∧ c ∈ vertexChannels := by decide

theorem threeFold_channel_mem :
    ∀ x ∈ threeFold, ∀ c : Fin 7, channelOf x = some c → c ∈ vertexChannels := by decide

/-- **F — two order-4 units per pairing channel.** The shipped `each_coord_carries_two`, read
through the index. -/
theorem two_fourFold_per_pairing_channel :
    ∀ c ∈ pairingChannels,
      (fourFold.filter (fun x => decide (channelOf x = some c))).length = 2 := by decide

/-- **F — and two order-3 units per vertex channel.** -/
theorem two_threeFold_per_vertex_channel :
    ∀ c ∈ vertexChannels,
      (threeFold.filter (fun x => decide (channelOf x = some c))).length = 2 := by decide

/-- **F — the two families are disjoint in the index**, so a modulation's channel determines which
stratum it came from. -/
theorem families_are_disjoint : ∀ c : Fin 7, ¬ (c ∈ pairingChannels ∧ c ∈ vertexChannels) := by
  decide

/-! ## §3 — three distinct pairing channels are the pairing line -/

/-- **F — the pairing line is a line.** -/
theorem pairingLine_is_a_line : pairingLine ∈ tetraLines := by decide

/-- **F — three distinct pairing channels are collinear.** There are only three, so a distinct
triple drawn from them exhausts the family, and the family is the pairing line. -/
theorem pairing_triples_are_collinear :
    ∀ i j k : Fin 7, i ∈ pairingChannels → j ∈ pairingChannels → k ∈ pairingChannels →
      i ≠ j → j ≠ k → i ≠ k → Collinear i j k := by decide

/-! ## §4 — and a collinear triple generates nothing -/

/-- **F — a collinear triple does not generate.** Composing the two shipped criteria: the two
bracketings differ exactly when the triple generates, and (for distinct channels) exactly when the
triple is not collinear. -/
theorem collinear_does_not_generate (i j k : Fin 7)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (h : Collinear i j k) : ¬ Generates i j k := by
  intro hg
  have hdiff := (sigma_bracketings_differ_iff_generates i j k).mpr hg
  exact (shape_is_data_iff_not_collinear i j k hij hjk hik).mp hdiff h

/-- **F — THE CONSEQUENCE: the segment stratum cannot generate.** Three modulations drawn from the
order-4 stratum, on three distinct channels, are collinear — so the two bracketings agree and no
content is produced. The stratum receives content; it does not make any.

This arrives by the incidence, where `BranchSegmentStratum.stratum_is_closed` and
`stratum_is_generated_from_below` arrive by the multiplication table. Two routes, no shared step. -/
theorem the_segment_stratum_cannot_generate :
    ∀ x ∈ fourFold, ∀ y ∈ fourFold, ∀ z ∈ fourFold,
      ∀ i j k : Fin 7, channelOf x = some i → channelOf y = some j → channelOf z = some k →
        i ≠ j → j ≠ k → i ≠ k → ¬ Generates i j k := by
  intro x hx y hy z hz i j k hxi hyj hzk hij hjk hik
  exact collinear_does_not_generate i j k hij hjk hik
    (pairing_triples_are_collinear i j k
      (fourFold_channel_mem x hx i hxi)
      (fourFold_channel_mem y hy j hyj)
      (fourFold_channel_mem z hz k hzk) hij hjk hik)

/-- **F — while a triple meeting the vertex family is not barred this way.** The pairing line is the
only line inside the pairing family, so a triple that leaves it is not collinear on these grounds —
which is where generation has to come from. Exhibited rather than quantified: two pairing channels
with one vertex channel is a generative triple. -/
theorem leaving_the_stratum_can_generate : Generates 0 1 3 := by decide

/-! ## §5 — capstone -/

/-- **F (capstone) — a modulation's channel is its axis, and the segment stratum cannot generate.**

(i) `channelOf` matches a modulation's own axis against the seven channels' axes, in the one
canonicalisation the substrate already certifies; distinct channels have distinct axes, so the match
is unique and the map is a computation rather than an assignment.
(ii) It is total on the axial units and recovers the axis it matched.
(iii) The order-4 stratum lands on the three pairing channels and the order-3 units on the four
vertex channels, two units per channel in each family — the shipped axis counts, read through the
index.
(iv) Three distinct pairing channels exhaust the family and are the pairing line, which is a line;
so such a triple is collinear.
(v) A collinear triple does not generate, hence three modulations from the order-4 stratum on
distinct channels generate nothing — the stratum receives content and cannot produce it, reached
here by the incidence where the group reaches it by the multiplication table.
(vi) A triple that leaves the stratum is not barred on these grounds. -/
theorem channel_of_a_modulation :
    (∀ c d : Fin 7, c ≠ d → ¬ parallel3 (axisOf c) (axisOf d)) ∧
    (∀ x ∈ axial, (channelOf x).isSome = true) ∧
    (∀ x ∈ axial, ∀ c : Fin 7, channelOf x = some c → parallel3 (axisOf c) (canonAxis x)) ∧
    (∀ x ∈ fourFold, ∃ c : Fin 7, channelOf x = some c ∧ c ∈ pairingChannels) ∧
    (∀ x ∈ threeFold, ∃ c : Fin 7, channelOf x = some c ∧ c ∈ vertexChannels) ∧
    (∀ c ∈ pairingChannels,
      (fourFold.filter (fun x => decide (channelOf x = some c))).length = 2) ∧
    (∀ i j k : Fin 7, i ∈ pairingChannels → j ∈ pairingChannels → k ∈ pairingChannels →
      i ≠ j → j ≠ k → i ≠ k → Collinear i j k) ∧
    (∀ x ∈ fourFold, ∀ y ∈ fourFold, ∀ z ∈ fourFold,
      ∀ i j k : Fin 7, channelOf x = some i → channelOf y = some j → channelOf z = some k →
        i ≠ j → j ≠ k → i ≠ k → ¬ Generates i j k) ∧
    Generates 0 1 3 :=
  ⟨axisOf_pairwise_not_parallel, channelOf_isSome, channelOf_axis,
   fourFold_channels_are_pairing, threeFold_channels_are_vertex,
   two_fourFold_per_pairing_channel, pairing_triples_are_collinear,
   the_segment_stratum_cannot_generate, leaving_the_stratum_can_generate⟩

/-! ## Axiom footprint -/

#print axioms allChannels_complete
#print axioms axisOf_injective
#print axioms axisOf_pairwise_not_parallel
#print axioms channelOf_isSome
#print axioms channelOf_axis
#print axioms channelOf_unique
#print axioms fourFold_channels_are_pairing
#print axioms fourFold_channel_mem
#print axioms threeFold_channels_are_vertex
#print axioms threeFold_channel_mem
#print axioms two_fourFold_per_pairing_channel
#print axioms two_threeFold_per_vertex_channel
#print axioms families_are_disjoint
#print axioms pairingLine_is_a_line
#print axioms pairing_triples_are_collinear
#print axioms collinear_does_not_generate
#print axioms the_segment_stratum_cannot_generate
#print axioms leaving_the_stratum_can_generate
#print axioms channel_of_a_modulation

end RET.Neuro.ChannelOfAModulation
