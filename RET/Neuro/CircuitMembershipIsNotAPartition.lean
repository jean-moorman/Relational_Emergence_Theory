/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.CircuitMembershipIsNotAPartition — the grouping relation is three-place, its grouping
  coordinate is a frame, and no locus yields a membership list

Asking how a population divides into circuits presupposes a **partition** — an equivalence relation
whose blocks are disjoint and exhaust. That presupposition is a substantive commitment three times
over: it demands that the grouping be **binary** (an equivalence relates two things), that it be
carried by a **frame-independent** coordinate (or the blocks move when nothing has), and that the
blocks be **determined** by what can be read. This module refutes all three, each from a different
part of the shipped substrate.

A third route — that the connection relation cannot be symmetric, since a symmetric weld identifies
nothing and a connection that identifies nothing carries no closure — is
`Convergence.ConnectionCarriesTheMinimalBinary` and is not restated here.

## §2 — the grouping relation is three-place, and its pairwise shadow is the complete relation

`GenerationIsNonCollinearity.assoc_zero_iff` decides generation on the seven channels: a triple
generates exactly when its channels are distinct and non-collinear, so `7` of the `35` triples glue
and `28` generate. Generation is therefore irreducibly three-place, and the natural binary shadow —
*these two channels co-occur in some generating triple* — is not merely weaker than it:

  > `every_pair_cogenerates` — **every** pair of distinct channels co-occurs in some generating
  > triple. The shadow is the complete relation.

so `shadow_is_an_equivalence` holds trivially and `shadow_has_one_block` says what it is worth: the
only partition the pairwise relation supports is the one with everything in a single block.
`pairwise_does_not_give_the_triple` exhibits the gap directly — the three coordinate channels are
pairwise co-generating and generate nothing.

**A partition read off pairwise data is therefore either the trivial one or an import.** That is a
sharper statement than "pairwise data underdetermines the grouping", and it is decided rather than
estimated.

## §3 — the coordinate that would group is a frame; the one that is invariant does not group

`SenseIsATypeNotAState.conjugation_moves_the_channel`: the axis moves under a change of frame, and
receiving a modulation *is* a change of frame. So grouping by channel is not stable when one member
of a pair receives something and the other does not (`channel_grouping_is_not_frame_stable`).

`LocusFollowsTheChannelClass.locus_is_frame_invariant`: the locus never moves. But it is a function
of the order alone, so it cuts the *repertoire* into three classes of sizes `2 / 6 / 16` whatever
population is in front of it (`locus_grouping_is_a_property_of_the_repertoire`) — it is a type, and
a type shared population-wide groups nothing.

**The coordinate that would group is the one that moves; the coordinate that holds still does not
group.**

## §4 — no locus yields a membership list, and the three fail differently

`EmissionIsIsometric.emission_loci_are_three` puts three σ mirror edges into the ambient with no
privileged output view, and `ScopeIsIndexedByTheVertex` computes each one's precision scope from its
tail vertex's position in the skeleton rather than assigning it. The three then differ in kind:

  * **lossy** — undetermined at every bounded stage *and* by the whole: the reading is idempotent, so
    iterating it is not more data and the fibre is never separated;
  * **finite-exact** — determined at a bounded stage; but what is determined is the composite, and
    `ChannelLevelAggregatesToOneModulation.aggregate_not_injective` exhibits two distinct populations
    **of the same size** with the same composite;
  * **limit-only** — undetermined at every finite rung, determined by the whole family.

So exactly one locus answers exactly, and what it answers is not a membership list; the other two
fail, and `destroying_is_not_deferring` proves the two failures are different.

## Scope

Every statement is over the shipped objects — the seven channels, the constructed group, the CA-0
skeleton — and no domain term occurs in any of them. `GenerationIsNonCollinearity` is proved on
`Fin 7` and is used here on `Fin 7` and nowhere else; evaluating that criterion on group elements is
a domain error the tree has made before. The reading of the three loci as three levels at which one
might group is `MODEL.md` §1's and is not a theorem here.
-/

import RET.Neuro.GenerationIsNonCollinearity
import RET.Neuro.ScopeIsIndexedByTheVertex
import RET.Neuro.LocusFollowsTheChannelClass
import RET.Neuro.ChannelLevelAggregatesToOneModulation
import Mathlib

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace RET.Neuro.CircuitMembershipIsNotAPartition

open RET.Neuro.BinaryTetrahedralUnits (HQ units)
open RET.Neuro.TwoTAxisCount (canonAxis)
open RET.Neuro.TwoTGateWidths (order)
open RET.Neuro.MirrorClassInvolution (conjBy)
open RET.Neuro.GenerationIsNonCollinearity (Generates)
open RET.Neuro.SevenChannelsCarryTheFanoPlane (Collinear)
open RET.Neuro.LocusFollowsTheChannelClass (Locus locusOf)
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (EdgeLabel Vertex)
open RET.Convergence.CA0MirrorGraph (mirrorEndpoints)
open RET.Neuro.ScopeIsIndexedByTheVertex (Scope scopeAt)
open RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization (SpectralCarrier)

/-! ## §1 — the pairwise shadow of a three-place relation -/

/-- The **pairwise shadow** of generation: two channels stand in it when they co-occur in some
generating triple. This is the strongest binary relation a three-place one can cast, and it is what
any grouping built from pairwise data has available. -/
def Cogenerates (i j : Fin 7) : Prop :=
  ∃ k : Fin 7, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ Generates i j k

instance (i j : Fin 7) : Decidable (Cogenerates i j) := by unfold Cogenerates; infer_instance

/-- **Every pair of distinct channels co-generates.** The line through two channels has a third
point and four channels lie off it, so a completing channel always exists. The shadow is therefore
the complete relation on distinct pairs — it carries no grouping information at all. -/
theorem every_pair_cogenerates : ∀ i j : Fin 7, i ≠ j → Cogenerates i j := by decide

/-- The shadow, closed up reflexively — the relation "same block" would have to be. -/
def ShadowRel (i j : Fin 7) : Prop := i = j ∨ Cogenerates i j

instance (i j : Fin 7) : Decidable (ShadowRel i j) := by unfold ShadowRel; infer_instance

/-- **The shadow is total.** -/
theorem shadow_is_total : ∀ i j : Fin 7, ShadowRel i j := by decide

/-- **So it is an equivalence relation** — trivially, being total. -/
theorem shadow_is_an_equivalence : Equivalence ShadowRel :=
  ⟨fun i => Or.inl rfl, fun {i j} _ => shadow_is_total j i, fun {i j k} _ _ => shadow_is_total i k⟩

/-- **And it has exactly one block.** Every pair of channels is related, so the only partition the
pairwise shadow induces is the one that puts everything together. A grouping read off pairwise data
is either that trivial partition or something imported from outside the data. -/
theorem shadow_has_one_block : ∀ i j : Fin 7, ShadowRel i j := shadow_is_total

/-- **The gap, exhibited.** The three coordinate channels are pairwise co-generating and the triple
generates nothing: it is a Fano line. So the three-place relation is not recoverable from its own
pairwise shadow, and the failure is not marginal — it is the line the arbor independently cannot
carry. -/
theorem pairwise_does_not_give_the_triple :
    Cogenerates 0 1 ∧ Cogenerates 1 2 ∧ Cogenerates 0 2 ∧ ¬ Generates 0 1 2 := by decide

/-- **The counts behind it, re-exported.** Seven of the thirty-five distinct triples glue and
twenty-eight generate — so the three-place relation is non-trivial exactly where the shadow is
uniform. -/
theorem the_seven_lines_glue :
    (RET.Neuro.GenerationIsNonCollinearity.channelTriples.filter
      (fun s => s ∈ RET.Neuro.SevenChannelsCarryTheFanoPlane.tetraLines)).card = 7 ∧
    (RET.Neuro.GenerationIsNonCollinearity.channelTriples.filter
      (fun s => s ∉ RET.Neuro.SevenChannelsCarryTheFanoPlane.tetraLines)).card = 28 :=
  ⟨RET.Neuro.GenerationIsNonCollinearity.gluing_count,
   RET.Neuro.GenerationIsNonCollinearity.generating_count⟩

/-- **A repeated channel never generates**, so no multiplicity of contributions on one channel
substitutes for the third. Grouping by how much arrives is not grouping by what generates. -/
theorem multiplicity_never_substitutes : ∀ i k : Fin 7, ¬ Generates i i k :=
  fun i k => (RET.Neuro.GenerationIsNonCollinearity.repeated_channel_never_generates i k).1

/-! ## §2 — the grouping coordinate is a frame -/

/-- Two modulations stand on the **same channel** when their axes agree. This is the only coordinate
with any grouping power: it cuts the repertoire finely and depends on the individual. -/
def sameChannel (q r : HQ) : Prop := canonAxis q = canonAxis r

/-- **Grouping by channel is not frame-stable.** Receiving a modulation is a change of frame, and
conjugation moves the axis; so a pair standing on one channel need not still stand on one after one
of the two has received something. In a population every unit is conjugated by what reaches it, and
what reaches them differs. -/
theorem channel_grouping_is_not_frame_stable :
    ∃ q ∈ units, ∃ h ∈ units, sameChannel q q ∧ ¬ sameChannel (conjBy h q) q := by
  obtain ⟨q, hq, h, hh, hne⟩ := RET.Neuro.SenseIsATypeNotAState.conjugation_moves_the_channel
  exact ⟨q, hq, h, hh, rfl, hne⟩

/-- **Grouping by locus is frame-stable** — conjugation never moves it. -/
theorem locus_grouping_is_frame_stable :
    ∀ q ∈ units, ∀ h ∈ units, locusOf (conjBy h q) = locusOf q :=
  RET.Neuro.LocusFollowsTheChannelClass.locus_is_frame_invariant

/-- **But the locus is a property of the repertoire, not of a population.** It is a function of the
order alone, so it always cuts the same three classes of sizes `2 / 6 / 16`, whatever is in front of
it. A grouping every population shares is not a grouping into circuits. -/
theorem locus_grouping_is_a_property_of_the_repertoire :
    (units.filter (fun q => locusOf q = Locus.volumetric)).length = 2 ∧
    (units.filter (fun q => locusOf q = Locus.emission)).length = 6 ∧
    (units.filter (fun q => locusOf q = Locus.apical)).length = 16 :=
  RET.Neuro.LocusFollowsTheChannelClass.locus_partition

/-- **And it is determined by the order alone**, which is what makes it a type rather than a
grouping: two modulations of the same order are inseparable by it. -/
theorem locus_is_determined_by_the_order :
    ∀ q ∈ units, ∀ r ∈ units, order q = order r → locusOf q = locusOf r :=
  RET.Neuro.LocusFollowsTheChannelClass.locus_determined_by_order

/-- **The two coordinates, opposed.** One would group and does not hold still; the other holds still
and does not group. There is no third: the locus is the order's function and the channel is the
frame's. -/
theorem the_two_coordinates_are_opposed :
    (∃ q ∈ units, ∃ h ∈ units, sameChannel q q ∧ ¬ sameChannel (conjBy h q) q) ∧
    (∀ q ∈ units, ∀ h ∈ units, locusOf (conjBy h q) = locusOf q) ∧
    (∀ q ∈ units, ∀ r ∈ units, order q = order r → locusOf q = locusOf r) :=
  ⟨channel_grouping_is_not_frame_stable, locus_grouping_is_frame_stable,
   locus_is_determined_by_the_order⟩

/-! ## §3 — the three loci, and the three ways a grouping read at one fails -/

/-- **Three loci, one per view, all into the ambient.** -/
theorem three_loci :
    mirrorEndpoints .sigma_D = (Vertex.D, Vertex.A) ∧
    mirrorEndpoints .sigma_B = (Vertex.B, Vertex.A) ∧
    mirrorEndpoints .sigma_S = (Vertex.S, Vertex.A) :=
  RET.Neuro.ThreeEmissionLoci.three_loci

/-- **And they are three distinct edges**, so there is no single place at which to read. -/
theorem no_privileged_locus :
    mirrorEndpoints .sigma_D ≠ mirrorEndpoints .sigma_B ∧
    mirrorEndpoints .sigma_B ≠ mirrorEndpoints .sigma_S ∧
    mirrorEndpoints .sigma_D ≠ mirrorEndpoints .sigma_S :=
  RET.Neuro.ThreeEmissionLoci.loci_are_distinct

/-- **Each locus's scope is computed from its tail, not assigned.** -/
theorem the_three_scopes :
    scopeAt (mirrorEndpoints EdgeLabel.sigma_D).1 = Scope.lossy ∧
    scopeAt (mirrorEndpoints EdgeLabel.sigma_B).1 = Scope.finiteExact ∧
    scopeAt (mirrorEndpoints EdgeLabel.sigma_S).1 = Scope.limitOnly :=
  RET.Neuro.ScopeIsIndexedByTheVertex.emission_scopes

/-- **Destroying is not deferring.** The lossy reading is constant on a fibre at every stage — more
of it is not more data — while the limit-only family separates every pair. The two failures are
different in kind, so they are distinguishable by how they behave as data accumulates and not only
by how much they leave open. -/
theorem destroying_is_not_deferring :
    (∃ x y : ℝ, x ≠ y ∧ ∀ n : ℕ, (Int.fract^[n + 1]) x = (Int.fract^[n + 1]) y) ∧
    (∀ x y : SpectralCarrier, (∀ k, x.view k = y.view k) → x = y) :=
  RET.Neuro.ScopeIsIndexedByTheVertex.lossy_and_limit_only_differ_only_in_the_whole

/-- **The exact locus determines a composite, and the composite does not determine its
constituents.** Two distinct populations *of the same size* share a reading, so the one locus that
answers exactly does not answer with a membership list. -/
theorem the_exact_reading_does_not_determine_membership :
    ∃ L₁ : List HQ, ∃ L₂ : List HQ,
      L₁ ≠ L₂ ∧ L₁.length = L₂.length ∧
      (∀ x ∈ L₁, x ∈ units) ∧ (∀ x ∈ L₂, x ∈ units) ∧
      RET.Neuro.ChannelLevelAggregatesToOneModulation.aggregate L₁
        = RET.Neuro.ChannelLevelAggregatesToOneModulation.aggregate L₂ :=
  RET.Neuro.ChannelLevelAggregatesToOneModulation.aggregate_not_injective

/-- **No locus yields a membership list, assembled.** There are three, none privileged; their scopes
are computed and pairwise different; the lossy one never separates its fibre, the limit-only one is
determined only by the whole, and the finite-exact one determines a composite that two distinct
same-size populations share. -/
theorem no_locus_yields_a_membership_list :
    (mirrorEndpoints .sigma_D ≠ mirrorEndpoints .sigma_B) ∧
    (scopeAt (mirrorEndpoints EdgeLabel.sigma_D).1 = Scope.lossy ∧
      scopeAt (mirrorEndpoints EdgeLabel.sigma_B).1 = Scope.finiteExact ∧
      scopeAt (mirrorEndpoints EdgeLabel.sigma_S).1 = Scope.limitOnly) ∧
    (∃ x y : ℝ, x ≠ y ∧ ∀ n : ℕ, (Int.fract^[n + 1]) x = (Int.fract^[n + 1]) y) ∧
    (∀ x y : SpectralCarrier, (∀ k, x.view k = y.view k) → x = y) ∧
    (∃ L₁ : List HQ, ∃ L₂ : List HQ,
      L₁ ≠ L₂ ∧ L₁.length = L₂.length ∧
      (∀ x ∈ L₁, x ∈ units) ∧ (∀ x ∈ L₂, x ∈ units) ∧
      RET.Neuro.ChannelLevelAggregatesToOneModulation.aggregate L₁
        = RET.Neuro.ChannelLevelAggregatesToOneModulation.aggregate L₂) :=
  ⟨no_privileged_locus.1, the_three_scopes, destroying_is_not_deferring.1,
   destroying_is_not_deferring.2, the_exact_reading_does_not_determine_membership⟩

/-! ## §4 — capstone -/

/-- **Circuit membership is not a partition, on three counts.**

(i) *Not binary.* Generation is three-place, and its pairwise shadow is the complete relation on
distinct channels — an equivalence with exactly one block. The coordinate triple is pairwise
co-generating and generates nothing, and seven of the thirty-five triples fail the same way. So a
grouping read off pairwise data is the trivial one or an import.

(ii) *Not frame-independent.* The channel would group and moves under what a unit receives; the
locus holds still and is a function of the order, so it cuts the same three classes in front of
every population. Neither is a grouping into circuits.

(iii) *Not determined.* Three loci, none privileged, with scopes computed from the skeleton: the
lossy one never separates its fibre at any stage or in the limit, the limit-only one is determined
only by the whole family, and the finite-exact one determines a composite that two distinct
same-size populations share. -/
theorem circuit_membership_is_not_a_partition :
    (∀ i j : Fin 7, i ≠ j → Cogenerates i j) ∧
    (∀ i j : Fin 7, ShadowRel i j) ∧
    (Cogenerates 0 1 ∧ Cogenerates 1 2 ∧ Cogenerates 0 2 ∧ ¬ Generates 0 1 2) ∧
    (∃ q ∈ units, ∃ h ∈ units, sameChannel q q ∧ ¬ sameChannel (conjBy h q) q) ∧
    (∀ q ∈ units, ∀ h ∈ units, locusOf (conjBy h q) = locusOf q) ∧
    (∀ q ∈ units, ∀ r ∈ units, order q = order r → locusOf q = locusOf r) ∧
    (scopeAt (mirrorEndpoints EdgeLabel.sigma_D).1 = Scope.lossy ∧
      scopeAt (mirrorEndpoints EdgeLabel.sigma_B).1 = Scope.finiteExact ∧
      scopeAt (mirrorEndpoints EdgeLabel.sigma_S).1 = Scope.limitOnly) ∧
    (∃ L₁ : List HQ, ∃ L₂ : List HQ,
      L₁ ≠ L₂ ∧ L₁.length = L₂.length ∧
      (∀ x ∈ L₁, x ∈ units) ∧ (∀ x ∈ L₂, x ∈ units) ∧
      RET.Neuro.ChannelLevelAggregatesToOneModulation.aggregate L₁
        = RET.Neuro.ChannelLevelAggregatesToOneModulation.aggregate L₂) :=
  ⟨every_pair_cogenerates, shadow_is_total, pairwise_does_not_give_the_triple,
   channel_grouping_is_not_frame_stable, locus_grouping_is_frame_stable,
   locus_is_determined_by_the_order, the_three_scopes,
   the_exact_reading_does_not_determine_membership⟩

/-! ## Axiom footprint -/

#print axioms every_pair_cogenerates
#print axioms shadow_is_total
#print axioms shadow_is_an_equivalence
#print axioms shadow_has_one_block
#print axioms pairwise_does_not_give_the_triple
#print axioms the_seven_lines_glue
#print axioms multiplicity_never_substitutes
#print axioms channel_grouping_is_not_frame_stable
#print axioms locus_grouping_is_frame_stable
#print axioms locus_grouping_is_a_property_of_the_repertoire
#print axioms locus_is_determined_by_the_order
#print axioms the_two_coordinates_are_opposed
#print axioms three_loci
#print axioms no_privileged_locus
#print axioms the_three_scopes
#print axioms destroying_is_not_deferring
#print axioms the_exact_reading_does_not_determine_membership
#print axioms no_locus_yields_a_membership_list
#print axioms circuit_membership_is_not_a_partition

end RET.Neuro.CircuitMembershipIsNotAPartition
