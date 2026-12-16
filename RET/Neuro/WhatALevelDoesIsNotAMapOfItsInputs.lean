/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.WhatALevelDoesIsNotAMapOfItsInputs — no order-blind summary of what arrives determines
  what a level does; what crosses carries no magnitude; a count of distinct contributors
  over-admits; and what is produced is a channel that was NOT among the contributors

"What does this level compute of its inputs" presupposes that what it does is a **function of what
arrives** — determined by an other. Every piece needed to refuse that and to say what happens
instead is shipped, in four modules, and nothing has assembled them.

## §1 — three refusals, each a theorem

**(a) No order-blind summary determines the composite.** A summary that cannot tell two orderings
apart cannot determine what the level does:

  > `no_order_blind_summary_determines_the_composite` — for **every** `β` and every
  > `f : List HQ → β` invariant under permutation, `f L = f L'` does not imply the composites agree.

The witness is two elements (`[j, i]` against `[i, j]`), so this is not a large-population effect: it
is `not_commutative` at the population. Any account in which what arrives is summarised by a total,
a rate, a mean, or a multiset is refuted at two contributors.

**(b) What crosses carries no magnitude.** `no_readout_separates_magnitudes` — for *every* function
of what crosses, two contents differing only in magnitude give the same value. So what leaves cannot
report how much arrived, and an input→output map has nothing to be a map *of* on the output side
either.

**(c) A count of distinct contributors over-admits.** `three_distinct_is_not_sufficient`: three
pairwise-distinct channels need not generate. Twenty-eight triples of thirty-five do
(`generating_count`, `gluing_count`); the seven that do not are exactly the lines.

## §2 — and what happens instead: generation

  > `generates_iff_not_collinear` — a triple generates exactly when it is not a line;
  > `generated_channel_is_the_fourth` — the content produced is supported on **exactly one**
  > channel, the completion, with coefficient exactly `±2` — the minimal binary;
  > `fourth_is_new` — and that channel is **not one of the three**;
  > `fourth_closes_the_four` — each of the resulting four is the completion of the other three, so
  > no member is privileged and the four are one object.

So a level does not map what arrives onto an output. Three contributors produce content **elsewhere**
— at a locus their own incidence determines, in a quantum that is Move 5's binary, on a channel none
of them occupied. That is generation, and it is what the classical question was asking about under a
framing that cannot state it.

## §3 — the two functionals, typed oppositely

What a level **does** is order-dependent (`the_composite_is_order_dependent`); what it **reports**
upward is order-blind (`the_report_is_order_blind`). These are two different functionals of the same
arrival, and by §1(a) the second never determines the first. An account that measures only the
report — a count, a rate — is measuring the one that provably cannot fix the other.

## Honest scope

F (0-sorry, no `native_decide`): every theorem below. `no_order_blind_summary_determines_the_composite`
is the one new statement; the rest are re-exports assembled for the first time.

NOT claimed: that this exhausts what a level does, or that any particular arrival occurs. What is
shown is that the input→output framing is refused on three independent grounds and that generation
is what the shipped content puts in its place.

No domain term occurs in any statement.
-/

import RET.Neuro.ArborCarriesOnlyTheAspect
import RET.Neuro.GenerationIsNonCollinearity
import RET.Neuro.SevenChannelsCarryTheFanoPlane
import RET.Neuro.EmissionIsIsometric
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.WhatALevelDoesIsNotAMapOfItsInputs

open RET.Neuro.BinaryTetrahedralUnits (HQ units one negOne mul iU jU)
open RET.Neuro.ChannelLevelAggregatesToOneModulation (aggregate)
open RET.Neuro.ArborCarriesOnlyTheAspect
  (aspect arborAspect arborAspect_perm aggregate_not_perm_invariant)
open RET.Neuro.SevenChannelsCarryTheFanoPlane (Collinear tetraLines)
open RET.Neuro.GenerationIsNonCollinearity
  (Generates chan fourth generates_iff_not_collinear generating_count gluing_count
   three_distinct_is_not_sufficient generated_channel_is_the_fourth fourth_is_new
   fourth_closes_the_four channelTriples)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)

/-! ## §1(a) — no order-blind summary determines the composite -/

/-- A summary of what arrives is **order-blind** when it cannot tell two orderings apart. Every
total, mean, rate, or multiset-valued summary is one. -/
def IsOrderBlind {β : Type} (f : List HQ → β) : Prop :=
  ∀ L L' : List HQ, L.Perm L' → f L = f L'

/-- **F (re-exported) — what a level DOES is order-dependent.** Two arrivals that are permutations
of one another deliver different composites, at two contributors. -/
theorem the_composite_is_order_dependent :
    ∃ L L' : List HQ, L.Perm L' ∧ aggregate L ≠ aggregate L' :=
  aggregate_not_perm_invariant

/-- **F (re-exported) — while what it REPORTS upward is order-blind.** -/
theorem the_report_is_order_blind : IsOrderBlind arborAspect :=
  fun _ _ h => arborAspect_perm h

/-- **F — THE REFUSAL. No order-blind summary of what arrives determines what the level does.** For
every target type and every permutation-invariant summary, agreeing on the summary does not force
the composites to agree. A total, a rate, a mean, a multiset — each is order-blind, and each is
refuted here at two contributors. -/
theorem no_order_blind_summary_determines_the_composite {β : Type} (f : List HQ → β)
    (hf : IsOrderBlind f) :
    ¬ (∀ L L' : List HQ, f L = f L' → aggregate L = aggregate L') := by
  intro h
  obtain ⟨L, L', hperm, hne⟩ := the_composite_is_order_dependent
  exact hne (h L L' (hf L L' hperm))

/-- **F — in particular the level's own upward report does not determine it.** The one summary the
level actually sends is order-blind, hence cannot fix what the level did. -/
theorem the_report_does_not_determine_the_composite :
    ¬ (∀ L L' : List HQ, arborAspect L = arborAspect L' → aggregate L = aggregate L') :=
  no_order_blind_summary_determines_the_composite arborAspect the_report_is_order_blind

/-! ## §1(b) — what crosses carries no magnitude -/

/-- **F (re-exported) — no readout of what crosses separates two magnitudes.** For every function of
what crosses, two contents differing only in magnitude give the same value. So the output side
carries nothing an input→output map could be a map onto. -/
theorem what_crosses_carries_no_magnitude (f : ℂ → ℝ) (a b y : ℝ) :
    f (gccCollapse ⟨a, y⟩) = f (gccCollapse ⟨b, y⟩) :=
  RET.Neuro.EmissionIsIsometric.no_readout_separates_magnitudes f a b y

/-! ## §1(c) — a count of contributors over-admits -/

/-- **F (re-exported) — three distinct contributors need not generate.** So a criterion phrased as a
count admits triples that produce nothing. -/
theorem a_count_of_contributors_over_admits :
    ∃ i j k : Fin 7, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ¬ Generates i j k :=
  three_distinct_is_not_sufficient

/-- **F (re-exported) — twenty-eight of thirty-five generate, and the seven that do not are the
lines.** The criterion is incidence, not cardinality. -/
theorem the_criterion_is_incidence :
    (channelTriples.filter (fun s => s ∉ tetraLines)).card = 28 ∧
    (channelTriples.filter (fun s => s ∈ tetraLines)).card = 7 :=
  ⟨generating_count, gluing_count⟩

/-- **F (re-exported) — and it is exactly non-collinearity.** -/
theorem generation_is_non_collinearity (i j k : Fin 7) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Generates i j k ↔ ¬ Collinear i j k :=
  generates_iff_not_collinear i j k hij hjk hik

/-! ## §2 — what happens instead -/

/-- **F (re-exported) — what is produced sits on exactly ONE channel, with the minimal binary as its
coefficient.** Generation is not diffuse and not graded: it is `±2` at a single locus the triple's
own incidence determines. -/
theorem what_is_produced_is_one_channel (i j k : Fin 7)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hc : ¬ Collinear i j k) :
    (RET.Neuro.GenerationIsNonCollinearity.assoc (chan i) (chan j) (chan k)
      = RET.Neuro.GenerationIsNonCollinearity.double (chan (fourth i j k)) ∨
     RET.Neuro.GenerationIsNonCollinearity.assoc (chan i) (chan j) (chan k)
      = - RET.Neuro.GenerationIsNonCollinearity.double (chan (fourth i j k))) :=
  generated_channel_is_the_fourth i j k hij hjk hik hc

/-- **F (re-exported) — AND IT IS NOT ONE OF THE CONTRIBUTORS.** The channel produced is off the
triple entirely. This is the positive content the input→output framing cannot state: what a level
does is put content where none of what arrived was. -/
theorem what_is_produced_was_not_among_the_contributors (i j k : Fin 7)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hc : ¬ Collinear i j k) :
    fourth i j k ≠ i ∧ fourth i j k ≠ j ∧ fourth i j k ≠ k :=
  fourth_is_new i j k hij hjk hik hc

/-- **F (re-exported) — and no member of the resulting four is privileged.** Each is the completion
of the other three, so the produced channel is not an "output" of the other three: the four are one
object. -/
theorem the_four_close_on_each_other (i j k : Fin 7)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hc : ¬ Collinear i j k) :
    fourth j k (fourth i j k) = i :=
  fourth_closes_the_four i j k hij hjk hik hc

/-! ## §3 — false variants, refuted -/

/-- **F — a summing account is refuted.** Summation is order-blind, so by §1(a) it cannot determine
the composite; exhibited concretely. -/
theorem refutes_a_summing_account :
    ¬ (∀ L L' : List HQ, (L.map aspect).sum = (L'.map aspect).sum →
        aggregate L = aggregate L') := by
  intro h
  obtain ⟨L, L', hperm, hne⟩ := the_composite_is_order_dependent
  exact hne (h L L' (hperm.map aspect).sum_eq)

/-- **F — and the level's action is not permutation-invariant**, exhibited on the two-element
witness so the refutation is not asymptotic. -/
theorem refutes_permutation_invariance :
    ([jU, iU] : List HQ).Perm [iU, jU] ∧ aggregate [jU, iU] ≠ aggregate [iU, jU] :=
  ⟨List.Perm.swap _ _ _, by decide⟩

/-- **F — generation is not a property of the count.** Some distinct triple generates and some does
not, so no function of "how many distinct contributors" decides it. -/
theorem refutes_cardinality_criterion :
    (∃ i j k : Fin 7, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ Generates i j k) ∧
    (∃ i j k : Fin 7, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ¬ Generates i j k) := by
  refine ⟨⟨0, 1, 3, by decide, by decide, by decide, by decide⟩, three_distinct_is_not_sufficient⟩

/-! ## §4 — capstone -/

/-- **F (capstone) — what a level does is not a map of what arrives.**

(i) No order-blind summary of what arrives determines the composite — for every target type and
every permutation-invariant summary, at two contributors. Totals, rates, means and multisets are
each order-blind.
(ii) What crosses carries no magnitude, so the output side reports nothing about how much arrived.
(iii) A count of distinct contributors over-admits: twenty-eight triples of thirty-five generate and
the criterion is incidence, not cardinality.
(iv) What happens instead is generation: content on exactly one channel, with the minimal binary as
its coefficient, at a locus the triple's incidence determines — and that channel is **not one of the
contributors**, with none of the resulting four privileged.
(v) What the level does is order-dependent while what it reports is order-blind, so the quantity an
observer receives is precisely the one that cannot fix what happened. -/
theorem what_a_level_does_is_not_a_map_of_its_inputs :
    (∀ {β : Type} (f : List HQ → β), IsOrderBlind f →
      ¬ (∀ L L' : List HQ, f L = f L' → aggregate L = aggregate L')) ∧
    (∀ (f : ℂ → ℝ) (a b y : ℝ), f (gccCollapse ⟨a, y⟩) = f (gccCollapse ⟨b, y⟩)) ∧
    (∃ i j k : Fin 7, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ¬ Generates i j k) ∧
    ((channelTriples.filter (fun s => s ∉ tetraLines)).card = 28) ∧
    (∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear i j k →
      fourth i j k ≠ i ∧ fourth i j k ≠ j ∧ fourth i j k ≠ k) ∧
    (∃ L L' : List HQ, L.Perm L' ∧ aggregate L ≠ aggregate L') ∧
    IsOrderBlind arborAspect :=
  ⟨fun f hf => no_order_blind_summary_determines_the_composite f hf,
   what_crosses_carries_no_magnitude, three_distinct_is_not_sufficient, generating_count,
   fourth_is_new, the_composite_is_order_dependent, the_report_is_order_blind⟩

/-! ## Axiom footprint -/

#print axioms the_composite_is_order_dependent
#print axioms the_report_is_order_blind
#print axioms no_order_blind_summary_determines_the_composite
#print axioms the_report_does_not_determine_the_composite
#print axioms what_crosses_carries_no_magnitude
#print axioms a_count_of_contributors_over_admits
#print axioms the_criterion_is_incidence
#print axioms generation_is_non_collinearity
#print axioms what_is_produced_is_one_channel
#print axioms what_is_produced_was_not_among_the_contributors
#print axioms the_four_close_on_each_other
#print axioms refutes_a_summing_account
#print axioms refutes_permutation_invariance
#print axioms refutes_cardinality_criterion
#print axioms what_a_level_does_is_not_a_map_of_its_inputs

end RET.Neuro.WhatALevelDoesIsNotAMapOfItsInputs
