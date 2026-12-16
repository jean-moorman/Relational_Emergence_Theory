/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheSelectionAndTheChannel — the gate selects on the counts and the channel is read off
  the modulation, so the two are orthogonal: any three modulations can arrive together, and what
  a co-active triple does is therefore decided by its channels alone

## What this states

`DrivenUnit` splits a gated closure into two conjuncts, one per register, and proves the radial one
**drive-proof**: `radial_blockade_survives_every_shift` — no winding shift of any size clears a
radial mismatch. So the selection of *which* afferents are live is made in the radial register, by
the closure counts, and a modulation cannot reach it.

`ChannelOfAModulation` sends a modulation to its channel by matching its axis. That is a function of
the modulation and of nothing else.

Putting the two together gives the shape of the arbor's question:

  > **`selection_and_channel_are_orthogonal`** — eligibility ignores the modulation entirely and the
  > channel ignores the count entirely. Neither determines the other, and both crossings are
  > exhibited.

and hence the sharp consequence:

  > **`any_three_can_be_coactive`** — since eligibility depends only on the counts, three modulations
  > with the target's own count are co-active *whatever they are*. The gate places no constraint on
  > which channels arrive together.

So what a co-active triple *does* is not decided by the selection at all — it is decided by the
channels, which is what `channelOf` answers. The radial gate settles **when**; the channels settle
**what**.

## The consequence at the segment

With the channel question isolated, `ChannelOfAModulation.the_segment_stratum_cannot_generate`
applies directly: a co-active triple whose modulations are all drawn from the order-4 stratum
delivers three channels on the pairing line, so the two bracketings agree and nothing is generated
(`coactive_segment_triple_generates_nothing`). The stratum receives; it does not produce. A triple
that leaves the stratum is not barred this way.

## And the target cannot recover the triple

`composite_is_one_modulation` / `composite_hides_afferents`: however many afferents are co-active,
what arrives is one element of the same repertoire, and it provably hides its constituents. So the
channels of the arriving afferents are not readable from what the target receives
(`the_target_reads_one_channel`) — the triple's channel structure is content at the branch, not at
the unit.

## Honest scope

F (0-sorry, no `native_decide`, this module): the afferent and the selection; that eligibility is a
function of the counts alone and the channel a function of the modulation alone, with both crossings
exhibited; that any three modulations can be made co-active; the rotation facts re-exported at the
afferent; that a co-active triple drawn from the order-4 stratum generates nothing and that leaving
the stratum is not barred; and that the composite is one unit which hides its constituents.

**NOT claimed.** That an `Afferent` — a modulation together with a source count — is what a synapse
delivers. `SynapseIsTheMediator` makes a synapse the return face of the two-sidedness exchange on
`Pair`, and no map from `Pair` to `HQ` exists or is built here. What is built is the *selection*
stated on the objects the substrate already gates with: `DrivenUnit`'s counts and the modulation
repertoire. Reading `Afferent` as a synapse's delivery is a further step and is not taken.

Nor is the isometric conjunct's closure condition composed here: `no_single_afferent_fires_from_rest`
is re-exported to record that one eligible afferent never suffices, but the composite's reaching of
closure is `DrivenUnit`'s and is not re-derived.

No domain term occurs in any statement.

**The modulus.** Statements here are at the modulus `base` (or its powers), the per-rung count of
non-reinforcing cells. Among moduli that count closures, the carry whose firing on the rungs is derived
is the one-rung carry (`TheCarryBetweenLevelsHasModulusOneRung.derivedOnRungs_carryFires_iff`).
-/

import RET.Neuro.ChannelOfAModulation
import RET.Neuro.DrivenUnit
import Mathlib

set_option linter.unusedVariables false
set_option maxRecDepth 40000

namespace RET.Neuro.TheSelectionAndTheChannel

open RET.Neuro.BinaryTetrahedralUnits (HQ units)
open RET.Neuro.WeldIsCarryNotErasure (base)
open RET.Neuro.ChannelLevelAggregatesToOneModulation (aggregate aggregate_mem threeFold fourFold)
open RET.Neuro.DrivenUnit
  (ClearAt Reaches clearAt_rotates clearAt_period base_int
   no_single_afferent_fires_from_rest composite_is_one_modulation composite_hides_afferents)
open RET.Neuro.ChannelOfAModulation
  (channelOf fourFold_channel_mem the_segment_stratum_cannot_generate
   leaving_the_stratum_can_generate)
open RET.Neuro.SevenChannelsCarryTheFanoPlane (pairingChannels)
open RET.Neuro.GenerationIsNonCollinearity (Generates)

/-! ## §1 — the afferent, and the selection -/

/-- An **afferent**: a modulation arriving with a source closure count. The two fields are the two
registers' data — the modulation is isometric content, the count radial. -/
structure Afferent where
  /-- The modulation carried. -/
  modulation : HQ
  /-- The source's closure count. -/
  count : ℤ

/-- The **selection**: an afferent is eligible at a target of count `b` when their closure counts
agree modulo the modulus `base`. This is `DrivenUnit.ClearAt` at `base`, and nothing else. -/
def Eligible (b : ℤ) (x : Afferent) : Prop := ClearAt ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) x.count b

instance (b : ℤ) (x : Afferent) : Decidable (Eligible b x) := by
  unfold Eligible; infer_instance

/-- A list of afferents is **co-active** at a target when every one of them is eligible there. -/
def Coactive (b : ℤ) (xs : List Afferent) : Prop := ∀ x ∈ xs, Eligible b x

/-- The **channel delivered** by an afferent: the channel of its modulation. -/
def deliveredChannel (x : Afferent) : Option (Fin 7) := channelOf x.modulation

/-! ## §2 — the two are orthogonal -/

/-- **F — ELIGIBILITY IGNORES THE MODULATION.** Two afferents with the same count are eligible
together whatever modulations they carry: the selection is made in the radial register, which
`radial_blockade_survives_every_shift` proves no modulation can reach. -/
theorem eligibility_ignores_the_modulation (m m' : HQ) (n b : ℤ) :
    Eligible b ⟨m, n⟩ ↔ Eligible b ⟨m', n⟩ := Iff.rfl

/-- **F — AND THE CHANNEL IGNORES THE COUNT.** Two afferents carrying one modulation deliver one
channel whatever their counts: the channel is read off the axis, which is isometric content. -/
theorem channel_ignores_the_count (m : HQ) (n n' : ℤ) :
    deliveredChannel ⟨m, n⟩ = deliveredChannel ⟨m, n'⟩ := rfl

/-- **F — one modulation, two eligibilities.** The same modulation is eligible at one count and not
at another, so the channel does not determine the selection. -/
theorem same_channel_differs_in_eligibility (m : HQ) :
    Eligible 0 ⟨m, 0⟩ ∧ ¬ Eligible 0 ⟨m, 1⟩ := by
  constructor
  · show ((0 : ℤ) - 0) % ((base : ℕ) : ℤ) = 0
    rw [RET.Neuro.DrivenUnit.base_int]; decide
  · show ¬ (((1 : ℤ) - 0) % ((base : ℕ) : ℤ) = 0)
    rw [RET.Neuro.DrivenUnit.base_int]; decide

/-- **F — one eligibility, two channels.** Two modulations of the segment stratum carry different
channels, and at equal counts both are eligible together — so the selection does not determine the
channel. -/
theorem same_eligibility_differs_in_channel :
    ∃ m ∈ fourFold, ∃ m' ∈ fourFold, channelOf m ≠ channelOf m' := by decide

/-- **F — THE ORTHOGONALITY, assembled.** Eligibility is a function of the counts alone, the channel
a function of the modulation alone, and both crossings occur: same channel with differing
eligibility, same eligibility with differing channels. The two registers' data do not constrain each
other. -/
theorem selection_and_channel_are_orthogonal :
    (∀ (m m' : HQ) (n b : ℤ), Eligible b ⟨m, n⟩ ↔ Eligible b ⟨m', n⟩) ∧
    (∀ (m : HQ) (n n' : ℤ), deliveredChannel ⟨m, n⟩ = deliveredChannel ⟨m, n'⟩) ∧
    (∀ m : HQ, Eligible 0 ⟨m, 0⟩ ∧ ¬ Eligible 0 ⟨m, 1⟩) ∧
    (∃ m ∈ fourFold, ∃ m' ∈ fourFold, channelOf m ≠ channelOf m') :=
  ⟨eligibility_ignores_the_modulation, channel_ignores_the_count,
   same_channel_differs_in_eligibility, same_eligibility_differs_in_channel⟩

/-! ## §3 — so the gate places no constraint on which channels arrive together -/

/-- **F — an afferent at the target's own count is eligible.** -/
theorem at_the_targets_count_is_eligible (m : HQ) (b : ℤ) : Eligible b ⟨m, b⟩ := by
  show (b - b) % ((base : ℕ) : ℤ) = 0
  simp

/-- **F — ANY THREE MODULATIONS CAN BE CO-ACTIVE.** Whatever they are, placing them at the target's
own count makes all three eligible: the selection constrains *when* content arrives and places no
constraint whatever on *which channels* arrive together. -/
theorem any_three_can_be_coactive (m₁ m₂ m₃ : HQ) (b : ℤ) :
    Coactive b [⟨m₁, b⟩, ⟨m₂, b⟩, ⟨m₃, b⟩] := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> exact at_the_targets_count_is_eligible _ b

/-- **F — so what a co-active triple does is a question about its channels alone.** Any channel
combination is reachable by the gate, so nothing about generation is settled by the selection. -/
theorem the_question_is_the_channels (m₁ m₂ m₃ : HQ) (b : ℤ) :
    Coactive b [⟨m₁, b⟩, ⟨m₂, b⟩, ⟨m₃, b⟩] ∧
    deliveredChannel ⟨m₁, b⟩ = channelOf m₁ ∧
    deliveredChannel ⟨m₂, b⟩ = channelOf m₂ ∧
    deliveredChannel ⟨m₃, b⟩ = channelOf m₃ :=
  ⟨any_three_can_be_coactive m₁ m₂ m₃ b, rfl, rfl, rfl⟩

/-! ## §4 — the rotation, at the afferent -/

/-- **F — at the modulus `base`, at least one of three consecutive target counts is eligible.** -/
theorem one_phase_in_three (x : Afferent) (b : ℤ) :
    Eligible b x ∨ Eligible (b + 1) x ∨ Eligible (b + 2) x := by
  unfold Eligible ClearAt
  rw [base_int]
  omega

/-- **F (re-exported) — a closure moves the eligible class.** -/
theorem closure_rotates (x : Afferent) (b : ℤ) (h : Eligible b x) : ¬ Eligible (b + 1) x :=
  clearAt_rotates _ (by rw [base_int]; norm_num) x.count b h

/-- **F (re-exported) — with period the modulus.** -/
theorem rotation_period (x : Afferent) (b : ℤ) :
    Eligible (b + ((base : ℕ) : ℤ)) x ↔ Eligible b x :=
  clearAt_period _ x.count b

/-- **F (re-exported) — and one eligible afferent never suffices**, since every width is at most a
half-turn. So a triple is not an arbitrary choice of arity; it is what the widths require. -/
theorem one_is_never_enough (w : ℝ) (hw : w ≤ 1 / 2) : ¬ Reaches 0 w :=
  no_single_afferent_fires_from_rest w hw

/-! ## §5 — the consequence at the segment -/

/-- **F — A CO-ACTIVE TRIPLE DRAWN FROM THE SEGMENT STRATUM GENERATES NOTHING.** Their three
channels lie on the pairing line, so the two bracketings agree. The selection played no part in
this: any three modulations can be co-active, and it is the channels that decide. -/
theorem coactive_segment_triple_generates_nothing
    (b : ℤ) (x y z : Afferent)
    (hx : x.modulation ∈ fourFold) (hy : y.modulation ∈ fourFold) (hz : z.modulation ∈ fourFold)
    (i j k : Fin 7)
    (hi : deliveredChannel x = some i) (hj : deliveredChannel y = some j)
    (hk : deliveredChannel z = some k)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ¬ Generates i j k :=
  the_segment_stratum_cannot_generate x.modulation hx y.modulation hy z.modulation hz
    i j k hi hj hk hij hjk hik

/-- **F — and the triple is co-active, so the statement is not vacuous.** The same three
modulations, placed at the target's count, are all eligible. -/
theorem the_segment_triple_is_coactive (b : ℤ) (m₁ m₂ m₃ : HQ) :
    Coactive b [⟨m₁, b⟩, ⟨m₂, b⟩, ⟨m₃, b⟩] :=
  any_three_can_be_coactive m₁ m₂ m₃ b

/-- **F (re-exported) — while leaving the stratum is not barred.** A triple whose channels include a
vertex channel generates. -/
theorem leaving_the_stratum_generates : Generates 0 1 3 := leaving_the_stratum_can_generate

/-! ## §6 — the target reads one modulation, hiding the triple -/

/-- The modulation a target reads from a population of afferents: the composite of their
modulations. -/
def readModulation (xs : List Afferent) : HQ := aggregate (xs.map Afferent.modulation)

/-- **F — what arrives is one element of the repertoire.** -/
theorem readModulation_is_a_unit (xs : List Afferent)
    (h : ∀ x ∈ xs, x.modulation ∈ units) : readModulation xs ∈ units := by
  refine composite_is_one_modulation _ ?_
  intro m hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  exact h x hx

/-- **F — so the target reads one channel, not three.** Whatever the co-active triple's channels
were, what arrives carries the composite's channel. -/
theorem the_target_reads_one_channel (xs : List Afferent) :
    deliveredChannel ⟨readModulation xs, 0⟩ = channelOf (readModulation xs) := rfl

/-- **F (re-exported) — and the composite hides its constituents.** Every four-fold reading is
compatible with a purely three-fold population, and four-fold populations never produce a three-fold
reading — so the triple's channel structure is not recoverable downstream. It is content at the
branch, not at the unit. -/
theorem the_triple_is_not_recoverable :
    (∀ z ∈ fourFold, ∃ x ∈ threeFold, ∃ y ∈ threeFold,
      RET.Neuro.BinaryTetrahedralUnits.mul x y = z) ∧
    (∀ x ∈ fourFold, ∀ y ∈ fourFold,
      RET.Neuro.BinaryTetrahedralUnits.mul x y ∉ threeFold) :=
  composite_hides_afferents

/-! ## §7 — capstone -/

/-- **F (capstone) — the gate selects on the counts, the channel is read off the modulation, and
the two do not constrain each other.**

(i) An afferent carries a modulation and a count; the selection is the radial conjunct, a function
of the counts alone, and the delivered channel is a function of the modulation alone.
(ii) Both crossings occur — one modulation eligible at one count and not another, two modulations
eligible together on different channels — so neither datum determines the other.
(iii) Hence **any three modulations can be made co-active**, and the gate places no constraint at
all on which channels arrive together: what a co-active triple does is a question about its channels.
(iv) At the modulus `base`, at least one of three consecutive target counts is eligible and a closure
rotates the class with period the modulus; one eligible afferent never suffices.
(v) A co-active triple drawn from the order-4 stratum delivers three channels on the pairing line
and generates nothing; leaving the stratum is not barred.
(vi) What the target reads is one element of the repertoire, and it hides the constituents — the
triple's channel structure is content at the branch and not at the unit. -/
theorem the_selection_and_the_channel :
    (∀ (m m' : HQ) (n b : ℤ), Eligible b ⟨m, n⟩ ↔ Eligible b ⟨m', n⟩) ∧
    (∀ (m : HQ) (n n' : ℤ), deliveredChannel ⟨m, n⟩ = deliveredChannel ⟨m, n'⟩) ∧
    (∀ m : HQ, Eligible 0 ⟨m, 0⟩ ∧ ¬ Eligible 0 ⟨m, 1⟩) ∧
    (∃ m ∈ fourFold, ∃ m' ∈ fourFold, channelOf m ≠ channelOf m') ∧
    (∀ (m₁ m₂ m₃ : HQ) (b : ℤ), Coactive b [⟨m₁, b⟩, ⟨m₂, b⟩, ⟨m₃, b⟩]) ∧
    (∀ (x : Afferent) (b : ℤ), Eligible b x → ¬ Eligible (b + 1) x) ∧
    (∀ (x : Afferent) (b : ℤ), Eligible (b + ((base : ℕ) : ℤ)) x ↔ Eligible b x) ∧
    (∀ (b : ℤ) (x y z : Afferent), x.modulation ∈ fourFold → y.modulation ∈ fourFold →
      z.modulation ∈ fourFold → ∀ i j k : Fin 7,
      deliveredChannel x = some i → deliveredChannel y = some j → deliveredChannel z = some k →
      i ≠ j → j ≠ k → i ≠ k → ¬ Generates i j k) ∧
    Generates 0 1 3 ∧
    (∀ xs : List Afferent, (∀ x ∈ xs, x.modulation ∈ units) → readModulation xs ∈ units) :=
  ⟨eligibility_ignores_the_modulation, channel_ignores_the_count,
   same_channel_differs_in_eligibility, same_eligibility_differs_in_channel,
   any_three_can_be_coactive, closure_rotates, rotation_period,
   fun b x y z hx hy hz i j k hi hj hk hij hjk hik =>
     coactive_segment_triple_generates_nothing b x y z hx hy hz i j k hi hj hk hij hjk hik,
   leaving_the_stratum_generates, readModulation_is_a_unit⟩

/-! ## Axiom footprint -/

#print axioms eligibility_ignores_the_modulation
#print axioms channel_ignores_the_count
#print axioms same_channel_differs_in_eligibility
#print axioms same_eligibility_differs_in_channel
#print axioms selection_and_channel_are_orthogonal
#print axioms at_the_targets_count_is_eligible
#print axioms any_three_can_be_coactive
#print axioms the_question_is_the_channels
#print axioms one_phase_in_three
#print axioms closure_rotates
#print axioms rotation_period
#print axioms one_is_never_enough
#print axioms coactive_segment_triple_generates_nothing
#print axioms the_segment_triple_is_coactive
#print axioms leaving_the_stratum_generates
#print axioms readModulation_is_a_unit
#print axioms the_target_reads_one_channel
#print axioms the_triple_is_not_recoverable
#print axioms the_selection_and_the_channel

end RET.Neuro.TheSelectionAndTheChannel
