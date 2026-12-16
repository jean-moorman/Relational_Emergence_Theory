/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.SameSegmentIsTheArborsRung — locality at the arbor is co-locality at the granular
  coupling's own rung; it is strictly finer than co-activity, it shares every reading below itself,
  and like co-activity it places no constraint on the channels

## The rung

`LevelAnchoringIsForced` proves the anchoring unique: `granularIndex (anchor c) = rank c` determines
`anchor` outright, and `anchor Coupling.granular = Level.arbor` with `rank Coupling.granular = 2`.
So the arbor's rung is the granular coupling's own position in the forced passage
(`CanonicalCouplingOrder.unique_linearization`), and locality "at the arbor" means co-locality at
that rung and at no other — `arborRung_is_the_anchored_index` states it as the composition.

`GranularLevels` defines co-locality at index `k` of its digit ladder as agreement modulo `b^{k+1}`,
which at index `2` is `27` at the modulus `b = base`.

## Locality is strictly finer than co-activity, not independent of it

The two predicates in play are not a conjunction of independent conditions:

  > **`sameSegment_implies_radiallyClear`** — same-segment implies co-active, by
  > `finer_implies_coarser` twice down to `eligibleAt_zero_iff`, which identifies index `0` of the digit
  > ladder with `DrivenUnit.ClearAt b`;
  > **`coactive_does_not_imply_sameSegment`** — and not conversely, witnessed at a difference of
  > exactly one closure-triple.

So "co-active **and** neighbouring" is redundant in one direction: neighbouring is the stronger
statement. The three rungs `0, 1, 2` — the unit's own condition, the synaptic, the arbor's — are
nested, and `sameSegment_shares_every_reading` says a same-segment pair agrees at *every* rung below
the arbor's, not merely at the arbor's own.

## And it is still orthogonal to the channel

Locality lives in the radial register exactly as co-activity does, so the orthogonality of
`TheSelectionAndTheChannel` survives the refinement: `neighbouring_ignores_the_modulation` is `rfl`,
and `any_three_can_be_neighbouring` places three arbitrary modulations in one segment. Tightening
the radial condition from index `0` to index `2` of the digit ladder therefore constrains the channel combination no more
than co-activity did — **the whole radial ladder is orthogonal to the channels, at every rung.**

Hence the activation condition factors, with neither half constraining the other:

  > radial — the afferents share the arbor's rung · isometric — their delivered channels are
  > non-collinear

and the segment-stratum consequence survives the refinement unchanged
(`neighbouring_segment_triple_generates_nothing`).

## Honest scope

F (0-sorry, no `native_decide`, this module): that the arbor's rung is the granular coupling's rank
under the unique anchoring; that co-locality there is agreement modulo `27`; that same-segment
implies co-active and not conversely; that a same-segment pair agrees at every rung below the
arbor's; the arbor's class count and its tick and period; that locality ignores the modulation and
that any three modulations can share a segment; and that a neighbouring triple drawn from the
order-4 stratum generates nothing while leaving the stratum is not barred.

IDENTIFIED (named): that co-locality at the granular coupling's rung is what "within one branch
segment" means. The rung is derived and the predicate is `GranularLevels`' own; the domain word is
an attachment, and no theorem below uses it.

Carried unchanged from `TheSelectionAndTheChannel`: that an `Afferent` is what a synapse delivers is
**not** claimed, and no `Pair → HQ` is built.

No domain term occurs in any statement.

**The modulus.** Statements here are at the modulus `base` (or its powers), the per-rung count of
non-reinforcing cells. Among moduli that count closures, the carry whose firing on the rungs is derived
is the one-rung carry (`TheCarryBetweenLevelsHasModulusOneRung.derivedOnRungs_carryFires_iff`).
-/

import RET.Neuro.TheSelectionAndTheChannel
import RET.Neuro.LevelAnchoringIsForced
import RET.Convergence.CarryIsLocalizationAndExtension
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.SameSegmentIsTheArborsRung

open RET.Neuro.BinaryTetrahedralUnits (HQ units)
open RET.Convergence.CanonicalCouplingOrder (Coupling rank)
open RET.Neuro.LevelAnchoringIsForced (Level granularIndex anchor anchor_matches_the_ladder)
open RET.Neuro.GranularLevels
  (EligibleAt digitAt eligibleAt_zero_iff finer_implies_coarser coarser_does_not_imply_finer
   digitAt_period digitAt_ticks)
open RET.Neuro.DrivenUnit (ClearAt)
open RET.Neuro.ChannelLevelAggregatesToOneModulation (fourFold)
open RET.Neuro.ChannelOfAModulation (channelOf)
open RET.Neuro.TheSelectionAndTheChannel
  (Afferent Eligible Coactive deliveredChannel coactive_segment_triple_generates_nothing
   leaving_the_stratum_generates)
open RET.Neuro.GenerationIsNonCollinearity (Generates)

/-! ## §1 — the rung, from the anchoring -/

/-- The **arbor's rung**: the granular coupling's own position in the forced passage. Not a numeral
chosen here — `rank` is pinned by `unique_linearization` and the anchoring by `unique_anchoring`. -/
def arborRung : ℕ := rank Coupling.granular

/-- **F — it is two.** -/
theorem arborRung_eq_two : arborRung = 2 := rfl

/-- **F — and it is the anchored index.** The granular coupling anchors at the arbor, and the
arbor's granular index is that coupling's rank: the rung is the anchoring's output. -/
theorem arborRung_is_the_anchored_index :
    anchor Coupling.granular = Level.arbor ∧
    granularIndex (anchor Coupling.granular) = arborRung :=
  ⟨rfl, anchor_matches_the_ladder Coupling.granular⟩

/-- **Same-segment locality**: co-locality at the arbor's own rung. -/
def SameSegment (a c : ℤ) : Prop := EligibleAt arborRung a c

/-- **F — co-locality at the arbor's rung is agreement modulo `27`.** The modulus is the trinary's
cardinality raised to one past the rung; nothing here writes a numeral into the definition. -/
theorem sameSegment_iff (a c : ℤ) : SameSegment a c ↔ (27 : ℤ) ∣ (a - c) := by
  show RET.Neuro.GranularLevels.b ^ (arborRung + 1) ∣ (a - c) ↔ _
  rw [RET.Neuro.GranularLevels.b_eq, arborRung_eq_two]
  norm_num

/-! ## §2 — locality is strictly finer than co-activity -/

/-- **F — SAME-SEGMENT IMPLIES CO-ACTIVE.** Down the nested rungs by `finer_implies_coarser`, and
index `0` of the digit ladder is `DrivenUnit.ClearAt b` by `eligibleAt_zero_iff`. So the two predicates are
not independent conditions to be conjoined — the finer one entails the coarser. -/
theorem sameSegment_implies_radiallyClear (a c : ℤ) (h : SameSegment a c) : ClearAt ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) a c := by
  have h1 : EligibleAt 1 a c := finer_implies_coarser 1 a c h
  have h0 : EligibleAt 0 a c := finer_implies_coarser 0 a c h1
  exact (eligibleAt_zero_iff a c).mp h0

/-- **F — and not conversely.** A difference of exactly one closure-triple is co-active and not
same-segment, so the refinement is genuine. -/
theorem coactive_does_not_imply_sameSegment :
    ∃ a c : ℤ, ClearAt ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) a c ∧ ¬ SameSegment a c := by
  refine ⟨3, 0, ?_, ?_⟩
  · show ((3 : ℤ) - 0) % ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) = 0
    rw [RET.Neuro.DrivenUnit.base_int]; decide
  · rw [sameSegment_iff]
    decide

/-- **F (re-exported) — and the ladder is strict at every rung**, not only at the arbor's. -/
theorem every_rung_is_a_refinement (k : ℕ) :
    ∃ a c : ℤ, EligibleAt k a c ∧ ¬ EligibleAt (k + 1) a c :=
  coarser_does_not_imply_finer k

/-! ## §3 — a same-segment pair agrees at every rung below the arbor's -/

/-- **F — same-segment agreement is agreement all the way down.** If two counts differ by a multiple
of the arbor's modulus then their readings coincide at *every* rung `j ≤ arborRung` — the ionic, the
synaptic and the arbor's alike. Locality at a rung is not a fact about that rung alone. -/
theorem sameSegment_shares_every_reading (j : ℕ) (hj : j ≤ arborRung) (x t : ℤ)
    (h : RET.Neuro.GranularLevels.b ^ (arborRung + 1) ∣ t) :
    digitAt j (x + t) = digitAt j x :=
  RET.Convergence.CarryIsLocalizationAndExtension.eligible_shares_every_digit arborRung j hj x t h

/-! ## §4 — the arbor's own specificity and timescale -/

/-- **F (re-exported) — the class count at the arbor's rung.** The granular coupling's level carries
`b^{rank+1}` classes, matching the shipped resolution ladder. -/
theorem arbor_class_count :
    RET.Neuro.GranularLevels.b ^ (rank Coupling.granular + 1) =
      ((RET.Neuro.FractalRecursionIsForcedByTheCollapse.resolution
        (rank Coupling.granular + 1) : ℕ) : ℤ) :=
  RET.Neuro.LevelAnchoringIsForced.classes_at_a_couplings_level Coupling.granular

/-- **F (re-exported) — the arbor's reading ticks once per `b^{rung}` closures.** -/
theorem arbor_ticks (x : ℤ) :
    digitAt arborRung (x + RET.Neuro.GranularLevels.b ^ arborRung) ≠ digitAt arborRung x :=
  digitAt_ticks arborRung x

/-- **F (re-exported) — and returns after `b^{rung+1}`**, which is the same modulus locality uses.
The segment's extent and the segment's period are one number. -/
theorem arbor_period (x : ℤ) :
    digitAt arborRung (x + RET.Neuro.GranularLevels.b ^ (arborRung + 1)) = digitAt arborRung x :=
  digitAt_period arborRung x

/-! ## §5 — locality at the afferent, and its orthogonality to the channel -/

/-- An afferent is **in the segment** of a target when their counts are co-local at the arbor's
rung. -/
def InSegment (c : ℤ) (x : Afferent) : Prop := SameSegment x.count c

/-- A list of afferents is **neighbouring** at a target when every one of them is in its segment. -/
def Neighbouring (c : ℤ) (xs : List Afferent) : Prop := ∀ x ∈ xs, InSegment c x

/-- **F — neighbouring implies co-active.** The finer radial condition entails the gate's own. -/
theorem neighbouring_implies_coactive (c : ℤ) (xs : List Afferent)
    (h : Neighbouring c xs) : Coactive c xs :=
  fun x hx => sameSegment_implies_radiallyClear x.count c (h x hx)

/-- **F — LOCALITY IGNORES THE MODULATION**, exactly as eligibility did. Refining the radial
condition does not let it see the isometric register. -/
theorem neighbouring_ignores_the_modulation (m m' : HQ) (n c : ℤ) :
    InSegment c ⟨m, n⟩ ↔ InSegment c ⟨m', n⟩ := Iff.rfl

/-- **F — an afferent at the target's own count is in its segment.** -/
theorem at_the_targets_count_is_in_segment (m : HQ) (c : ℤ) : InSegment c ⟨m, c⟩ := by
  show SameSegment c c
  rw [sameSegment_iff]
  simp

/-- **F — ANY THREE MODULATIONS CAN SHARE A SEGMENT.** So tightening the radial condition from the
gate's rung to the arbor's constrains the channel combination no more than co-activity did: the
whole radial ladder is orthogonal to the channels. -/
theorem any_three_can_be_neighbouring (m₁ m₂ m₃ : HQ) (c : ℤ) :
    Neighbouring c [⟨m₁, c⟩, ⟨m₂, c⟩, ⟨m₃, c⟩] := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> exact at_the_targets_count_is_in_segment _ c

/-- **F — and such a triple is co-active too**, by the entailment rather than by a second
construction. -/
theorem the_neighbouring_triple_is_coactive (m₁ m₂ m₃ : HQ) (c : ℤ) :
    Coactive c [⟨m₁, c⟩, ⟨m₂, c⟩, ⟨m₃, c⟩] :=
  neighbouring_implies_coactive c _ (any_three_can_be_neighbouring m₁ m₂ m₃ c)

/-! ## §6 — the consequence survives the refinement -/

/-- **F — A NEIGHBOURING TRIPLE DRAWN FROM THE SEGMENT STRATUM GENERATES NOTHING.** Their channels
lie on the pairing line whatever their counts, so refining co-activity to same-segment changes the
verdict not at all — which is the orthogonality, stated where it matters. -/
theorem neighbouring_segment_triple_generates_nothing
    (c : ℤ) (x y z : Afferent)
    (hn : Neighbouring c [x, y, z])
    (hx : x.modulation ∈ fourFold) (hy : y.modulation ∈ fourFold) (hz : z.modulation ∈ fourFold)
    (i j k : Fin 7)
    (hi : deliveredChannel x = some i) (hj : deliveredChannel y = some j)
    (hk : deliveredChannel z = some k)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ¬ Generates i j k :=
  coactive_segment_triple_generates_nothing c x y z hx hy hz i j k hi hj hk hij hjk hik

/-- **F (re-exported) — while leaving the stratum is not barred**, at this rung either. -/
theorem leaving_the_stratum_still_generates : Generates 0 1 3 := leaving_the_stratum_generates

/-- **F (assembled) — THE ACTIVATION CONDITION FACTORS.** The radial half — the afferents share the
arbor's rung — and the isometric half — their delivered channels — do not constrain each other:
locality ignores the modulation, any three modulations can share a segment, and the stratum verdict
is unchanged by the refinement. -/
theorem the_condition_factors (m₁ m₂ m₃ : HQ) (c : ℤ) :
    (∀ (m m' : HQ) (n : ℤ), InSegment c ⟨m, n⟩ ↔ InSegment c ⟨m', n⟩) ∧
    Neighbouring c [⟨m₁, c⟩, ⟨m₂, c⟩, ⟨m₃, c⟩] ∧
    Coactive c [⟨m₁, c⟩, ⟨m₂, c⟩, ⟨m₃, c⟩] ∧
    (deliveredChannel ⟨m₁, c⟩ = channelOf m₁) :=
  ⟨fun m m' n => neighbouring_ignores_the_modulation m m' n c,
   any_three_can_be_neighbouring m₁ m₂ m₃ c,
   the_neighbouring_triple_is_coactive m₁ m₂ m₃ c, rfl⟩

/-! ## §7 — capstone -/

/-- **F (capstone) — same-segment locality is co-locality at the arbor's rung.**

(i) The rung is the granular coupling's own position in the forced passage, under the unique
anchoring — not a level picked for the purpose.
(ii) Co-locality there is agreement modulo `27`: the trinary's cardinality one past the rung.
(iii) Same-segment implies co-active and not conversely, so the two are nested rather than
independent; and a same-segment pair agrees at every rung below the arbor's, not merely at its own.
(iv) The arbor's reading ticks once per `b^{rung}` closures and returns after `b^{rung+1}` — the
segment's extent and its period are one number.
(v) Locality ignores the modulation and any three modulations can share a segment, so the radial
ladder is orthogonal to the channels at the finer rung exactly as at the gate's.
(vi) Hence the stratum verdict is unchanged: a neighbouring triple drawn from the order-4 stratum
generates nothing, and leaving the stratum is not barred. -/
theorem same_segment_is_the_arbors_rung :
    (anchor Coupling.granular = Level.arbor ∧
      granularIndex (anchor Coupling.granular) = arborRung) ∧
    (∀ a c : ℤ, SameSegment a c ↔ (27 : ℤ) ∣ (a - c)) ∧
    (∀ a c : ℤ, SameSegment a c → ClearAt ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) a c) ∧
    (∃ a c : ℤ, ClearAt ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) a c ∧ ¬ SameSegment a c) ∧
    (∀ j : ℕ, j ≤ arborRung → ∀ x t : ℤ,
      RET.Neuro.GranularLevels.b ^ (arborRung + 1) ∣ t → digitAt j (x + t) = digitAt j x) ∧
    (∀ x : ℤ, digitAt arborRung (x + RET.Neuro.GranularLevels.b ^ arborRung) ≠
      digitAt arborRung x) ∧
    (∀ x : ℤ, digitAt arborRung (x + RET.Neuro.GranularLevels.b ^ (arborRung + 1)) =
      digitAt arborRung x) ∧
    (∀ (m m' : HQ) (n c : ℤ), InSegment c ⟨m, n⟩ ↔ InSegment c ⟨m', n⟩) ∧
    (∀ (m₁ m₂ m₃ : HQ) (c : ℤ), Neighbouring c [⟨m₁, c⟩, ⟨m₂, c⟩, ⟨m₃, c⟩]) ∧
    (∀ (c : ℤ) (xs : List Afferent), Neighbouring c xs → Coactive c xs) ∧
    Generates 0 1 3 :=
  ⟨arborRung_is_the_anchored_index, sameSegment_iff, sameSegment_implies_radiallyClear,
   coactive_does_not_imply_sameSegment,
   fun j hj x t h => sameSegment_shares_every_reading j hj x t h,
   arbor_ticks, arbor_period,
   fun m m' n c => neighbouring_ignores_the_modulation m m' n c,
   any_three_can_be_neighbouring, neighbouring_implies_coactive,
   leaving_the_stratum_still_generates⟩

/-! ## Axiom footprint -/

#print axioms arborRung_eq_two
#print axioms arborRung_is_the_anchored_index
#print axioms sameSegment_iff
#print axioms sameSegment_implies_radiallyClear
#print axioms coactive_does_not_imply_sameSegment
#print axioms every_rung_is_a_refinement
#print axioms sameSegment_shares_every_reading
#print axioms arbor_class_count
#print axioms arbor_ticks
#print axioms arbor_period
#print axioms neighbouring_implies_coactive
#print axioms neighbouring_ignores_the_modulation
#print axioms at_the_targets_count_is_in_segment
#print axioms any_three_can_be_neighbouring
#print axioms the_neighbouring_triple_is_coactive
#print axioms neighbouring_segment_triple_generates_nothing
#print axioms the_condition_factors
#print axioms same_segment_is_the_arbors_rung

end RET.Neuro.SameSegmentIsTheArborsRung
