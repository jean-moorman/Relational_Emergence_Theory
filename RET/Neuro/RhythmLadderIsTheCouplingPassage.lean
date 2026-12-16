/-
Copyright (c) 2026 RET program. GPL-3.0.

# RhythmLadderIsTheCouplingPassage — the level periods are a RATIO spectrum with exactly seven rungs
  standing in ratio exactly the modulus, the orientation refinement is coprime to every one of them,
  and the two realign at twice each rung — the neuroscience instance of
  `HarmonicResonanceIsTheReturn`

## ⚠ AUDIT 2026-10-01 — base-3 carry between levels, awaiting re-founding

The native carry has modulus **one rung**: each completed passage carries exactly one rung and
rebases (`TheLegsForceTheDoubling.completion_carries_and_rebases`). Within a rung and across rungs are
that carry's two outputs, and the `3` is the per-rung count of non-reinforcing cells, not a modulus
between rungs (`TheThreeLivesWithinTheRung`). The coupling passage's order is a forcing order, not a
timescale ladder. Declarations here that use `base` (or its powers) as a carry modulus, level ratio,
tick, period, resolution or eligibility modulus between levels are not derived and await re-founding
on the native carry and the within-rung positions; inventory and import order in
`drafts/2026-10-01_base3-carry-audit/INVENTORY.md`.

In this module: `tickOf` / `periodOf` read the coupling passage's `rank` as a timescale ladder at ratio `base`; affected are the ratio spectrum, the span `729`, `the_ladder_is_bounded`, and the realignment at `2·base^k` as a statement about rungs. `orientation_coprime_base` and the general commensurability law it instantiates are arithmetic and unaffected.

## What this instantiates

`HarmonicResonanceIsTheReturn` states resonance generally: the return closing, selectivity as a
lattice condition with nothing between, and coprime moduli closing jointly on the product lattice.
This module runs that on the shipped seven-level ladder and reads off what is forced about a spectrum
of periods.

Three shipped facts do all the work, and none is chosen here:

* **The ladder has exactly seven rungs, and the anchoring is unique.**
  `LevelAnchoringIsForced.unique_anchoring` — any assignment of couplings to levels whose granular
  index is the coupling's rank **is** `anchor`; and `anchor` is a bijection. So the rung count is the
  coupling count, and today's `CanonicalCouplingOrder` work is what bounds this ladder: seven
  positions in the passage, seven rungs, terminating at both ends.
* **A rung's period is its rank, exponentiated.** `a_coupling_ticks_at_its_own_rank` /
  `a_coupling_has_period_one_rung_up`: the level a coupling anchors at changes once per `base^rank`
  closures and repeats every `base^{rank+1}`.
* **The modulus is derived, not written down.** `base = 3` arrives three independent ways in
  `WeldIsCarryNotErasure` — the odd prime dividing `|units| = 24`, the unique odd prime element
  order, and the trinary's own cardinality.

## What is proved here

* **`adjacent_period_ratio`** and **`adjacent_tick_ratio`** — consecutive rungs stand in ratio
  **exactly the modulus**, on both conventions. That the two conventions agree is the point of
  stating both: a ratio spectrum does not depend on whether one measures a rung by when it changes
  or by when it repeats. Only the calibration moves.
* **`ratio_is_calibration_independent`** — and the ratios survive any common rescaling. With Move 4
  forbidding an absolute duration (`TheConversionIsThePitch.interval_is_scale_free`), **the ratio
  spectrum is the whole of the prediction**; a frequency list is a ratio spectrum plus one
  calibration, and the calibration is not derived here or anywhere in this module.
* **`the_ladder_is_bounded`** — exactly seven rungs, because exactly seven couplings. The ladder is
  finite and terminates at both ends; it is not an unbounded harmonic series.
* **`orientation_is_coprime_to_every_rung`** — the orientation refinement's modulus `2` is coprime to
  `base^k` for **every** `k`, so it is never absorbed into the ladder at any rung. The two
  refinements stay independent all the way up.
* **`realignment_at_a_rung`** — hence rung `k` and the orientation close jointly exactly on the
  `2·base^k` lattice, by the general commensurability law. At `k = 1` this is the shipped
  `ThreeModuliOneLattice.both_closed_iff_six`, recovered rather than restated.

## The distinguishing content

A uniform-ratio account and a `φ`-spaced account both predict one number repeated. This predicts
**the modulus, exactly, at every rung**, from a ladder whose length is fixed by the coupling passage
— and it predicts **positive realignment** at `2·base^k` rather than the never-synchronising
behaviour a `φ`-spacing implies, because `2` and `base` are coprime and their joint lattice is the
product. Both are statements about ratios and both are checkable without a calibration.

## Honest scope

F (0-sorry, no `native_decide`, this module): the period and tick of a rung as functions of its rank;
that consecutive rungs stand in ratio exactly the modulus on both conventions; the span across the
ladder; calibration-independence of the ratios; the seven-rung bound and its source; coprimality of
the orientation refinement with every rung; the joint-closure lattice at each rung; and the `k = 1`
specialisation agreeing with the shipped instance.

**IDENTIFIED — two, and both are named rather than absorbed.**

1. *Inherited.* Which of the seven levels is the finest is `LevelAnchoringIsForced.granularIndex`,
   and that module states plainly that this naming is its one piece of biological content. Everything
   here is computed from it and from `rank`; nothing new is added, but nothing removes it either.
2. *New here, and the load-bearing one — **DISCHARGED 2026-09-03**, see below.* That this ladder of
   level periods is the observable rhythm spectrum.

   **Discharge.** `BandPeriodsHaveNoExternalSource` derives it rather than assuming it, on the
   **return** leg. Generation is the return — uniquely the terminal cascade, existing exactly when
   the relation returns (`OnlyTheCascadeGenerates`) — and the collapse and the section act oppositely
   on the two registers (`integration = gcc ∘ granular` is the radial presentation of the return
   collapse, derived in every return realization,
   `TheReturnIsRealizedOnTheCover.the_radial_presentation_in_every_return_realization`, not a clause
   of the coupling quotient): the section conserves everything, while the collapse
   **annihilates the radial** (multiplier `0` on the displacement) and **preserves the isometric**.
   The count survives every weld; the magnitude does not. **So a period is a count** — not because
   the radial register is absent, but because a magnitude does not survive the operation that
   generates. That count moves by exactly one deck generator per return, hence lies on the closure
   lattice, whose two moduli are forced upstream of the modulation group (`2` is Move 5's binary via
   `ℤˣ`; `3` is the trinary's cardinality), giving `only_two_and_three_are_prime_periods`: **no
   period, and no ratio of periods, carries a prime factor other than 2 or 3.**

   *An earlier wording of this paragraph founded the discharge on the **forward** deck step, after
   `GeneratedContentIsOnTheWeld`. That is the non-generative leg — a translation by `pitch·i`, an
   isometry, and not the return. The corrected foundation is
   stronger, not weaker: the return does not merely fail to move the radial, it annihilates it, and
   that asymmetry is why a period is a count at all.*

   This entry is kept rather than deleted so the discharge is visible at the place the claim was
   made — a reader arriving here must not re-derive the identification from a note that has been
   closed elsewhere, which is precisely how three stale scope notes gated a programme earlier the
   same week.

**NOT claimed — and this is the open the previous session's programme rested on without noticing.**
That each rung carries its **own** copy of the orientation `×2`. If it did, the period set would be
`{base^k, 2·base^k}` and the ratio ladder would alternate; what is shipped is one orientation
refinement of the one closure count, coprime to every rung, and that is all this module uses.
`ClosureCycleIsForcedAtEveryLevel` establishes the two-register typing at all seven levels, and its
§7 supplies no level's half-turns.

*The reason this paragraph gave for the block was false, and was false when written.* It read: *"so
`RegisterTypedCycle` is instantiated nowhere. Until it is, the alternating ladder is not available."*
`L2CycleIsDoubleRegister.L2cycle` had shipped eleven days earlier, and `presentationCycle` and
`cellCycle` construct instances too, while `L4CycleIsThePresentationGroup` supplies `flexOf`/`dualOf`
and reaches the cycle through `cycle_is_unique`. (`TheCycleInstantiatedAtTheInnerLevels` constructs
none: it supplies one *generic* rung structure on `ℤ × ℤ`.) A `§7` scope note was read as a fact
about the tree — the trap of quoting a module's self-description forward.

**The open itself stands, and it is a different question.** What is not claimed is that each rung
carries its **own** copy of the orientation `×2`. Instantiating the cycle at a level does not settle
that: the shipped instances carry one orientation refinement of the one closure count, coprime to
every rung, which is all this module uses. Whether any level's instance forces a per-rung `×2` is
unexamined here — so the alternating ladder is still not asserted, on that ground and not on the
withdrawn one.

NOT claimed: any rate, any absolute period, any band centre, or agreement with any measured
spectrum. No measurement is referenced.
-/

import RET.Convergence.HarmonicResonanceIsTheReturn
import RET.Neuro.LevelAnchoringIsForced
import RET.Neuro.TheConversionIsThePitch
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.RhythmLadderIsTheCouplingPassage

open RET.Convergence.CanonicalCouplingOrder (Coupling rank rank_injective)
open RET.Neuro.LevelAnchoringIsForced
  (Level anchor granularIndex anchor_matches_the_ladder unique_anchoring anchor_bijective
   the_poles a_coupling_ticks_at_its_own_rank a_coupling_has_period_one_rung_up
   the_span_is_three_to_the_six)
open RET.Neuro.WeldIsCarryNotErasure (base base_eq_three)
open RET.Convergence.HarmonicResonanceIsTheReturn (Closed joint_closure_of_coprime)

/-! ## §1 — a rung's tick and period, from its rank -/

/-- The **tick** of a coupling's rung, in closures: how often the level's own digit changes. -/
def tickOf (c : Coupling) : ℕ := base ^ (rank c)

/-- The **period** of a coupling's rung, in closures: how often that digit repeats. -/
def periodOf (c : Coupling) : ℕ := base ^ (rank c + 1)

theorem base_pos : 0 < base := by rw [base_eq_three]; norm_num

theorem tickOf_pos (c : Coupling) : 0 < tickOf c := pow_pos base_pos _

theorem periodOf_pos (c : Coupling) : 0 < periodOf c := pow_pos base_pos _

/-- **F (re-exported) — the tick is the rung's own, from `GranularLevels`.** The level a coupling
anchors at genuinely changes after `base^rank` closures; this is not a definition imposed here. -/
theorem the_tick_is_the_rungs_own (c : Coupling) (x : ℤ) :
    RET.Neuro.GranularLevels.digitAt (rank c)
        (x + RET.Neuro.GranularLevels.b ^ (rank c))
      ≠ RET.Neuro.GranularLevels.digitAt (rank c) x :=
  a_coupling_ticks_at_its_own_rank c x

/-- **F (re-exported) — and the period likewise.** -/
theorem the_period_is_the_rungs_own (c : Coupling) (x : ℤ) :
    RET.Neuro.GranularLevels.digitAt (rank c)
        (x + RET.Neuro.GranularLevels.b ^ (rank c + 1))
      = RET.Neuro.GranularLevels.digitAt (rank c) x :=
  a_coupling_has_period_one_rung_up c x

/-! ## §2 — consecutive rungs stand in ratio exactly the modulus -/

/-- **F — THE PERIOD RATIO IS THE MODULUS.** A rung one position further along the passage has period
exactly `base` times the one below. -/
theorem adjacent_period_ratio {c d : Coupling} (h : rank d = rank c + 1) :
    periodOf d = base * periodOf c := by
  unfold periodOf
  rw [h]
  ring

/-- **F — and so is the tick ratio.** Stating both is the point: a ratio spectrum cannot depend on
whether a rung is measured by when it changes or by when it repeats, and it does not. Only the
calibration moves between the two conventions. -/
theorem adjacent_tick_ratio {c d : Coupling} (h : rank d = rank c + 1) :
    tickOf d = base * tickOf c := by
  unfold tickOf
  rw [h]
  ring

/-- **F — the two conventions differ by one common factor**, which is exactly why they give the same
ratios. -/
theorem period_is_base_times_tick (c : Coupling) : periodOf c = base * tickOf c := by
  unfold periodOf tickOf
  ring

/-- **F — the ratio, as a real number, is the modulus.** -/
theorem adjacent_ratio_is_the_modulus {c d : Coupling} (h : rank d = rank c + 1) :
    (periodOf d : ℝ) / (periodOf c : ℝ) = (base : ℝ) := by
  have hc : (periodOf c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (periodOf_pos c).ne'
  rw [adjacent_period_ratio h]
  push_cast
  field_simp

/-- **F — and the modulus is three, derived rather than written down.** -/
theorem the_modulus_is_three : base = 3 := base_eq_three

/-- **F — the span across the whole ladder is `base⁶`.** The bedrock coupling's rung against the
terminal cascade's. -/
theorem the_span (c d : Coupling) (hc : rank c = 0) (hd : rank d = 6) :
    periodOf d = base ^ 6 * periodOf c := by
  unfold periodOf
  rw [hc, hd]
  ring

/-- **F (re-exported) — and numerically that span is `729`.** -/
theorem the_span_is_729 : (3 : ℕ) ^ rank Coupling.integration = 729 :=
  the_span_is_three_to_the_six

/-! ## §3 — only ratios are observable -/

/-- **F (re-exported) — a ratio survives a common rescaling and a difference does not.** This is the
formal content of there being no absolute unit. -/
theorem interval_is_scale_free (s a b : ℝ) (hs : s ≠ 0) (hb : b ≠ 0) :
    (s * a) / (s * b) = a / b :=
  RET.Neuro.TheConversionIsThePitch.interval_is_scale_free s a b hs hb

/-- **F — SO THE LADDER'S CONTENT IS ITS RATIO SPECTRUM.** Rescaling every rung by a common factor —
which is what choosing a unit does — leaves every ratio unchanged. A frequency list is this spectrum
plus one calibration, and the calibration is not derived here. -/
theorem ratio_is_calibration_independent (s : ℝ) (hs : s ≠ 0) (c d : Coupling) :
    (s * (periodOf d : ℝ)) / (s * (periodOf c : ℝ)) = (periodOf d : ℝ) / (periodOf c : ℝ) :=
  interval_is_scale_free s _ _ hs (Nat.cast_ne_zero.mpr (periodOf_pos c).ne')

/-- **F (assembled) — the ratio spectrum, and its invariance.** Consecutive rungs stand in ratio
exactly the modulus, on either convention, and that ratio is unchanged by any choice of unit. -/
theorem the_ratio_spectrum {c d : Coupling} (h : rank d = rank c + 1) (s : ℝ) (hs : s ≠ 0) :
    (periodOf d : ℝ) / (periodOf c : ℝ) = (base : ℝ) ∧
    (s * (periodOf d : ℝ)) / (s * (periodOf c : ℝ)) = (base : ℝ) := by
  refine ⟨adjacent_ratio_is_the_modulus h, ?_⟩
  rw [ratio_is_calibration_independent s hs c d]
  exact adjacent_ratio_is_the_modulus h

/-! ## §4 — the ladder is BOUNDED: seven rungs, because seven couplings -/

/-- **F — exactly seven rungs.** -/
theorem seven_couplings : Fintype.card Coupling = 7 := by decide

/-- **F (re-exported) — and the rungs are the couplings, bijectively and uniquely.** The anchoring is
not one assignment among several: any assignment agreeing with the ladder **is** it. -/
theorem the_rungs_are_the_couplings :
    Function.Bijective anchor ∧
    (∀ a : Coupling → Level, (∀ c, granularIndex (a c) = rank c) → a = anchor) :=
  ⟨anchor_bijective, unique_anchoring⟩

/-- **F (assembled) — THE LADDER IS BOUNDED, and the bound is the passage's length.** Seven rungs
terminating at both ends, with the bedrock coupling at one end and the terminal cascade at the other.
This is not an unbounded harmonic series: what bounds it is that the coupling passage has exactly
seven positions. -/
theorem the_ladder_is_bounded :
    Fintype.card Coupling = 7 ∧
    Function.Bijective anchor ∧
    (anchor Coupling.irc = Level.ionic ∧ anchor Coupling.integration = Level.sensoryMotor) ∧
    (∀ c : Coupling, rank c < 7) :=
  ⟨seven_couplings, anchor_bijective, the_poles,
   RET.Convergence.CanonicalCouplingOrder.rank_lt_seven⟩

/-! ## §5 — the orientation refinement is coprime to EVERY rung -/

/-- **F — the orientation's modulus is coprime to the ladder's.** -/
theorem orientation_coprime_base : Nat.Coprime 2 base := by
  rw [base_eq_three]; decide

/-- **F — AND TO EVERY RUNG OF THE LADDER.** `2` is coprime to `base^k` for every `k`, so the
orientation refinement is never absorbed into the ladder at any height: the two refinements stay
independent all the way up, not merely at the base. -/
theorem orientation_is_coprime_to_every_rung (k : ℕ) : Nat.Coprime 2 (base ^ k) :=
  Nat.Coprime.pow_right k orientation_coprime_base

/-- **F — SO RUNG `k` AND THE ORIENTATION REALIGN EXACTLY AT `2·base^k`.** The general
commensurability law of `HarmonicResonanceIsTheReturn`, instantiated on the ladder: joint closure
happens on the product lattice and nowhere else. This is the positive prediction — the two do
re-phase, at a computable place. -/
theorem realignment_at_a_rung (k : ℕ) (x : ℝ) :
    (Closed ((2 : ℕ) : ℝ) x ∧ Closed (((base ^ k : ℕ)) : ℝ) x) ↔
      ∃ n : ℤ, x = (n : ℝ) * (((2 : ℕ) : ℝ) * (((base ^ k : ℕ)) : ℝ)) := by
  have hq : base ^ k ≠ 0 := (pow_pos base_pos k).ne'
  exact joint_closure_of_coprime (by norm_num) hq (orientation_is_coprime_to_every_rung k) x

/-- **F — at the first rung that is the shipped `6`.** The general law recovers
`ThreeModuliOneLattice.both_closed_iff_six` rather than restating it. -/
theorem realignment_at_the_first_rung (x : ℝ) :
    (Closed 2 x ∧ Closed 3 x) ↔ ∃ n : ℤ, x = (n : ℝ) * 6 :=
  RET.Convergence.HarmonicResonanceIsTheReturn.coprime_two_three_closes_at_six x

/-- **F (re-exported) — and the shipped instance itself, for comparison.** -/
theorem the_shipped_six (x : ℝ) :
    (RET.Neuro.ThreeModuliOneLattice.OrientationClosed x ∧
      RET.Neuro.ThreeModuliOneLattice.AspectClosed x) ↔ ∃ n : ℤ, x = (n : ℝ) * 6 :=
  RET.Neuro.ThreeModuliOneLattice.both_closed_iff_six x

/-! ## §6 — capstone -/

/-- **F (capstone) — the rhythm ladder is the coupling passage, as a ratio spectrum.**

(i) A rung's tick and period are its rank exponentiated, and both are the shipped `GranularLevels`
quantities rather than definitions imposed here.
(ii) Consecutive rungs stand in ratio **exactly the modulus** — on the tick convention and on the
period convention alike, which is why the spectrum is a spectrum of ratios and not of numbers.
(iii) Those ratios survive any common rescaling, so the ladder's whole content is its ratio spectrum;
a frequency list is that spectrum plus one calibration, and no calibration appears here.
(iv) The ladder is **bounded at seven rungs**, and what bounds it is the coupling passage's length —
the anchoring being unique, not selected.
(v) The orientation refinement is coprime to **every** rung, so the two never merge; and they realign
exactly on the `2·base^k` lattice, which at the first rung is the shipped `6`.

The observable-band identification is named in the honest scope and is not discharged here. -/
theorem rhythm_ladder_is_the_coupling_passage :
    (∀ c d : Coupling, rank d = rank c + 1 → periodOf d = base * periodOf c) ∧
    (∀ c d : Coupling, rank d = rank c + 1 → tickOf d = base * tickOf c) ∧
    (∀ c d : Coupling, rank d = rank c + 1 →
      (periodOf d : ℝ) / (periodOf c : ℝ) = (base : ℝ)) ∧
    base = 3 ∧
    (∀ (s : ℝ), s ≠ 0 → ∀ c d : Coupling,
      (s * (periodOf d : ℝ)) / (s * (periodOf c : ℝ)) = (periodOf d : ℝ) / (periodOf c : ℝ)) ∧
    (Fintype.card Coupling = 7 ∧ Function.Bijective anchor) ∧
    (∀ k : ℕ, Nat.Coprime 2 (base ^ k)) ∧
    (∀ (k : ℕ) (x : ℝ),
      (Closed ((2 : ℕ) : ℝ) x ∧ Closed (((base ^ k : ℕ)) : ℝ) x) ↔
        ∃ n : ℤ, x = (n : ℝ) * (((2 : ℕ) : ℝ) * (((base ^ k : ℕ)) : ℝ))) ∧
    ((3 : ℕ) ^ rank Coupling.integration = 729) :=
  ⟨fun _ _ h => adjacent_period_ratio h,
   fun _ _ h => adjacent_tick_ratio h,
   fun _ _ h => adjacent_ratio_is_the_modulus h,
   the_modulus_is_three,
   fun s hs c d => ratio_is_calibration_independent s hs c d,
   ⟨seven_couplings, anchor_bijective⟩,
   orientation_is_coprime_to_every_rung,
   realignment_at_a_rung,
   the_span_is_729⟩

/-! ## Axiom footprint -/

#print axioms tickOf_pos
#print axioms periodOf_pos
#print axioms the_tick_is_the_rungs_own
#print axioms the_period_is_the_rungs_own
#print axioms adjacent_period_ratio
#print axioms adjacent_tick_ratio
#print axioms period_is_base_times_tick
#print axioms adjacent_ratio_is_the_modulus
#print axioms the_modulus_is_three
#print axioms the_span
#print axioms the_span_is_729
#print axioms ratio_is_calibration_independent
#print axioms the_ratio_spectrum
#print axioms seven_couplings
#print axioms the_rungs_are_the_couplings
#print axioms the_ladder_is_bounded
#print axioms orientation_coprime_base
#print axioms orientation_is_coprime_to_every_rung
#print axioms realignment_at_a_rung
#print axioms realignment_at_the_first_rung
#print axioms rhythm_ladder_is_the_coupling_passage

end RET.Neuro.RhythmLadderIsTheCouplingPassage
