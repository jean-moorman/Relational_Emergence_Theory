/-
Copyright (c) 2026 RET program. GPL-3.0.

# LevelAnchoringIsForced — the granular ladder indexes the seven levels finest-first, the derived
  coupling order indexes the passage bedrock-first, and requiring the two to agree forces the
  anchoring uniquely: the bedrock coupling sits at the ionic level and the terminal cascade at the
  sensory-motor one

## ⚠ AUDIT 2026-10-01 — base-3 carry between levels, awaiting re-founding

The native carry has modulus **one rung**: each completed passage carries exactly one rung and
rebases (`TheLegsForceTheDoubling.completion_carries_and_rebases`). Within a rung and across rungs are
that carry's two outputs, and the `3` is the per-rung count of non-reinforcing cells, not a modulus
between rungs (`TheThreeLivesWithinTheRung`). The coupling passage's order is a forcing order, not a
timescale ladder. Declarations here that use `base` (or its powers) as a carry modulus, level ratio,
tick, period, resolution or eligibility modulus between levels are not derived and await re-founding
on the native carry and the within-rung positions; inventory and import order in
`drafts/2026-10-01_base3-carry-audit/INVENTORY.md`.

In this module: `unique_anchoring` assumes the agreement `granularIndex (a c) = rank c` as its hypothesis; couplings are not located at levels (every rung carries the whole passage), and `granularIndex` is a hand-written table. Affected: `anchor`, `granularIndex`, the anchoring theorems, §5's timescales (`a_coupling_ticks_at_its_own_rank`, `a_coupling_has_period_one_rung_up`, `the_span_is_three_to_the_six`), `classes_at_a_couplings_level`, and §6's legacy comparison.

## The two indexings that must agree

`GranularLevels` fixes what a level *is* and how the levels are ordered, with no biology in it:

  * level `0` is **the unit's own condition** (`eligibleAt_zero_iff` — it is `DrivenUnit`'s radial
    condition, unmodified), and it ticks on **every** closure (`level_zero_ticks_every_closure`);
  * level `k` resolves `k+1` digits, so its classes number `b^{k+1}` (`classes_at_level`, matching
    the shipped resolution ladder `3, 9, 27`) — **specificity sharpens downward**;
  * level `k`'s digit has period `b^{k+1}` and ticks once per `b^k` closures (`digitAt_period`,
    `digitAt_ticks`) — **each level up is `b = 3` times slower**.

So the ladder is indexed **finest and fastest first**, and the index is a distance from the unit's
own condition.

`CanonicalCouplingOrder.rank` indexes the passage **bedrock-first**, and it is forced
(`unique_linearization`): position `0` is the intrinsic recursive coupling, the bedrock at which
nothing has yet been carried.

Both indices measure distance from the bedrock. They are therefore one index, and requiring them to
agree is not an extra assumption — it is the statement that a level's granular depth and its
coupling's position in the passage are the same number.

## What that forces

`unique_anchoring`: **any** assignment of couplings to levels whose granular index is the coupling's
rank **is** `anchor`. There is no second consistent anchoring, so nothing is selected. And `anchor`
runs the ladder against the passage exactly:

  > `legacyDepth (anchor c) + rank c = 7` (`the_anchoring_is_the_inversion`)

with the shipped `L1 … L7` numbering of `ClosureCycleIsForcedAtEveryLevel` (L1 sensory-motor,
L7 ionic). Bedrock-first and finest-first are opposite readings of one ladder.

| position | coupling | level | granular index | tick period |
|---|---|---|---|---|
| I | IRC | **ionic** (L7) | 0 | every closure |
| II | GCC | synaptic (L6) | 1 | `3` |
| III | granular-ambient | arbor (L5) | 2 | `3²` |
| IV | phase | compartment (L4) | 3 | `3³` |
| V | internal | unit (L3) | 4 | `3⁴` |
| VI | cross-view | circuit (L2) | 5 | `3⁵` |
| VII | integration cascade | **sensory-motor** (L1) | 6 | `3⁶ = 729` |

`a_coupling_ticks_at_its_own_rank` states the middle of that: **a coupling's position in the passage
is the exponent of its own tick period.**

## The recorded correspondence, and exactly what moves

The standing correspondence (audit 2026-08-20) is `legacyAnchor`. Against the *assembled* tower
index it mapped the levels non-monotonically; against the derived `rank` it fails the ladder outright
(`legacy_fails_the_ladder`), and it fails at **exactly two couplings**:

  * the five interior pairings are unchanged (`the_five_interior_pairings_are_unchanged`) —
    GCC↔synaptic, granular↔arbor, phase↔compartment, internal↔unit, cross-view↔circuit;
  * and the two poles are **transposed** (`the_flip_is_a_transposition`): IRC moves from
    sensory-motor to ionic, integration from ionic to sensory-motor.

So the change is a single transposition of the two poles, and it is the one that makes the granular
ladder and the coupling order the same index.

## Honest scope

F (0-sorry, no `native_decide`, this module): the level type and its two indexings; the agreement of
`granularIndex ∘ anchor` with `rank`; the uniqueness of the anchoring under that agreement; the
inversion against the shipped L-numbering; the per-coupling tick and period, instantiated from
`GranularLevels` at the coupling's own rank; the `3`-fold adjacent ratio and the `3⁶` span; the five
unchanged interior pairings; and that the recorded correspondence fails the ladder at the two poles
and only there.

`granularIndex` names which of the seven levels is finest. That naming is the module's biological
content and it is stated once, in one definition, rather than distributed through the theorems —
everything else is computed from it and from `rank`.

**The modulus.** Statements here are at the modulus `base` (or its powers), the per-rung count of
non-reinforcing cells. Among moduli that count closures, the carry whose firing on the rungs is derived
is the one-rung carry (`TheCarryBetweenLevelsHasModulusOneRung.derivedOnRungs_carryFires_iff`).
-/

import RET.Convergence.CanonicalCouplingOrder
import RET.Neuro.GranularLevels
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.LevelAnchoringIsForced

open RET.Convergence.CanonicalCouplingOrder (Coupling rank rank_lt_seven rank_injective)
open RET.Neuro.GranularLevels
  (b b_eq digitAt digitAt_period digitAt_ticks classes_at_level level_zero_ticks_every_closure
   eligibleAt_zero_iff eligible_fraction_sparsens)

/-! ## §1 — the seven levels, and the ladder's own finest-first index -/

/-- The seven forced levels, named. -/
inductive Level
  | ionic | synaptic | arbor | compartment | unit | circuit | sensoryMotor
  deriving DecidableEq, Repr, Fintype

/-- The **granular index** of a level: its distance from the unit's own condition, which
`GranularLevels` fixes as level `0` — the finest and fastest. This is the module's one biological
statement: which of the seven named levels is the finest. -/
def granularIndex : Level → ℕ
  | .ionic => 0 | .synaptic => 1 | .arbor => 2 | .compartment => 3
  | .unit => 4 | .circuit => 5 | .sensoryMotor => 6

theorem granularIndex_injective : Function.Injective granularIndex := by
  intro x y h; cases x <;> cases y <;> simp_all [granularIndex]

theorem granularIndex_lt_seven (l : Level) : granularIndex l < 7 := by cases l <;> decide

/-- The shipped `L1 … L7` numbering of `ClosureCycleIsForcedAtEveryLevel`, which counts from the
sensory-motor end. -/
def legacyDepth : Level → ℕ
  | .sensoryMotor => 1 | .circuit => 2 | .unit => 3 | .compartment => 4
  | .arbor => 5 | .synaptic => 6 | .ionic => 7

/-- **F — the two numberings of the levels are opposite readings of one ladder.** -/
theorem legacyDepth_is_the_reverse (l : Level) : legacyDepth l + granularIndex l = 7 := by
  cases l <;> decide

/-! ## §2 — the ladder's arithmetic, from `GranularLevels` -/

/-- **F (re-exported) — level `0` of the digit ladder is `DrivenUnit.ClearAt` at the modulus `base`.** -/
theorem ladder_origin_is_the_units_own_condition (a bb : ℤ) :
    RET.Neuro.GranularLevels.EligibleAt 0 a bb ↔ RET.Neuro.DrivenUnit.ClearAt ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) a bb :=
  eligibleAt_zero_iff a bb

/-- **F (re-exported) — and it ticks on every closure**: the origin is the fastest level. -/
theorem ladder_origin_is_the_fastest (x : ℤ) : digitAt 0 (x + 1) ≠ digitAt 0 x :=
  level_zero_ticks_every_closure x

/-- **F (re-exported) — consecutive powers of the modulus `b` stand in ratio `b`.** -/
theorem adjacent_levels_ratio (k : ℕ) : b ^ (k + 2) = b * b ^ (k + 1) :=
  eligible_fraction_sparsens k

/-! ## §3 — the anchoring, and its uniqueness -/

/-- The **anchoring**: which level each coupling sits at. -/
def anchor : Coupling → Level
  | .irc => .ionic | .gcc => .synaptic | .granular => .arbor | .phase => .compartment
  | .internal => .unit | .crossView => .circuit | .integration => .sensoryMotor

/-- **F — the anchoring makes the two indices ONE index.** A coupling's granular depth is its
position in the passage: both count distance from the bedrock, and under `anchor` they agree at
every coupling. -/
theorem anchor_matches_the_ladder (c : Coupling) : granularIndex (anchor c) = rank c := by
  cases c <;> decide

/-- **F — THE ANCHORING IS FORCED.** Any assignment of couplings to levels whose granular index is
the coupling's rank **is** `anchor`. The agreement of the two indices leaves no freedom, so the
anchoring is not selected from a menu — it is the unique solution. -/
theorem unique_anchoring (a : Coupling → Level) (h : ∀ c, granularIndex (a c) = rank c) :
    a = anchor := by
  funext c
  refine granularIndex_injective ?_
  rw [h c, ← anchor_matches_the_ladder c]

/-- **F — and `anchor` is a bijection**: seven couplings onto seven levels, none doubled up. -/
theorem anchor_bijective : Function.Bijective anchor := by
  constructor
  · intro x y h
    exact rank_injective (by rw [← anchor_matches_the_ladder x, ← anchor_matches_the_ladder y, h])
  · intro l; cases l
    · exact ⟨.irc, rfl⟩
    · exact ⟨.gcc, rfl⟩
    · exact ⟨.granular, rfl⟩
    · exact ⟨.phase, rfl⟩
    · exact ⟨.internal, rfl⟩
    · exact ⟨.crossView, rfl⟩
    · exact ⟨.integration, rfl⟩

/-! ## §4 — the inversion, against the shipped L-numbering -/

/-- **F — THE LADDER RUNS AGAINST THE PASSAGE.** With the shipped `L1 … L7` numbering, a coupling's
L-number and its position sum to seven: building up from the bedrock is descending the ladder from
its finest rung. -/
theorem the_anchoring_is_the_inversion (c : Coupling) : legacyDepth (anchor c) + rank c = 7 := by
  cases c <;> decide

/-- **F — the two poles, named.** The bedrock coupling anchors at the ionic level and the terminal
cascade at the sensory-motor one. -/
theorem the_poles :
    anchor Coupling.irc = Level.ionic ∧ anchor Coupling.integration = Level.sensoryMotor := by
  exact ⟨rfl, rfl⟩

/-- **F — and the passage's own two ends are the ladder's.** The bedrock is `L7` and the terminal
cascade is `L1`. -/
theorem the_poles_are_the_ladder_ends :
    legacyDepth (anchor Coupling.irc) = 7 ∧
    legacyDepth (anchor Coupling.integration) = 1 := by
  exact ⟨rfl, rfl⟩

/-! ## §5 — the timescales: a coupling's position IS its tick exponent -/

/-- **F — A COUPLING TICKS AT ITS OWN RANK.** The level a coupling anchors at advances once per
`b^{rank}` closures. The passage's position and the level's timescale exponent are the same number,
so the ladder's `3`-fold slowing per rung is the passage's own step. -/
theorem a_coupling_ticks_at_its_own_rank (c : Coupling) (x : ℤ) :
    digitAt (rank c) (x + b ^ (rank c)) ≠ digitAt (rank c) x :=
  digitAt_ticks (rank c) x

/-- **F — and its period is one rung further.** -/
theorem a_coupling_has_period_one_rung_up (c : Coupling) (x : ℤ) :
    digitAt (rank c) (x + b ^ (rank c + 1)) = digitAt (rank c) x :=
  digitAt_period (rank c) x

/-- **F — the bedrock ticks on every closure.** The fastest level is the coupling at position
zero. -/
theorem the_bedrock_ticks_every_closure (x : ℤ) :
    digitAt (rank Coupling.irc) (x + 1) ≠ digitAt (rank Coupling.irc) x :=
  level_zero_ticks_every_closure x

/-- **F — the span from the bedrock to the terminal cascade is `3⁶`.** Six rungs of the ladder,
each `3` times slower than the one below. -/
theorem the_span_is_three_to_the_six :
    (3 : ℕ) ^ rank Coupling.integration = 729 := by decide

/-- **F — the classes at a coupling's level number `b^{rank+1}`**, so specificity sharpens toward
the bedrock at the same `3`-fold rate the timescales slow away from it. One modulus, both ladders. -/
theorem classes_at_a_couplings_level (c : Coupling) :
    b ^ (rank c + 1) =
      ((RET.Neuro.FractalRecursionIsForcedByTheCollapse.resolution (rank c + 1) : ℕ) : ℤ) :=
  classes_at_level (rank c)

/-! ## §6 — the recorded correspondence: five unchanged, two transposed -/

/-- The correspondence recorded in the 2026-08-20 audit. -/
def legacyAnchor : Coupling → Level
  | .irc => .sensoryMotor | .gcc => .synaptic | .granular => .arbor | .phase => .compartment
  | .internal => .unit | .crossView => .circuit | .integration => .ionic

/-- **F — THE FIVE INTERIOR PAIRINGS ARE UNCHANGED.** GCC↔synaptic, granular↔arbor,
phase↔compartment, internal↔unit, cross-view↔circuit: the recorded correspondence already had every
one of them, and the anchoring forced by the ladder keeps all five. -/
theorem the_five_interior_pairings_are_unchanged :
    anchor .gcc = legacyAnchor .gcc ∧
    anchor .granular = legacyAnchor .granular ∧
    anchor .phase = legacyAnchor .phase ∧
    anchor .internal = legacyAnchor .internal ∧
    anchor .crossView = legacyAnchor .crossView := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **F — stated as a quantifier**: the two anchorings agree away from the poles. -/
theorem agree_away_from_the_poles (c : Coupling)
    (h1 : c ≠ Coupling.irc) (h2 : c ≠ Coupling.integration) : anchor c = legacyAnchor c := by
  cases c
  · exact absurd rfl h1
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd rfl h2

/-- **F — AND THE CHANGE IS A SINGLE TRANSPOSITION OF THE TWO POLES.** Each pole takes the level the
other had. Nothing else in the correspondence moves. -/
theorem the_flip_is_a_transposition :
    anchor .irc = legacyAnchor .integration ∧
    anchor .integration = legacyAnchor .irc ∧
    anchor .irc ≠ legacyAnchor .irc ∧
    anchor .integration ≠ legacyAnchor .integration := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> decide

/-- **F — the recorded correspondence FAILS the ladder**, and fails it at the poles: the bedrock
coupling was anchored at the slowest, coarsest level and the terminal cascade at the fastest, finest
one. Under `unique_anchoring` that is decisive — there is one consistent anchoring, and this is not
it. -/
theorem legacy_fails_the_ladder :
    granularIndex (legacyAnchor Coupling.irc) ≠ rank Coupling.irc ∧
    granularIndex (legacyAnchor Coupling.integration) ≠ rank Coupling.integration := by
  refine ⟨?_, ?_⟩ <;> decide

/-- **F — and it fails ONLY there.** The recorded correspondence is right at five of seven
couplings; the ladder rejects exactly the two poles. -/
theorem legacy_fails_only_at_the_poles (c : Coupling)
    (h1 : c ≠ Coupling.irc) (h2 : c ≠ Coupling.integration) :
    granularIndex (legacyAnchor c) = rank c := by
  rw [← agree_away_from_the_poles c h1 h2]
  exact anchor_matches_the_ladder c

/-- **F — the legacy anchoring would put the bedrock at the slowest rung.** Its tick exponent under
the recorded correspondence is `6`, against the bedrock's own `0`: the intrinsic coupling, at which
nothing has yet been carried, would advance once per `3⁶` closures. -/
theorem legacy_puts_the_bedrock_at_the_slowest_rung :
    granularIndex (legacyAnchor Coupling.irc) = 6 ∧ rank Coupling.irc = 0 := by
  exact ⟨rfl, rfl⟩

/-! ## §7 — capstone -/

/-- **F (capstone) — the level anchoring is forced, and the flip is a single transposition.**

(i) `GranularLevels` indexes the levels **finest-first** from the unit's own condition, with each
rung `3` times slower and `3` times coarser than the one below; `CanonicalCouplingOrder.rank`
indexes the passage **bedrock-first**, forced. Both are distance from the bedrock.
(ii) Requiring them to agree forces the anchoring **uniquely** (`unique_anchoring`): there is one
assignment of couplings to levels consistent with the ladder, and `anchor` is it.
(iii) It is the ladder inverted against the passage: `legacyDepth (anchor c) + rank c = 7`, so the
bedrock coupling is `L7` (ionic) and the terminal cascade is `L1` (sensory-motor).
(iv) A coupling's position **is** the exponent of its own tick period; the bedrock ticks on every
closure and the span to the terminal cascade is `3⁶ = 729`.
(v) Against the recorded correspondence, the five interior pairings are unchanged and the two poles
are transposed — and the recorded one fails the ladder at exactly those two couplings. -/
theorem level_anchoring_is_forced :
    (∀ c : Coupling, granularIndex (anchor c) = rank c) ∧
    (∀ a : Coupling → Level, (∀ c, granularIndex (a c) = rank c) → a = anchor) ∧
    Function.Bijective anchor ∧
    (∀ c : Coupling, legacyDepth (anchor c) + rank c = 7) ∧
    (anchor Coupling.irc = Level.ionic ∧
      anchor Coupling.integration = Level.sensoryMotor) ∧
    (∀ (c : Coupling) (x : ℤ), digitAt (rank c) (x + b ^ (rank c)) ≠ digitAt (rank c) x) ∧
    ((3 : ℕ) ^ rank Coupling.integration = 729) ∧
    (∀ c : Coupling, c ≠ Coupling.irc → c ≠ Coupling.integration →
      anchor c = legacyAnchor c) ∧
    (anchor .irc = legacyAnchor .integration ∧ anchor .integration = legacyAnchor .irc) ∧
    (granularIndex (legacyAnchor Coupling.irc) ≠ rank Coupling.irc ∧
      granularIndex (legacyAnchor Coupling.integration) ≠ rank Coupling.integration) :=
  ⟨anchor_matches_the_ladder, unique_anchoring, anchor_bijective,
   the_anchoring_is_the_inversion, the_poles, a_coupling_ticks_at_its_own_rank,
   the_span_is_three_to_the_six, agree_away_from_the_poles,
   ⟨the_flip_is_a_transposition.1, the_flip_is_a_transposition.2.1⟩,
   legacy_fails_the_ladder⟩

/-! ## Axiom footprint -/

#print axioms granularIndex_injective
#print axioms legacyDepth_is_the_reverse
#print axioms ladder_origin_is_the_units_own_condition
#print axioms ladder_origin_is_the_fastest
#print axioms anchor_matches_the_ladder
#print axioms unique_anchoring
#print axioms anchor_bijective
#print axioms the_anchoring_is_the_inversion
#print axioms the_poles
#print axioms a_coupling_ticks_at_its_own_rank
#print axioms a_coupling_has_period_one_rung_up
#print axioms the_bedrock_ticks_every_closure
#print axioms the_span_is_three_to_the_six
#print axioms classes_at_a_couplings_level
#print axioms the_five_interior_pairings_are_unchanged
#print axioms agree_away_from_the_poles
#print axioms the_flip_is_a_transposition
#print axioms legacy_fails_the_ladder
#print axioms legacy_fails_only_at_the_poles
#print axioms level_anchoring_is_forced

end RET.Neuro.LevelAnchoringIsForced
