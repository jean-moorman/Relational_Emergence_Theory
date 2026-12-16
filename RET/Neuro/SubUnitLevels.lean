/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.SubUnitLevels — a sub-unit is a unit one digit down: `base` of its closures make one of
  its parent's, its eligibility projects onto the parent's, and the projection is strictly lossy

`GranularLevels` makes a level a digit of the depth. That says what a level *reads*; it does not give
an object at the level below. This module supplies one, by reading the two-level step at modulus
`base` (`WaveCycleClosure.the_modulus_closures_carry_once`) **downward**.

**A sub-unit is a unit whose closures carry into its parent's.** The parent's count is the sub-unit's
count divided by the modulus (`parent`), so:

  * `base` sub-closures advance the parent by exactly one (`base_subclosures_one_parent`) — the
    carry, read from below;
  * and fewer do not advance it at all (`fewer_subclosures_do_not_advance`), so the parent's clock is
    genuinely coarser rather than merely rescaled.

Iterating gives `parentAt k`, the ancestor `k` levels up, which advances once per `base^k`
sub-closures (`parentAt_advance`) — the timescale ladder of `GranularLevels.digitAt_ticks`, now as a
relation between *objects* rather than between digits of one number.

**Eligibility projects downward-to-upward, and strictly.** If two sub-units are eligible at their own
level then their parents are eligible at the parent level (`sub_eligibility_projects`): fine agreement
implies coarse agreement, so the granular structure is consistent — a contact that matches implies the
branch that carries it matches. The converse fails (`parent_eligibility_does_not_lift`): parents can
agree while their sub-units do not. So each descent is a genuine refinement, and the coarse level
cannot stand in for the fine one.

**What the parent receives is one modulation.** A sub-population composes to a single element of the
*same* group (`subpopulation_is_one_modulation`), and it hides its constituents
(`ChannelLevelAggregatesToOneModulation`). So the parent is driven by one modulation drawn from the
same repertoire, whatever its sub-population is doing — which is what makes the recursion
self-similar rather than a tower of different kinds of thing.

## Honest scope

F (0-sorry, this module): the parent projection and its advance/hold behaviour; the iterated
ancestor and its period; the projection of eligibility and the failure of its converse; the
re-exported composition facts.

IDENTIFIED (the readings): that these objects are, in the domain, the dendritic branch and then the
synaptic contact. The recursion and the `base : 1` carry are theorems; which biological structure
sits at which digit is not, and nothing below depends on it. No domain term occurs in any theorem.

**The modulus.** Statements here are at the modulus `base` (or its powers), the per-rung count of
non-reinforcing cells. Among moduli that count closures, the carry whose firing on the rungs is derived
is the one-rung carry (`TheCarryBetweenLevelsHasModulusOneRung.derivedOnRungs_carryFires_iff`).
-/

import RET.Neuro.GranularLevels
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.SubUnitLevels

open RET.Neuro.BinaryTetrahedralUnits
open RET.Neuro.GranularLevels (b b_eq b_pos one_lt_b b_pow_pos b_pow_ne EligibleAt)
open RET.Neuro.ChannelLevelAggregatesToOneModulation (aggregate aggregate_mem)

theorem b_ne : b ≠ 0 := ne_of_gt b_pos

/-! ## §1 — the parent projection: `base` sub-closures make one parent closure -/

/-- The **parent's count**: a sub-unit's closures carry into its parent's at `base : 1`. -/
def parent (c : ℤ) : ℤ := c / b

/-- **F — `base` sub-closures advance the parent by exactly one.** This is
`WaveCycleClosure.the_modulus_closures_carry_once` at `m = base`, read downward. -/
theorem base_subclosures_one_parent (c : ℤ) : parent (c + b) = parent c + 1 := by
  unfold parent
  have h : c + b = c + b * 1 := by ring
  rw [h, Int.add_mul_ediv_left c 1 b_ne]

/-- **F — and fewer do not advance it.** From a parent-aligned count, any number of sub-closures
strictly below the modulus leaves the parent where it was: the parent's clock is genuinely coarser,
not a rescaling. -/
theorem fewer_subclosures_do_not_advance (q j : ℤ) (h0 : 0 ≤ j) (hj : j < b) :
    parent (b * q + j) = q := by
  unfold parent
  rw [add_comm, Int.add_mul_ediv_left j q b_ne, Int.ediv_eq_zero_of_lt h0 hj, zero_add]

/-- The **sub-phase**: which of the `base` sub-steps the sub-unit is in. -/
def subPhase (c : ℤ) : ℤ := c % b

theorem subPhase_lt (c : ℤ) : subPhase c < b := Int.emod_lt_of_pos _ b_pos

theorem subPhase_nonneg (c : ℤ) : 0 ≤ subPhase c := Int.emod_nonneg _ b_ne

/-- **F — the count is recovered from the parent and the sub-phase.** Nothing is lost by the split
itself; what is lost is only what the *parent alone* can see. -/
theorem count_from_parent_and_phase (c : ℤ) : b * parent c + subPhase c = c := by
  unfold parent subPhase
  rw [b_eq]
  omega

/-! ## §2 — iterating: the ancestor `k` levels up -/

/-- The **ancestor `k` levels up**. -/
def parentAt (k : ℕ) (c : ℤ) : ℤ := c / b ^ k

theorem parentAt_zero (c : ℤ) : parentAt 0 c = c := by unfold parentAt; simp

theorem parentAt_one (c : ℤ) : parentAt 1 c = parent c := by unfold parentAt parent; simp

/-- **F — the ancestor `k` levels up advances once per `base^k` sub-closures.** The timescale ladder,
as a relation between objects: each level up is `base` times slower than the one below it. -/
theorem parentAt_advance (k : ℕ) (c : ℤ) : parentAt k (c + b ^ k) = parentAt k c + 1 := by
  unfold parentAt
  have h : c + b ^ k = c + b ^ k * 1 := by ring
  rw [h, Int.add_mul_ediv_left c 1 (b_pow_ne k)]

/-! ## §3 — eligibility projects, and strictly -/

/-- **F — fine eligibility implies coarse eligibility.** If two sub-units agree to `k+2` digits then
their parents agree to `k+1`: a matching contact implies a matching branch. The granular structure is
consistent from below. -/
theorem sub_eligibility_projects (k : ℕ) (x y : ℤ) (h : EligibleAt (k + 1) x y) :
    EligibleAt k (parent x) (parent y) := by
  unfold EligibleAt at h ⊢
  unfold parent
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  have hx : x = y + b * (b ^ (k + 1) * m) := by
    have : b * (b ^ (k + 1) * m) = b ^ (k + 1 + 1) * m := by ring
    rw [this]; linarith
  rw [hx, Int.add_mul_ediv_left y _ b_ne]
  ring

/-- **F — and the converse fails.** Two parents can agree while their sub-units do not: the witness
is a pair differing by exactly one sub-step. So the parent level provably cannot stand in for the
sub-level, and each descent is a genuine refinement. -/
theorem parent_eligibility_does_not_lift :
    ∃ x y : ℤ, EligibleAt 0 (parent x) (parent y) ∧ ¬ EligibleAt 0 x y := by
  refine ⟨1, 0, ?_, ?_⟩
  · unfold EligibleAt parent
    rw [b_eq]
    exact ⟨0, by decide⟩
  · unfold EligibleAt
    rw [b_eq]
    rintro ⟨m, hm⟩
    omega

/-! ## §4 — what the parent receives is one modulation of the same group -/

/-- **F (re-exported) — a sub-population composes to a single element of the same group.** The
parent is driven by one modulation from the same repertoire however large its sub-population, which
is what makes the recursion self-similar rather than a tower of different kinds. -/
theorem subpopulation_is_one_modulation (L : List HQ) (h : ∀ x ∈ L, x ∈ units) :
    aggregate L ∈ units := aggregate_mem L h

/-- **F (re-exported) — and it hides its constituents.** Every four-fold reading is compatible with
a purely three-fold sub-population, so a parent cannot infer its sub-units' gate structure from what
it receives. -/
theorem subpopulation_hides_its_structure :
    ∀ z ∈ RET.Neuro.ChannelLevelAggregatesToOneModulation.fourFold,
      ∃ x ∈ RET.Neuro.ChannelLevelAggregatesToOneModulation.threeFold,
      ∃ y ∈ RET.Neuro.ChannelLevelAggregatesToOneModulation.threeFold, mul x y = z :=
  RET.Neuro.ChannelLevelAggregatesToOneModulation.threes_generate_every_four

/-! ## §5 — capstone -/

/-- **F (capstone) — the sub-unit level.**

(i) A sub-unit's closures carry into its parent's at `base : 1`: `base` of them advance the parent
by exactly one, and fewer do not advance it at all.
(ii) The count splits exactly into parent and sub-phase, and the ancestor `k` levels up advances once
per `base^k` sub-closures — the timescale ladder between objects.
(iii) Eligibility projects from fine to coarse, and the converse fails, so every descent is a genuine
refinement and the coarse level cannot stand in for the fine one.
(iv) A sub-population composes to one modulation of the same group and hides its constituents, which
is what makes the recursion self-similar. -/
theorem sub_unit_levels :
    (∀ c : ℤ, parent (c + b) = parent c + 1) ∧
    (∀ q j : ℤ, 0 ≤ j → j < b → parent (b * q + j) = q) ∧
    (∀ c : ℤ, b * parent c + subPhase c = c) ∧
    (∀ (k : ℕ) (c : ℤ), parentAt k (c + b ^ k) = parentAt k c + 1) ∧
    (∀ (k : ℕ) (x y : ℤ), EligibleAt (k + 1) x y → EligibleAt k (parent x) (parent y)) ∧
    (∃ x y : ℤ, EligibleAt 0 (parent x) (parent y) ∧ ¬ EligibleAt 0 x y) ∧
    (∀ L : List HQ, (∀ x ∈ L, x ∈ units) → aggregate L ∈ units) :=
  ⟨base_subclosures_one_parent, fewer_subclosures_do_not_advance, count_from_parent_and_phase,
   parentAt_advance, sub_eligibility_projects, parent_eligibility_does_not_lift,
   subpopulation_is_one_modulation⟩

/-! ## Axiom footprint -/

#print axioms base_subclosures_one_parent
#print axioms fewer_subclosures_do_not_advance
#print axioms count_from_parent_and_phase
#print axioms parentAt_advance
#print axioms sub_eligibility_projects
#print axioms parent_eligibility_does_not_lift
#print axioms subpopulation_is_one_modulation
#print axioms sub_unit_levels

end RET.Neuro.SubUnitLevels
