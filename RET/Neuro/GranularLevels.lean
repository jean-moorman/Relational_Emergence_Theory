/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.GranularLevels — the levels are the iterated carry, so they are the base-`b` digits of
  the depth: eligibility sharpens by a factor of `b` per level down, and each level up ticks `b`
  times slower — one modulus doing both

## ⚠ AUDIT 2026-10-01 — base-3 carry between levels, awaiting re-founding

The native carry has modulus **one rung**: each completed passage carries exactly one rung and
rebases (`TheLegsForceTheDoubling.completion_carries_and_rebases`). Within a rung and across rungs are
that carry's two outputs, and the `3` is the per-rung count of non-reinforcing cells, not a modulus
between rungs (`TheThreeLivesWithinTheRung`). The coupling passage's order is a forcing order, not a
timescale ladder. Declarations here that use `base` (or its powers) as a carry modulus, level ratio,
tick, period, resolution or eligibility modulus between levels are not derived and await re-founding
on the native carry and the within-rung positions; inventory and import order in
`drafts/2026-10-01_base3-carry-audit/INVENTORY.md`.

In this module: the whole construction — `b`, `digitAt` (the base-3 digits of the rung count), `EligibleAt` (agreement mod `3^(k+1)`), `classes_at_level`, `digitAt_period`, `digitAt_ticks`, `level_zero_ticks_every_closure`, `granular_levels` — is a positional numeral of the rung count read as physical levels and as timescales. Among moduli that count closures, the carry whose firing on the rungs is derived is the one-rung carry (`TheCarryBetweenLevelsHasModulusOneRung.derivedOnRungs_carryFires_iff`); the digits here are the arithmetic of the modulus `b`.

`FractalRecursionIsForcedByTheCollapse` shows the descent cannot terminate and that each step
multiplies the resolvable states by the modulus. It does not say what a level *is*. This module
constructs them, and they were already in the shipped carry.

**The levels are the iterated carry.** `WeldIsCarryNotErasure.carry_conserves` splits a depth as
`residue + base · carried`. Applying the same split to `carried` is the next level down, and so on:
the level tower is the **base-`b` positional expansion of the depth**, with level `k`'s own reading
its `k`-th digit (`digitAt`). `LevelLatticeIsBothRegisters.extra_identification_is_one_carry` — one
modulus step leaves the level's residue alone and advances the carried digit by one — is exactly the
recursion step.

**Eligibility sharpens downward.** `DrivenUnit.ClearAt b` makes an afferent eligible when source and
target agree mod `b`. That is level `0`. Level `k` resolves `k+1` digits, so its condition is agreement
mod `base^{k+1}` (`EligibleAt`). Then:

  * a finer agreement implies every coarser one (`finer_implies_coarser`), so the levels are nested
    rather than independent;
  * and the converse fails at every level (`coarser_does_not_imply_finer`), so each level is a
    genuine refinement and not a re-description;
  * the number of classes at level `k` is `base^{k+1}` (`classes_at_level`), matching the shipped
    `resolution` ladder `3, 9, 27`.

So the eligible fraction is `1/3` at the unit, `1/9` one level down, `1/27` two levels down:
**specificity increases as one descends**, by the modulus, per level.

**And the same modulus sets the timescales.** Level `k`'s digit is invariant under `base^{k+1}`
closures (`digitAt_period`) and advances under `base^k` (`digitAt_ticks`), so level `k` ticks once
per `base^k` closures: **each level up is `base` times slower**. The specificity ladder and the
timescale ladder are not two structures; they are one modulus read two ways.

## What is proved

0-sorry: the digit construction; nesting and strictness of the eligibility ladder at every level; the
class count; the period and tick of each digit; and the equivalence of level-`0` eligibility with the
unit's own condition (`eligibleAt_zero_iff`). No domain term occurs in any theorem.
-/

import RET.Neuro.DrivenUnit
import RET.Neuro.FractalRecursionIsForcedByTheCollapse
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.GranularLevels

open RET.Neuro.WeldIsCarryNotErasure (base base_eq_three)
open RET.Neuro.DrivenUnit (ClearAt clearAt_iff_multiple)

/-- The modulus as an integer. -/
def b : ℤ := ((base : ℕ) : ℤ)

theorem b_eq : b = 3 := by unfold b; rw [base_eq_three]; norm_num

theorem b_pos : 0 < b := by rw [b_eq]; norm_num

theorem one_lt_b : 1 < b := by rw [b_eq]; norm_num

theorem b_pow_pos (k : ℕ) : 0 < b ^ k := pow_pos b_pos k

/-! ## §1 — the levels are the digits of the depth -/

/-- **Level `k`'s own reading**: the `k`-th digit of the depth in base `b`. This is the iterated
carry — `carry_conserves` applied `k` times — and nothing else. -/
def digitAt (k : ℕ) (x : ℤ) : ℤ := (x / b ^ k) % b

/-- **F — level `0` is the unmodified residue.** The unit's own level reads the last digit. -/
theorem digitAt_zero (x : ℤ) : digitAt 0 x = x % b := by
  unfold digitAt; norm_num

/-- **F — each level's digit lies below the modulus.** A level shows `b` distinguishable values,
never more. -/
theorem digitAt_lt (k : ℕ) (x : ℤ) : digitAt k x < b := Int.emod_lt_of_pos _ b_pos

theorem digitAt_nonneg (k : ℕ) (x : ℤ) : 0 ≤ digitAt k x := Int.emod_nonneg _ (ne_of_gt b_pos)

/-! ## §2 — the eligibility ladder -/

/-- **Eligibility at level `k`**: source and target agree to `k+1` digits, i.e. modulo `b^{k+1}`.
Level `0` is `DrivenUnit`'s condition. -/
def EligibleAt (k : ℕ) (a bb : ℤ) : Prop := (b ^ (k + 1)) ∣ (a - bb)

/-- **F — level `0` eligibility is `DrivenUnit.ClearAt` at the modulus `b`.** -/
theorem eligibleAt_zero_iff (a bb : ℤ) : EligibleAt 0 a bb ↔ ClearAt b a bb := by
  unfold EligibleAt
  rw [clearAt_iff_multiple]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by simpa [b, pow_one] using hn⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by simpa [b, pow_one] using hn⟩

/-- **F — a finer agreement implies every coarser one.** The levels are nested: matching at a fine
level entails matching at all coarser ones. -/
theorem finer_implies_coarser (k : ℕ) (a bb : ℤ) (h : EligibleAt (k + 1) a bb) :
    EligibleAt k a bb :=
  dvd_trans (pow_dvd_pow b (by omega)) h

/-- **F — and the converse fails at every level.** Agreement at level `k` does not give agreement
at level `k+1`: the witness is a difference of exactly one level-`k` period. So every level is a
genuine refinement, not a re-description of the one above. -/
theorem coarser_does_not_imply_finer (k : ℕ) :
    ∃ a bb : ℤ, EligibleAt k a bb ∧ ¬ EligibleAt (k + 1) a bb := by
  refine ⟨b ^ (k + 1), 0, ⟨1, by ring⟩, ?_⟩
  unfold EligibleAt
  intro hdvd
  rw [sub_zero] at hdvd
  have hle : b ^ (k + 2) ≤ b ^ (k + 1) := Int.le_of_dvd (b_pow_pos (k + 1)) hdvd
  have hlt : b ^ (k + 1) < b ^ (k + 2) := by
    have hp := b_pow_pos (k + 1)
    have hb := one_lt_b
    have hexp : b ^ (k + 2) = b ^ (k + 1) * b := by ring
    rw [hexp]
    nlinarith
  omega

/-- **F — the ladder is strictly increasing in resolution.** The number of classes at level `k` is
`b^{k+1}`, matching the shipped `resolution` ladder `3, 9, 27`. -/
theorem classes_at_level (k : ℕ) :
    (b ^ (k + 1)) = ((RET.Neuro.FractalRecursionIsForcedByTheCollapse.resolution (k + 1) : ℕ) : ℤ) := by
  unfold RET.Neuro.FractalRecursionIsForcedByTheCollapse.resolution b
  push_cast
  ring

/-- **F — so eligibility sparsens by exactly the modulus per level down.** -/
theorem eligible_fraction_sparsens (k : ℕ) : b ^ (k + 2) = b * b ^ (k + 1) := by ring

/-! ## §3 — the same modulus sets the timescales -/

theorem b_pow_ne (k : ℕ) : b ^ k ≠ 0 := ne_of_gt (b_pow_pos k)

/-- **F — level `k`'s digit is invariant under `b^{k+1}` closures.** Its period is one level-`k`
full cycle. -/
theorem digitAt_period (k : ℕ) (x : ℤ) : digitAt k (x + b ^ (k + 1)) = digitAt k x := by
  unfold digitAt
  have hbk : b ^ (k + 1) = b ^ k * b := by ring
  rw [hbk, Int.add_mul_ediv_left x b (b_pow_ne k)]
  exact Int.add_emod_right _ _

/-- **F — and it advances under `b^k` closures.** Level `k` ticks once per `b^k` closures, so each
level up is `b` times slower: the timescale ladder is the same modulus as the specificity ladder. -/
theorem digitAt_ticks (k : ℕ) (x : ℤ) : digitAt k (x + b ^ k) ≠ digitAt k x := by
  unfold digitAt
  have h1 : (x + b ^ k) / b ^ k = x / b ^ k + 1 := by
    have := Int.add_mul_ediv_left x (1 : ℤ) (b_pow_ne k)
    simpa using this
  rw [h1, b_eq]
  omega

/-- **F — level `0` ticks every closure.** The unit's own level is the fastest. -/
theorem level_zero_ticks_every_closure (x : ℤ) : digitAt 0 (x + 1) ≠ digitAt 0 x := by
  have := digitAt_ticks 0 x
  simpa using this

/-! ## §4 — capstone -/

/-- **F (capstone) — the granular levels.**

(i) A level is a digit of the depth in base `b`: the iterated carry, and nothing else.
(ii) Eligibility at level `k` is agreement to `k+1` digits; the levels are nested, and strictly so
at every level — each is a genuine refinement.
(iii) The class count at level `k` is `b^{k+1}`, matching the shipped resolution ladder.
(iv) Level `k`'s digit has period `b^{k+1}` and ticks every `b^k` closures, so each level up is `b`
times slower.

Specificity sharpens downward and timescales slow upward, by the same modulus. -/
theorem granular_levels :
    (∀ x : ℤ, digitAt 0 x = x % b) ∧
    (∀ (k : ℕ) (x : ℤ), digitAt k x < b ∧ 0 ≤ digitAt k x) ∧
    (∀ a bb : ℤ, EligibleAt 0 a bb ↔ ClearAt b a bb) ∧
    (∀ (k : ℕ) (a bb : ℤ), EligibleAt (k + 1) a bb → EligibleAt k a bb) ∧
    (∀ k : ℕ, ∃ a bb : ℤ, EligibleAt k a bb ∧ ¬ EligibleAt (k + 1) a bb) ∧
    (∀ (k : ℕ) (x : ℤ), digitAt k (x + b ^ (k + 1)) = digitAt k x) ∧
    (∀ (k : ℕ) (x : ℤ), digitAt k (x + b ^ k) ≠ digitAt k x) :=
  ⟨digitAt_zero, fun k x => ⟨digitAt_lt k x, digitAt_nonneg k x⟩,
   eligibleAt_zero_iff, finer_implies_coarser, coarser_does_not_imply_finer,
   digitAt_period, digitAt_ticks⟩

/-! ## Axiom footprint -/

#print axioms digitAt_zero
#print axioms digitAt_lt
#print axioms eligibleAt_zero_iff
#print axioms finer_implies_coarser
#print axioms coarser_does_not_imply_finer
#print axioms classes_at_level
#print axioms digitAt_period
#print axioms digitAt_ticks
#print axioms level_zero_ticks_every_closure
#print axioms granular_levels

end RET.Neuro.GranularLevels
