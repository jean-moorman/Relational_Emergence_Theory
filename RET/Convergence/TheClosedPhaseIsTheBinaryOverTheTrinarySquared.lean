/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheClosedPhaseIsTheBinaryOverTheTrinarySquared — the closed phase `2/9` is the minimal binary over
  the trinary composed with itself, at the least rung of the ternary tower that tells the binary
  apart from a backward step

This module computes the phase `2/9` from native objects, and `KoideClosedPhase.closedPhase` is
defined as the result (`KoideClosedPhase.closedPhase_eq_binaryPhase`):

* **the minimal binary** — the deposit `2` (`PlasticRegisterIsTheTernaryReturn.deposit`), which is
  the doubling's coefficient (`deposit_is_the_minimal_binary`) and the number of the arrow's legs
  (`deposit_is_the_leg_count`);
* **the trinary** — `base`, the number of cells of one rung other than Nothing's arrow
  (`WeldIsCarryNotErasure.base`), and its self-composition, the pairs of positions, which number
  `base ^ 2` (`self_composed_card`);
* **the resolving rung** — `resolvingDepth`, the least `k` at which the binary is a different element
  of `ZMod (base ^ k)` from a lone backward step. It is computed by `Nat.find`, not supplied, and it
  equals `2` (`resolvingDepth_eq_two`): below it the binary and the backward step are one element
  (`below_the_resolving_rung_they_conflate`), and it is the unique rung whose 3-adic strata number
  `base` (`resolving_rung_iff_aspect_rung`).

Then `binaryPhase := deposit / base ^ resolvingDepth = 2/9` (`binaryPhase_eq`), which is the number
of legs over the number of pairs of positions (`binaryPhase_is_legs_over_composed_positions`).
`KoideClosedPhase` imports this module and sets `closedPhase := binaryPhase`.

**The one-digit reading.** At one ternary digit the same quotient is `deposit / base = 2/3`, which is
`3 · binaryPhase` (`one_digit_reading`), and there the binary is indistinguishable from a backward
step (`one_digit_numerator_conflates`). At the resolving rung the deposit sits in the unit stratum
and `base · deposit` in the carry stratum (`phase_numerators_in_the_strata`), and the deposit is a
different element from the backward step (`the_numerator_is_resolved`), so the numerator `2` of
`2/9` is not interchangeable with `−1`.

0-sorry, no `native_decide`.
-/

import RET.Neuro.PlasticRegisterIsTheTernaryReturn
import RET.Neuro.BurstDepthIsTheAspectResolvingModulus
import RET.Philosophy.TheTwoLegsAreTheMinimalBinary
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheClosedPhaseIsTheBinaryOverTheTrinarySquared

open RET.Neuro.PlasticRegisterIsTheTernaryReturn (deposit step separation_iff_two_le)
open RET.Neuro.WeldIsCarryNotErasure (base base_eq_three)
open RET.Neuro.BurstDepthIsTheAspectResolvingModulus (strata strata_card three_strata_iff)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg leg_card)
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds (Cell ambientCell)

/-! ## §1 — the minimal binary -/

/-- **F — the deposit is the number of the arrow's legs.** -/
theorem deposit_is_the_leg_count : deposit = (Fintype.card Leg : ℤ) := by
  rw [leg_card]; rfl

/-- **F (re-exported) — and it is the doubling's coefficient.** -/
theorem deposit_is_the_doubling
    (x : RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.OO) :
    RET.Neuro.GenerationIsNonCollinearity.double x = deposit • x :=
  RET.Neuro.PlasticRegisterIsTheTernaryReturn.deposit_is_the_minimal_binary x

/-! ## §2 — the trinary, and the trinary composed with itself -/

/-- The **positions**: the cells of one rung other than Nothing's arrow. -/
abbrev Position : Type := {c : Cell // c ≠ ambientCell}

/-- **F — `base` is the number of positions.** -/
theorem base_is_the_position_count : base = Fintype.card Position := rfl

/-- **F — the trinary composed with itself: pairs of positions number `base ^ 2`.** -/
theorem self_composed_card : Fintype.card (Position × Position) = base ^ 2 := by
  rw [Fintype.card_prod, ← base_is_the_position_count, sq]

/-! ## §3 — the resolving rung, computed -/

/-- **F — on the trinary's own tower, the binary separates from a backward step exactly from the
second rung on.** -/
theorem separation_on_the_trinary_tower (k : ℕ) :
    ((deposit : ZMod (base ^ k)) ≠ -(step : ZMod (base ^ k))) ↔ 2 ≤ k := by
  rw [base_eq_three]; exact separation_iff_two_le k

/-- **F — some rung separates them.** -/
theorem exists_resolving_rung :
    ∃ k : ℕ, (deposit : ZMod (base ^ k)) ≠ -(step : ZMod (base ^ k)) :=
  ⟨2, (separation_on_the_trinary_tower 2).2 le_rfl⟩

open Classical in
/-- The **resolving rung**: the least `k` at which the binary is a different element of
`ZMod (base ^ k)` from a lone backward step. -/
noncomputable def resolvingDepth : ℕ := Nat.find exists_resolving_rung

/-- **F — the resolving rung is the second.** -/
theorem resolvingDepth_eq_two : resolvingDepth = 2 := by
  classical
  unfold resolvingDepth
  rw [Nat.find_eq_iff]
  refine ⟨(separation_on_the_trinary_tower 2).2 le_rfl, fun n hn h => ?_⟩
  have := (separation_on_the_trinary_tower n).1 h
  omega

/-- **F — below the resolving rung, the binary and the backward step are one element.** -/
theorem below_the_resolving_rung_they_conflate (k : ℕ) (hk : k < resolvingDepth) :
    (deposit : ZMod (base ^ k)) = -(step : ZMod (base ^ k)) := by
  by_contra h
  have := (separation_on_the_trinary_tower k).1 h
  rw [resolvingDepth_eq_two] at hk
  omega

/-- **F — the resolving rung is the unique rung whose strata number `base`.** -/
theorem resolving_rung_iff_aspect_rung (k : ℕ) :
    (strata k).card = base ↔ k = resolvingDepth := by
  rw [resolvingDepth_eq_two, base_eq_three]; exact three_strata_iff k

/-- **F — at the resolving rung the modulus is the trinary composed with itself.** -/
theorem resolving_modulus_is_self_composed :
    base ^ resolvingDepth = Fintype.card (Position × Position) := by
  rw [resolvingDepth_eq_two, self_composed_card]

/-! ## §4 — the phase -/

/-- The **binary phase**: the minimal binary over the trinary at the resolving rung. -/
noncomputable def binaryPhase : ℝ := (deposit : ℝ) / (base : ℝ) ^ resolvingDepth

/-- **F — it is `2/9`.** -/
theorem binaryPhase_eq : binaryPhase = 2 / 9 := by
  unfold binaryPhase
  rw [resolvingDepth_eq_two, base_eq_three]
  unfold deposit
  norm_num

/-- **F — the binary phase is the number of legs over the number of pairs of positions.** -/
theorem binaryPhase_is_legs_over_composed_positions :
    binaryPhase = (Fintype.card Leg : ℝ) / (Fintype.card (Position × Position) : ℝ) := by
  rw [binaryPhase, ← resolving_modulus_is_self_composed, deposit_is_the_leg_count]
  push_cast
  ring

/-! ## §5 — the one-digit reading, and the resolved numerator -/

/-- **F — at one digit the same quotient is `deposit / base`, and it is three times the binary
phase.** -/
theorem one_digit_reading :
    (base : ℝ) * binaryPhase = (deposit : ℝ) / base ∧
    3 * binaryPhase = (deposit : ℝ) / base := by
  have hb : (base : ℝ) = 3 := by rw [base_eq_three]; norm_num
  have hd : (deposit : ℝ) = 2 := by unfold deposit; norm_num
  rw [binaryPhase_eq, hb, hd]
  constructor <;> norm_num

/-- **F — at one digit the numerator is indistinguishable from a backward step.** -/
theorem one_digit_numerator_conflates :
    (deposit : ZMod (base ^ 1)) = -(step : ZMod (base ^ 1)) :=
  below_the_resolving_rung_they_conflate 1 (by rw [resolvingDepth_eq_two]; norm_num)

/-- **F — at the resolving rung it is a different element from the backward step.** -/
theorem the_numerator_is_resolved :
    (deposit : ZMod (base ^ resolvingDepth)) ≠ -(step : ZMod (base ^ resolvingDepth)) :=
  (separation_on_the_trinary_tower resolvingDepth).2 (by rw [resolvingDepth_eq_two])

/-- **F — at the resolving rung the deposit is in the unit stratum and `base · deposit` in the carry
stratum.** -/
theorem phase_numerators_in_the_strata :
    ¬ (3 ∣ ((deposit : ZMod (base ^ resolvingDepth))).val) ∧
    (3 ∣ (((base : ℤ) * deposit : ℤ) : ZMod (base ^ resolvingDepth)).val ∧
      (((base : ℤ) * deposit : ℤ) : ZMod (base ^ resolvingDepth)) ≠ 0) := by
  rw [resolvingDepth_eq_two, base_eq_three]
  unfold deposit
  decide

/-! ## §6 — capstone -/

/-- **F (capstone) — the binary phase is the minimal binary over the trinary composed with itself.**

(i) The deposit is the number of the arrow's legs.
(ii) The positions of one rung number `base`, and their pairs number `base ^ 2`.
(iii) The least rung of `ZMod (base ^ k)` separating the binary from a backward step is `2`; below
it they are one element; it is the unique rung with `base` strata, and its modulus is the number of
pairs of positions.
(iv) The binary over the trinary at that rung is `2/9`: legs over pairs of positions.
(v) At one digit the same quotient is `deposit / base = 3 · binaryPhase`, with the numerator
conflated with a backward step; at the resolving rung the numerator is resolved, in the unit
stratum, with `base · deposit` in the carry stratum. -/
theorem the_closed_phase_is_the_binary_over_the_trinary_squared :
    deposit = (Fintype.card Leg : ℤ) ∧
    Fintype.card (Position × Position) = base ^ 2 ∧
    resolvingDepth = 2 ∧
    (∀ k, k < resolvingDepth → (deposit : ZMod (base ^ k)) = -(step : ZMod (base ^ k))) ∧
    (∀ k, (strata k).card = base ↔ k = resolvingDepth) ∧
    base ^ resolvingDepth = Fintype.card (Position × Position) ∧
    binaryPhase = 2 / 9 ∧
    binaryPhase = (Fintype.card Leg : ℝ) / (Fintype.card (Position × Position) : ℝ) ∧
    3 * binaryPhase = (deposit : ℝ) / base ∧
    (deposit : ZMod (base ^ resolvingDepth)) ≠ -(step : ZMod (base ^ resolvingDepth)) :=
  ⟨deposit_is_the_leg_count, self_composed_card, resolvingDepth_eq_two,
   below_the_resolving_rung_they_conflate, resolving_rung_iff_aspect_rung,
   resolving_modulus_is_self_composed, binaryPhase_eq, binaryPhase_is_legs_over_composed_positions,
   one_digit_reading.2, the_numerator_is_resolved⟩

/-! ## Axiom footprint -/

#print axioms deposit_is_the_leg_count
#print axioms self_composed_card
#print axioms resolvingDepth_eq_two
#print axioms below_the_resolving_rung_they_conflate
#print axioms resolving_rung_iff_aspect_rung
#print axioms binaryPhase_eq
#print axioms binaryPhase_is_legs_over_composed_positions
#print axioms one_digit_reading
#print axioms phase_numerators_in_the_strata
#print axioms the_closed_phase_is_the_binary_over_the_trinary_squared

end RET.Convergence.TheClosedPhaseIsTheBinaryOverTheTrinarySquared
