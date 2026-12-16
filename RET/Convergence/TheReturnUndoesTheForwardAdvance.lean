/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheReturnUndoesTheForwardAdvance — the closure of a passage is where its return undoes its forward
  advance: the return is the forward leg reversed; over one passage the within-rung position returns to
  its value and the isometric register is preserved, a full turn of two half-turns; the radial register
  is scaled by one rung, `+1` read from outside and `φ²` read from within; and the two registers close at
  exactly the same points of the traversal

## §1 — the return is the forward leg reversed

The return leg's cell is the forward leg's cell reversed
(`TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.the_legs_are_each_others_reversal`), and at the forced
carrier depth the two legs advance by the same amount on the ruler and by the same half-turn on the
phase circle (`the_return_is_the_forward_leg_reversed`).

## §2 — over one passage

For passage `n` of the traversal from the bedrock (`the_return_undoes_the_forward_advance`):

* the within-rung position is `0` at the start, `½` after the forward leg — the locus the ends' exchange
  fixes — and `0` again after the return;
* the phase is `0` at the start, the half-turn after the forward leg, and `0` again after the return:
  two half-turns, a full turn, which the circle does not see;
* the carried count is `n` at the start and after the forward leg, and `n + 1` after the return;
* the scale reading is `(φ²)^n` at the start and `(φ²)^(n+1)` after the return.

So the isometric register is preserved and the radial register scaled: one passage, `+1` read from
outside and the factor `φ²` read from within. The carry reconstructs the depth, so nothing is erased
(`nothing_is_erased`).

## §2b — one passage, from inside and from outside, in each register

On one depth, passage `n` presents four ways (`one_passage_four_presentations`): in the isometric register
the phase after the return is the phase before it (inside), while the depth advances by one whole turn,
which the circle does not see (outside); in the radial register the carried count advances by `1`
(outside) and the scale reading is multiplied by `φ²` (inside).

## §3 — the two registers close at the same points

Along the traversal the phase is `0` exactly at an even count of legs (`closes_isometrically_iff`) and
the within-rung position is the bedrock exactly at an even count (`closes_within_the_rung_iff`); so the
two registers close at the same points (`the_registers_close_together`). There the carried count is the
number of returns taken, `m`, and the scale reading is `(φ²)^m`
(`at_a_closure_the_carry_is_the_passage_count`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheLandingsAreThePassageCount
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheReturnUndoesTheForwardAdvance

open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)
open RET.Convergence.RotationFlowEigenvalue (PhaseCircle)
open RET.Convergence.PhaseCircleDoubleCoverSqrt (half)
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds (rev legCell)
open RET.Convergence.ThePassageCountIsTheReturnCount
  (legAt legAt_even legAt_odd legStep legStep_eq_half depth returnsTaken
   the_carry_after_the_forward_leg the_carry_after_the_return_leg the_passage_count_is_the_return_count
   the_carry_reconstructs_the_depth)
open RET.Convergence.TheLandingsAreThePassageCount
  (legPhaseStep phase the_isometric_register_preserves_every_passage phase_eq_zero_iff
   the_outside_view the_inside_view)
open RET.Convergence.RHConverterFixedPointAssembly (feScale)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi scaleAddress)
open RET.Neuro.WeldIsCarryNotErasure (residue carried)

/-! ## §1 — the return is the forward leg reversed -/

/-- **F — the return leg is the forward leg reversed, and at the forced depth they advance alike, on
the ruler and on the phase circle.** -/
theorem the_return_is_the_forward_leg_reversed :
    legCell Leg.back = rev (legCell Leg.forward) ∧ legStep Leg.back = legStep Leg.forward ∧
    legPhaseStep Leg.back = legPhaseStep Leg.forward :=
  ⟨RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.the_legs_are_each_others_reversal.1.symm,
   by rw [legStep_eq_half, legStep_eq_half], rfl⟩

/-! ## §2 — over one passage -/

/-- **F — THE RETURN UNDOES THE FORWARD ADVANCE.** Over passage `n`: the forward leg then the return;
the within-rung position goes `0, ½, 0`, passing the locus the ends' exchange fixes; the phase goes
`0, half, 0`, two half-turns making a full turn; the carried count goes `n, n, n + 1`; and the scale
reading goes from `(φ²)^n` to `(φ²)^(n+1)`. -/
theorem the_return_undoes_the_forward_advance (n : ℕ) :
    (legAt (2 * n) = Leg.forward ∧ legAt (2 * n + 1) = Leg.back) ∧
    (residue 1 (depth (2 * n)) = 0 ∧ residue 1 (depth (2 * n + 1)) = 1 / 2 ∧
      feScale (residue 1 (depth (2 * n + 1))) = residue 1 (depth (2 * n + 1)) ∧
      residue 1 (depth (2 * (n + 1))) = 0) ∧
    (phase (2 * n) = 0 ∧ phase (2 * n + 1) = half ∧ phase (2 * (n + 1)) = 0) ∧
    (carried 1 (depth (2 * n)) = n ∧ carried 1 (depth (2 * n + 1)) = n ∧
      carried 1 (depth (2 * (n + 1))) = carried 1 (depth (2 * n)) + 1) ∧
    (scaleAddress (depth (2 * n)) = (phi ^ 2) ^ n ∧
      scaleAddress (depth (2 * (n + 1))) = scaleAddress (depth (2 * n)) * phi ^ 2) :=
  ⟨⟨legAt_even n, legAt_odd n⟩,
   ⟨(the_carry_after_the_return_leg n).1, (the_carry_after_the_forward_leg n).1,
    (the_carry_after_the_forward_leg n).2.2, (the_carry_after_the_return_leg (n + 1)).1⟩,
   ⟨(the_isometric_register_preserves_every_passage n).1,
    (the_isometric_register_preserves_every_passage n).2,
    (the_isometric_register_preserves_every_passage (n + 1)).1⟩,
   ⟨(the_carry_after_the_return_leg n).2.1, (the_carry_after_the_forward_leg n).2.1,
    (the_outside_view n).2⟩,
   the_inside_view n⟩

/-- **F — nothing is erased.** At every count of legs the carry reconstructs the depth, and distinct
depths have distinct carry outputs. -/
theorem nothing_is_erased (k : ℕ) :
    residue 1 (depth k) + (carried 1 (depth k) : ℝ) = depth k ∧
    Function.Injective (fun d : ℝ => (residue 1 d, carried 1 d)) :=
  ⟨the_carry_reconstructs_the_depth k, RET.Neuro.WeldIsCarryNotErasure.carry_injective 1⟩

/-! ## §2b — one passage, from inside and from outside, in each register -/

open RET.Convergence.ThePassageCountIsTheReturnCount (depth_even)
open RET.Convergence.TheLandingsAreThePassageCount (phase_is_the_depth_on_the_circle)

/-- **F — ONE PASSAGE, FOUR PRESENTATIONS.** Over passage `n`, on one depth:
* isometric, from inside the passage: the phase after the return is the phase before it — what the
  forward leg built is undone;
* isometric, from outside: the depth advances by one whole turn, which the circle does not see;
* radial, from outside: the carried count advances by `1`;
* radial, from inside: the scale reading is multiplied by `φ²`. -/
theorem one_passage_four_presentations (n : ℕ) :
    phase (2 * (n + 1)) = phase (2 * n) ∧
    (depth (2 * (n + 1)) = depth (2 * n) + 1 ∧
      ((depth (2 * (n + 1)) : ℝ) : PhaseCircle) = ((depth (2 * n) : ℝ) : PhaseCircle)) ∧
    carried 1 (depth (2 * (n + 1))) = carried 1 (depth (2 * n)) + 1 ∧
    scaleAddress (depth (2 * (n + 1))) = scaleAddress (depth (2 * n)) * phi ^ 2 := by
  have hd : depth (2 * (n + 1)) = depth (2 * n) + 1 := by
    rw [depth_even, depth_even]; push_cast; ring
  refine ⟨?_, ⟨hd, ?_⟩, (the_outside_view n).2, (the_inside_view n).2⟩
  · rw [(the_isometric_register_preserves_every_passage (n + 1)).1,
      (the_isometric_register_preserves_every_passage n).1]
  · rw [hd]; exact AddCircle.coe_add_period 1 _

/-! ## §3 — the two registers close at the same points -/

/-- **F — the isometric register closes exactly at an even count of legs.** -/
theorem closes_isometrically_iff (k : ℕ) : phase k = 0 ↔ Even k := phase_eq_zero_iff k

/-- **F — the within-rung position is the bedrock exactly at an even count of legs.** -/
theorem closes_within_the_rung_iff (k : ℕ) : residue 1 (depth k) = 0 ↔ Even k := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · exact ⟨fun _ => even_two_mul m, fun _ => (the_carry_after_the_return_leg m).1⟩
  · rw [(the_carry_after_the_forward_leg m).1]
    exact ⟨fun h => absurd h (by norm_num),
      fun h => absurd h (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m))⟩

/-- **F — THE TWO REGISTERS CLOSE TOGETHER.** Along the traversal, the phase returns to `0` exactly where
the within-rung position returns to the bedrock. -/
theorem the_registers_close_together (k : ℕ) : phase k = 0 ↔ residue 1 (depth k) = 0 :=
  (closes_isometrically_iff k).trans (closes_within_the_rung_iff k).symm

/-- **F — at a closure the carry is the passage count**: after `2m` legs the carried count is the number
of returns taken, `m`, and the scale reading is `(φ²)^m`. -/
theorem at_a_closure_the_carry_is_the_passage_count (m : ℕ) :
    carried 1 (depth (2 * m)) = (returnsTaken (2 * m) : ℤ) ∧ carried 1 (depth (2 * m)) = m ∧
    scaleAddress (depth (2 * m)) = (phi ^ 2) ^ m :=
  ⟨the_passage_count_is_the_return_count _, (the_carry_after_the_return_leg m).2.1,
   (the_inside_view m).1⟩

/-! ## §4 — capstone -/

/-- **F (capstone) — the closure of a passage is where its return undoes its forward advance.**

(i) The return leg is the forward leg reversed, and at the forced depth they advance alike on the ruler
and on the phase circle.
(ii) Over each passage the within-rung position returns to its value, passing the locus the ends'
exchange fixes, and the isometric register is preserved: two half-turns, a full turn. The radial
register is scaled by one passage, `+1` read from outside and the factor `φ²` read from within, and the
carry reconstructs the depth, so nothing is erased.
(ii·b) On one depth, the passage presents four ways: the phase returns to its value, the depth
advances one whole turn unseen by the circle, the carried count advances by `1`, and the scale reading is
multiplied by `φ²`.
(iii) The two registers close at exactly the same points of the traversal, the even counts of legs, and
there the carried count is the number of returns taken. -/
theorem the_return_undoes_the_forward_advance_capstone :
    (legCell Leg.back = rev (legCell Leg.forward) ∧ legStep Leg.back = legStep Leg.forward ∧
      legPhaseStep Leg.back = legPhaseStep Leg.forward) ∧
    (∀ n : ℕ, residue 1 (depth (2 * n)) = 0 ∧ residue 1 (depth (2 * n + 1)) = 1 / 2 ∧
      residue 1 (depth (2 * (n + 1))) = 0) ∧
    (∀ n : ℕ, phase (2 * n) = 0 ∧ phase (2 * n + 1) = half ∧ phase (2 * (n + 1)) = 0) ∧
    (∀ n : ℕ, carried 1 (depth (2 * (n + 1))) = carried 1 (depth (2 * n)) + 1 ∧
      scaleAddress (depth (2 * (n + 1))) = scaleAddress (depth (2 * n)) * phi ^ 2) ∧
    (∀ n : ℕ, phase (2 * (n + 1)) = phase (2 * n) ∧
      (depth (2 * (n + 1)) = depth (2 * n) + 1 ∧
        ((depth (2 * (n + 1)) : ℝ) : PhaseCircle) = ((depth (2 * n) : ℝ) : PhaseCircle)) ∧
      carried 1 (depth (2 * (n + 1))) = carried 1 (depth (2 * n)) + 1 ∧
      scaleAddress (depth (2 * (n + 1))) = scaleAddress (depth (2 * n)) * phi ^ 2) ∧
    (∀ k : ℕ, residue 1 (depth k) + (carried 1 (depth k) : ℝ) = depth k) ∧
    (∀ k : ℕ, (phase k = 0 ↔ Even k) ∧ (residue 1 (depth k) = 0 ↔ Even k)) ∧
    (∀ m : ℕ, carried 1 (depth (2 * m)) = (returnsTaken (2 * m) : ℤ)) :=
  ⟨the_return_is_the_forward_leg_reversed,
   fun n => ⟨(the_carry_after_the_return_leg n).1, (the_carry_after_the_forward_leg n).1,
     (the_carry_after_the_return_leg (n + 1)).1⟩,
   fun n => (the_return_undoes_the_forward_advance n).2.2.1,
   fun n => ⟨(the_outside_view n).2, (the_inside_view n).2⟩,
   one_passage_four_presentations,
   the_carry_reconstructs_the_depth,
   fun k => ⟨closes_isometrically_iff k, closes_within_the_rung_iff k⟩,
   fun m => (at_a_closure_the_carry_is_the_passage_count m).1⟩

/-! ## Axiom footprint -/

#print axioms the_return_is_the_forward_leg_reversed
#print axioms the_return_undoes_the_forward_advance
#print axioms nothing_is_erased
#print axioms one_passage_four_presentations
#print axioms closes_isometrically_iff
#print axioms closes_within_the_rung_iff
#print axioms the_registers_close_together
#print axioms at_a_closure_the_carry_is_the_passage_count
#print axioms the_return_undoes_the_forward_advance_capstone

end RET.Convergence.TheReturnUndoesTheForwardAdvance
