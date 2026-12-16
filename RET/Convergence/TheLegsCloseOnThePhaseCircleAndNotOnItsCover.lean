/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheLegsCloseOnThePhaseCircleAndNotOnItsCover — a step registers the legs' closure exactly when it is
  the half-turn, whose order is the closing length; no step on the double cover over the half-turn
  registers it, and the cover lift distinguishes the completed passage from its start; so the least
  registered closure is one passage, winding `1`, of energy `π` under every winding reading, and the
  cover closure is two passages, four times that energy

## §1 — registering the closure

A step `z` of the phase circle **registers the legs' closure** when `k • z = 0` holds exactly when a
traversal of `k` legs returns (`RegistersTheClosure`). This holds exactly at `z = half`
(`registers_iff_half`, from `TheLandingsAreThePassageCount.the_legs_phase_step_is_forced`), and the
order of `half` is the closing length `2` (`addOrderOf_half`).

## §2 — the cover does not register it

A step `w` with `dbl w = half` has order `4` (`TheFourPiIsTheEnergyOfTheTwoLegClosure.cover_step_addOrderOf`),
so it does not register the closure (`no_cover_step_registers`): at two legs the traversal has returned
but `2 • w ≠ 0`. The cover lift after the closing length is non-zero while the traversal and the phase
have returned (`the_cover_distinguishes_the_completed_passage`).

## §3 — the least registered closure and its energy

On the registering circle the traversal closes after `k` legs exactly when `closingLength ∣ k`
(`registered_closure_iff`); at the closing length the depth is `1` (one passage). For every winding
reading — the winding readings are the forward lines of the winding views readings
(`TheEnergyIsTheSelfCompositionOfTheViewsContent.the_forward_line_of_a_winding_views_reading_is_a_winding_reading`,
`every_winding_reading_is_a_forward_line`, cited by name) — the energy of that winding is `π`
(`least_registered_closure_energy`), and the cover closure,
`passagesInCoverClosure = 2` passages, has energy four times it
(`cover_closure_is_four_least_closures`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheFourPiIsTheEnergyOfTheTwoLegClosure
import Mathlib

namespace RET.Convergence.TheLegsCloseOnThePhaseCircleAndNotOnItsCover

open Real
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)
open RET.Convergence.RotationFlowEigenvalue (PhaseCircle)
open RET.Convergence.TheLegsForceTheDoubling (legSwap traversal_closes_iff_even two_legs_close)
open RET.Convergence.ThePassageCountIsTheReturnCount (depth)
open RET.Convergence.TheLandingsAreThePassageCount
  (the_legs_phase_step_is_forced phase phase_eq_zero_iff)
open RET.Convergence.PhaseCircleDoubleCoverSqrt (dbl half half_add_half half_ne_zero)
open RET.Convergence.TheFourPiIsTheEnergyOfTheTwoLegClosure
  (closingLength closingLength_eq_two closes_iff_closingLength_dvd coverLift coverLift_eq_zero_iff
   cover_step_addOrderOf onTheDeck unit_energy passagesInCoverClosure passagesInCoverClosure_eq_two
   depth_closingLength)
open RET.Convergence.TheCircleForcesTheWindingReading (WindingReading)
open RET.Convergence.TheWindingEnergyIsTheBridgeSquared (energy the_energy_is_quadratic)

/-! ## §1 — registering the closure -/

/-- A step `z` of the phase circle **registers the legs' closure**: its `k`-fold iterate vanishes exactly
when a traversal of `k` legs returns. -/
def RegistersTheClosure (z : PhaseCircle) : Prop :=
  ∀ k : ℕ, k • z = 0 ↔ legSwap^[k] Leg.forward = Leg.forward

/-- **F — a step registers the closure exactly when it is the half-turn.** -/
theorem registers_iff_half (z : PhaseCircle) : RegistersTheClosure z ↔ z = half :=
  the_legs_phase_step_is_forced z

/-- **F — the half-turn's order is the closing length.** -/
theorem addOrderOf_half : addOrderOf half = closingLength := by
  rw [closingLength_eq_two, addOrderOf_eq_iff (by norm_num)]
  refine ⟨by rw [two_nsmul]; exact half_add_half, fun m hm hm0 => ?_⟩
  interval_cases m
  rw [one_nsmul]; exact half_ne_zero

/-! ## §2 — the cover does not register it -/

/-- **F — NO STEP ON THE COVER OVER THE HALF-TURN REGISTERS THE CLOSURE.** -/
theorem no_cover_step_registers (w : PhaseCircle) (hw : dbl w = half) : ¬ RegistersTheClosure w := by
  intro h
  have h2 : (2 : ℕ) • w = 0 := (h 2).mpr (two_legs_close _)
  have hd := addOrderOf_dvd_of_nsmul_eq_zero h2
  rw [cover_step_addOrderOf w hw] at hd
  norm_num at hd

/-- **F — THE COVER DISTINGUISHES THE COMPLETED PASSAGE FROM ITS START.** After the closing length the
traversal has returned and the phase is `0`, while the cover lift is not `0`. -/
theorem the_cover_distinguishes_the_completed_passage :
    legSwap^[closingLength] Leg.forward = Leg.forward ∧ phase closingLength = 0 ∧
      coverLift closingLength ≠ 0 := by
  rw [closingLength_eq_two]
  refine ⟨two_legs_close _, (phase_eq_zero_iff 2).mpr even_two, ?_⟩
  rw [Ne, coverLift_eq_zero_iff]
  norm_num

/-! ## §3 — the least registered closure and its energy -/

/-- **F — on the registering circle the traversal closes exactly at multiples of the closing length**,
and there the half-turn's iterate vanishes. -/
theorem registered_closure_iff (k : ℕ) :
    (k • half = 0 ↔ legSwap^[k] Leg.forward = Leg.forward) ∧
    (legSwap^[k] Leg.forward = Leg.forward ↔ closingLength ∣ k) :=
  ⟨(registers_iff_half half).mpr rfl k, closes_iff_closingLength_dvd k Leg.forward⟩

/-- **F — THE LEAST REGISTERED CLOSURE IS ONE PASSAGE, OF ENERGY `π` UNDER EVERY WINDING READING.** -/
theorem least_registered_closure_energy {μ : ℝ →+ ℝ} {R : ℝ → ℝ → ℝ} (h : WindingReading μ R) :
    depth closingLength = 1 ∧ energy (onTheDeck μ) 1 = π :=
  ⟨depth_closingLength, unit_energy h⟩

/-- **F — the cover closure is two passages, of four times that energy.** -/
theorem cover_closure_is_four_least_closures (μ : ℝ →+ ℝ) :
    passagesInCoverClosure = 2 ∧
    energy (onTheDeck μ) (passagesInCoverClosure : ℤ) = 4 * energy (onTheDeck μ) 1 := by
  refine ⟨passagesInCoverClosure_eq_two, ?_⟩
  rw [the_energy_is_quadratic, passagesInCoverClosure_eq_two]
  push_cast
  ring

/-! ## §4 — capstone -/

/-- **F (capstone) — the legs close on the phase circle and not on its cover.**
(i) A step registers the legs' closure exactly when it is the half-turn, whose order is the closing length.
(ii) No step on the cover over the half-turn registers it; after the closing length the traversal and the
phase have returned and the cover lift has not.
(iii) The least registered closure is one passage; under every winding reading its energy is `π`, and the
cover closure is two passages, of four times that energy. -/
theorem the_legs_close_on_the_phase_circle_and_not_on_its_cover :
    (∀ z : PhaseCircle, RegistersTheClosure z ↔ z = half) ∧
    addOrderOf half = closingLength ∧
    (∀ w : PhaseCircle, dbl w = half → ¬ RegistersTheClosure w) ∧
    (legSwap^[closingLength] Leg.forward = Leg.forward ∧ phase closingLength = 0 ∧
      coverLift closingLength ≠ 0) ∧
    depth closingLength = 1 ∧
    (∀ (μ : ℝ →+ ℝ) (R : ℝ → ℝ → ℝ), WindingReading μ R →
      energy (onTheDeck μ) 1 = π ∧
      energy (onTheDeck μ) (passagesInCoverClosure : ℤ) = 4 * energy (onTheDeck μ) 1) :=
  ⟨registers_iff_half, addOrderOf_half, no_cover_step_registers,
   the_cover_distinguishes_the_completed_passage, depth_closingLength,
   fun μ _ h => ⟨unit_energy h, (cover_closure_is_four_least_closures μ).2⟩⟩

/-! ## Axiom footprint -/

#print axioms registers_iff_half
#print axioms addOrderOf_half
#print axioms no_cover_step_registers
#print axioms the_cover_distinguishes_the_completed_passage
#print axioms registered_closure_iff
#print axioms least_registered_closure_energy
#print axioms cover_closure_is_four_least_closures
#print axioms the_legs_close_on_the_phase_circle_and_not_on_its_cover

end RET.Convergence.TheLegsCloseOnThePhaseCircleAndNotOnItsCover
