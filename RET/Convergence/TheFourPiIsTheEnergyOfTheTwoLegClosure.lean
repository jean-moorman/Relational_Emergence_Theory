/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheFourPiIsTheEnergyOfTheTwoLegClosure — the two-leg closure is one turn, of energy `π`; the least
  closure on the double cover is four legs, two passages, winding `2`, of energy `4π`; one cover
  closure per view of the ambient sums to `12π = universalK`

## §1 — the closing length, computed

A traversal of the arrow's legs steps by `legSwap` (`TheLegsForceTheDoubling.successor_is_legSwap`).
`closingLength` is the least positive `k` with `legSwap^[k] l = l` for every leg `l`. It is computed by
`Nat.find`, not supplied, and it equals `2` (`closingLength_eq_two`). A traversal of `k` legs closes
exactly when `closingLength ∣ k` (`closes_iff_closingLength_dvd`).

## §2 — the energy of a winding, read through the forced winding reading

A winding reading `WindingReading μ R` (`TheCircleForcesTheWindingReading`) has a first-order reading
`μ : ℝ →+ ℝ` of the cover; restricted to the deck `ℤ` it is `onTheDeck μ : ℤ →+ ℝ`, and the energy of a
winding is `TheWindingEnergyIsTheBridgeSquared.energy`. (The winding readings are the forward lines of the
winding views readings:
`TheEnergyIsTheSelfCompositionOfTheViewsContent.every_winding_reading_is_a_forward_line`, cited by name.)
The unit winding has energy `π` (`unit_energy`,
from `the_energy_is_pi`) and the winding `n` has energy `n² π` (`energy_of_winding`); winding `2` has
energy `4π` (`energy_of_winding_two`).

## §3 — the two-leg closure is one turn

After `closingLength` legs the depth is `1` and the phase is `0` (`TheLandingsAreThePassageCount`): the
two-leg closure is the unit winding, read at `μ (depth closingLength)² = π`
(`two_leg_closure_is_one_turn`).

## §4 — the double cover: the least closure is four legs

A leg's step `z` on the phase circle, characterised by closing exactly with the legs, is `half`
(`the_legs_phase_step_is_forced`), so any real lift `t` of it has `2t` odd (`leg_lift_is_half_odd`).
The depth halved, read on the circle, is `coverLift k`; it lies over the phase: `dbl (coverLift k) =
phase k` (`dbl_coverLift`). A step `w` on the cover over the half-turn (`dbl w = half`) has additive
order `4` (`cover_step_addOrderOf`), whichever of the two lifts it is. `coverClosingLength`, the least
positive `k` with `coverLift k = 0`, is computed by `Nat.find` and equals `4`
(`coverClosingLength_eq_four`); the cover closes at `k` exactly when `coverClosingLength ∣ k`
(`cover_closes_iff_dvd`). At two legs the lift is `half`, the other sheet, where the fundamental
character reads `−1`, and its image under `dbl` is `0` (`two_legs_lift_to_the_other_sheet`).

## §5 — the energy of the cover closure

The passages in the least cover closure are `coverClosingLength / closingLength = 2`, which is also the
depth after `coverClosingLength` legs (`passagesInCoverClosure_eq_two`,
`passagesInCoverClosure_eq_depth`). Their winding has energy `4π` (`spinor_closure_energy`), which is
`cardyExponentCoeff 24`; at unit scale the reading at that depth is `e^{−4π}`
(`the_cover_closure_is_read_at_minus_four_pi`).

## §6 — one cover closure per view

The ambient has three views (`TheAmbientsViewsAreTheOtherThreeVertices.viewCount_eq`). Summing the cover
closure energy over the views gives `12π`, which is `universalK` (`K_from_view_spinor_closures`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheCircleForcesTheWindingReading
import RET.Convergence.TheLegsForceTheDoubling
import RET.Convergence.TheLandingsAreThePassageCount
import RET.Convergence.PhaseCircleDoubleCoverSqrt
import RET.Convergence.TheDeSitterConstantIsTheAmbientsOwnContent
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheFourPiIsTheEnergyOfTheTwoLegClosure

open Real
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)
open RET.Convergence.RotationFlowEigenvalue (PhaseCircle)
open RET.Convergence.TheLegsForceTheDoubling
  (legSwap minimal_closing_traversal two_legs_close traversal_closes_iff_even)
open RET.Convergence.ThePassageCountIsTheReturnCount (depth depth_eq)
open RET.Convergence.TheLandingsAreThePassageCount
  (phase phase_eq_zero_iff phase_is_the_depth_on_the_circle the_legs_phase_step_is_forced)
open RET.Convergence.PhaseCircleDoubleCoverSqrt
  (dbl half half_add_half half_ne_zero coe_eq_half_iff deckτ deckτ_character_sign)
open RET.Convergence.TheCircleForcesTheWindingReading (WindingReading the_energy_is_pi)
open RET.Convergence.TheWindingEnergyIsTheBridgeSquared (energy the_energy_is_quadratic)
open RET.Convergence.TheDeSitterConstantIsTheAmbientsOwnContent (universalK universalK_eq_12pi)
open RET.Convergence.TheAmbientsViewsAreTheOtherThreeVertices (views viewCount_eq)
open RET.Convergence.NFactorCardyEInvariant (cardyExponentCoeff cardyExponentCoeff_24)

/-! ## §1 — the closing length, computed -/

/-- **F — some positive length closes every leg.** -/
theorem exists_closing_length : ∃ k : ℕ, 0 < k ∧ ∀ l : Leg, legSwap^[k] l = l :=
  ⟨2, two_pos, two_legs_close⟩

open Classical in
/-- The **closing length**: the least positive number of legs after which every leg returns to
itself. -/
noncomputable def closingLength : ℕ := Nat.find exists_closing_length

/-- **F — the closing length is two.** -/
theorem closingLength_eq_two : closingLength = 2 := by
  classical
  unfold closingLength
  rw [Nat.find_eq_iff]
  refine ⟨⟨two_pos, two_legs_close⟩, fun n hn hcl => ?_⟩
  have := minimal_closing_traversal n hcl.1 Leg.forward (hcl.2 Leg.forward)
  omega

/-- **F — a traversal closes exactly when the closing length divides its length.** -/
theorem closes_iff_closingLength_dvd (k : ℕ) (l : Leg) :
    legSwap^[k] l = l ↔ closingLength ∣ k := by
  rw [traversal_closes_iff_even, closingLength_eq_two, even_iff_two_dvd]

/-! ## §2 — the energy of a winding -/

/-- The first-order reading of the cover, restricted to the deck `ℤ`. -/
noncomputable def onTheDeck (μ : ℝ →+ ℝ) : ℤ →+ ℝ := μ.comp (Int.castAddHom ℝ)

theorem onTheDeck_apply (μ : ℝ →+ ℝ) (n : ℤ) : onTheDeck μ n = μ (n : ℝ) := rfl

section
variable {μ : ℝ →+ ℝ} {R : ℝ → ℝ → ℝ}

/-- **F — the unit winding has energy `π`.** -/
theorem unit_energy (h : WindingReading μ R) : energy (onTheDeck μ) 1 = π := by
  unfold energy
  rw [onTheDeck_apply, Int.cast_one]
  exact the_energy_is_pi h

/-- **F — the winding `n` has energy `n² π`.** -/
theorem energy_of_winding (h : WindingReading μ R) (n : ℤ) :
    energy (onTheDeck μ) n = (n : ℝ) ^ 2 * π := by
  rw [the_energy_is_quadratic, unit_energy h]
  ring

/-- **F — the winding `2` has energy `4π`.** -/
theorem energy_of_winding_two (h : WindingReading μ R) : energy (onTheDeck μ) 2 = 4 * π := by
  rw [energy_of_winding h]
  norm_num

end

/-! ## §3 — the two-leg closure is one turn -/

/-- **F — the depth after the closing length is `1`.** -/
theorem depth_closingLength : depth closingLength = 1 := by
  rw [closingLength_eq_two, depth_eq]
  norm_num

/-- **F — THE TWO-LEG CLOSURE IS ONE TURN.** After `closingLength` legs the depth is `1` and the phase
is `0`; the first-order reading of that depth, squared, is `π`, the energy of the unit winding. -/
theorem two_leg_closure_is_one_turn {μ : ℝ →+ ℝ} {R : ℝ → ℝ → ℝ} (h : WindingReading μ R) :
    depth closingLength = 1 ∧ phase closingLength = 0 ∧
    μ (depth closingLength) ^ 2 = π ∧ energy (onTheDeck μ) 1 = π := by
  refine ⟨depth_closingLength, ?_, ?_, unit_energy h⟩
  · rw [phase_eq_zero_iff, closingLength_eq_two]
    exact even_two
  · rw [depth_closingLength]
    exact the_energy_is_pi h

/-! ## §4 — the double cover: the least closure is four legs -/

/-- **F — a real lift of the leg's phase step has odd double.** A translation `z` of the circle that
closes exactly with the legs is `half`, so any `t : ℝ` lifting it has `2t = 2n + 1`. -/
theorem leg_lift_is_half_odd (z : PhaseCircle)
    (hz : ∀ k : ℕ, k • z = 0 ↔ legSwap^[k] Leg.forward = Leg.forward)
    (t : ℝ) (ht : (t : PhaseCircle) = z) : ∃ n : ℤ, 2 * t = 2 * n + 1 := by
  rw [(the_legs_phase_step_is_forced z).mp hz, coe_eq_half_iff] at ht
  obtain ⟨n, hn⟩ := ht
  exact ⟨n, by rw [hn]; ring⟩

/-- The **cover lift after `k` legs**: the depth halved, read on the circle. -/
noncomputable def coverLift (k : ℕ) : PhaseCircle := ((depth k / 2 : ℝ) : PhaseCircle)

/-- **F — the cover lift lies over the phase.** `dbl (coverLift k) = phase k`. -/
theorem dbl_coverLift (k : ℕ) : dbl (coverLift k) = phase k := by
  unfold dbl coverLift
  rw [← AddCircle.coe_add, phase_is_the_depth_on_the_circle]
  congr 1
  ring

/-- **F — a step on the cover over the half-turn has order four**, whichever lift it is. -/
theorem cover_step_addOrderOf (w : PhaseCircle) (hw : dbl w = half) : addOrderOf w = 4 := by
  have h2 : (2 : ℕ) • w = half := by rw [two_nsmul]; exact hw
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact half_ne_zero (by rw [← hw]; unfold dbl; rw [add_zero])
  rw [addOrderOf_eq_iff (by norm_num)]
  refine ⟨?_, fun m hm hm0 => ?_⟩
  · rw [show (4 : ℕ) = 2 + 2 from rfl, add_nsmul, h2, half_add_half]
  · interval_cases m
    · rwa [one_nsmul]
    · rw [h2]; exact half_ne_zero
    · rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, h2, one_nsmul]
      intro h3
      have hwh : w = half := by
        have := eq_neg_of_add_eq_zero_right h3
        rw [this, neg_eq_of_add_eq_zero_left half_add_half]
      rw [hwh] at hw
      unfold dbl at hw
      rw [half_add_half] at hw
      exact half_ne_zero hw.symm

/-- **F — the cover lift is `0` exactly at a multiple of four legs.** -/
theorem coverLift_eq_zero_iff (k : ℕ) : coverLift k = 0 ↔ 4 ∣ k := by
  unfold coverLift
  rw [depth_eq, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    rw [zsmul_eq_mul, mul_one] at hn
    have h : ((4 * n : ℤ) : ℝ) = ((k : ℤ) : ℝ) := by push_cast; linarith
    have h' : 4 * n = (k : ℤ) := by exact_mod_cast h
    omega
  · rintro ⟨m, rfl⟩
    exact ⟨m, by rw [zsmul_eq_mul, mul_one, Int.cast_natCast]; push_cast; ring⟩

/-- **F — some positive number of legs closes on the cover.** -/
theorem exists_cover_closing_length : ∃ k : ℕ, 0 < k ∧ coverLift k = 0 :=
  ⟨4, by norm_num, (coverLift_eq_zero_iff 4).mpr dvd_rfl⟩

open Classical in
/-- The **cover closing length**: the least positive number of legs after which the cover lift
returns to `0`. -/
noncomputable def coverClosingLength : ℕ := Nat.find exists_cover_closing_length

/-- **F — THE LEAST CLOSURE ON THE COVER IS FOUR LEGS.** -/
theorem coverClosingLength_eq_four : coverClosingLength = 4 := by
  classical
  unfold coverClosingLength
  rw [Nat.find_eq_iff]
  refine ⟨⟨by norm_num, (coverLift_eq_zero_iff 4).mpr dvd_rfl⟩, fun n hn hcl => ?_⟩
  have := (coverLift_eq_zero_iff n).mp hcl.2
  have := Nat.le_of_dvd hcl.1 this
  omega

/-- **F — the cover closes exactly when the cover closing length divides the leg count.** -/
theorem cover_closes_iff_dvd (k : ℕ) : coverLift k = 0 ↔ coverClosingLength ∣ k := by
  rw [coverLift_eq_zero_iff, coverClosingLength_eq_four]

/-- **F — TWO LEGS LIFT TO THE OTHER SHEET.** At the closing length the cover lift is `half`, where the
fundamental character reads `−1`, and `dbl` carries it to `0`. -/
theorem two_legs_lift_to_the_other_sheet :
    coverLift closingLength = half ∧ fourier 1 half = -1 ∧ dbl (coverLift closingLength) = 0 := by
  have hl : coverLift closingLength = half := by
    unfold coverLift half
    rw [depth_closingLength]
  refine ⟨hl, ?_, by rw [hl]; exact half_add_half⟩
  have := deckτ_character_sign 0
  unfold deckτ at this
  rwa [zero_add, fourier_eval_zero] at this

/-! ## §5 — the energy of the cover closure -/

/-- The **passages in the least cover closure**: its legs divided by the closing length. -/
noncomputable def passagesInCoverClosure : ℕ := coverClosingLength / closingLength

/-- **F — the least cover closure is two passages.** -/
theorem passagesInCoverClosure_eq_two : passagesInCoverClosure = 2 := by
  unfold passagesInCoverClosure
  rw [coverClosingLength_eq_four, closingLength_eq_two]

/-- **F — the passage count of the cover closure is its depth.** -/
theorem passagesInCoverClosure_eq_depth :
    (passagesInCoverClosure : ℝ) = depth coverClosingLength := by
  rw [passagesInCoverClosure_eq_two, coverClosingLength_eq_four, depth_eq]
  norm_num

section
variable {μ : ℝ →+ ℝ} {R : ℝ → ℝ → ℝ}

/-- **F — THE COVER CLOSURE HAS ENERGY `4π`.** The winding of the least cover closure, its passage
count, has energy `4π`. -/
theorem spinor_closure_energy (h : WindingReading μ R) :
    energy (onTheDeck μ) (passagesInCoverClosure : ℤ) = 4 * π := by
  rw [passagesInCoverClosure_eq_two]
  exact energy_of_winding_two h

/-- **F — it is the first-order reading of the cover closure's depth, squared.** -/
theorem spinor_closure_energy_eq_depth_reading (μ : ℝ →+ ℝ) :
    energy (onTheDeck μ) (passagesInCoverClosure : ℤ) = μ (depth coverClosingLength) ^ 2 := by
  unfold energy
  rw [onTheDeck_apply, ← passagesInCoverClosure_eq_depth]
  rfl

/-- **F — per cover closure, the energy is `cardyExponentCoeff 24`.** -/
theorem spinor_closure_energy_eq_cardyExponentCoeff (h : WindingReading μ R) :
    energy (onTheDeck μ) (passagesInCoverClosure : ℤ) = cardyExponentCoeff 24 := by
  rw [spinor_closure_energy h, cardyExponentCoeff_24]

/-- **F — at unit scale the reading at the cover closure's depth is `e^{−4π}`.** -/
theorem the_cover_closure_is_read_at_minus_four_pi (h : WindingReading μ R) :
    R 1 (depth coverClosingLength) = Real.exp (-(4 * π)) ∧
    Real.log (R 1 (depth coverClosingLength)) = -(4 * π) := by
  have hl : Real.log (R 1 (depth coverClosingLength)) = -(4 * π) := by
    rw [h.energy_is_the_bridge_squared, ← spinor_closure_energy_eq_depth_reading,
      spinor_closure_energy h]
  refine ⟨?_, hl⟩
  rw [← hl, Real.exp_log (h.positive 1 _)]

/-! ## §6 — one cover closure per view -/

/-- **F — one cover closure per view of the ambient: the energies sum to `12π`, which is
`universalK`.** -/
theorem K_from_view_spinor_closures (h : WindingReading μ R) :
    ∑ _T ∈ views, energy (onTheDeck μ) (passagesInCoverClosure : ℤ) = 12 * π ∧
    ∑ _T ∈ views, energy (onTheDeck μ) (passagesInCoverClosure : ℤ) = universalK := by
  have h12 : ∑ _T ∈ views, energy (onTheDeck μ) (passagesInCoverClosure : ℤ) = 12 * π := by
    rw [Finset.sum_const, viewCount_eq, nsmul_eq_mul, spinor_closure_energy h]
    push_cast
    ring
  exact ⟨h12, by rw [h12, universalK_eq_12pi]⟩

end

/-! ## §7 — capstone -/

/-- **F (capstone) — the `4π` is the energy of the least cover closure.**

(i) The least positive length closing every leg is `2`; after it the depth is `1` and the phase `0`, and
for every winding reading the unit winding has energy `π`.
(ii) At two legs the cover lift is `half`, where the fundamental character reads `−1`; the least positive
number of legs closing on the cover is `4`, two passages, whose count is the depth there.
(iii) For every winding reading that winding has energy `4π = cardyExponentCoeff 24`, the reading at the
cover closure's depth at unit scale is `e^{−4π}`, and one cover closure per view sums to
`12π = universalK`. -/
theorem the_four_pi_is_the_energy_of_the_cover_closure :
    closingLength = 2 ∧ depth closingLength = 1 ∧ phase closingLength = 0 ∧
    coverLift closingLength = half ∧ fourier 1 half = -1 ∧
    coverClosingLength = 4 ∧ passagesInCoverClosure = 2 ∧
    (passagesInCoverClosure : ℝ) = depth coverClosingLength ∧
    (∀ (μ : ℝ →+ ℝ) (R : ℝ → ℝ → ℝ), WindingReading μ R →
      energy (onTheDeck μ) 1 = π ∧
      energy (onTheDeck μ) (passagesInCoverClosure : ℤ) = 4 * π ∧
      energy (onTheDeck μ) (passagesInCoverClosure : ℤ) = cardyExponentCoeff 24 ∧
      R 1 (depth coverClosingLength) = Real.exp (-(4 * π)) ∧
      ∑ _T ∈ views, energy (onTheDeck μ) (passagesInCoverClosure : ℤ) = 12 * π ∧
      ∑ _T ∈ views, energy (onTheDeck μ) (passagesInCoverClosure : ℤ) = universalK) := by
  obtain ⟨hd, hp, -, -⟩ := two_leg_closure_is_one_turn
    RET.Convergence.TheCircleForcesTheWindingReading.a_winding_reading_exists
  exact ⟨closingLength_eq_two, hd, hp, two_legs_lift_to_the_other_sheet.1,
    two_legs_lift_to_the_other_sheet.2.1, coverClosingLength_eq_four, passagesInCoverClosure_eq_two,
    passagesInCoverClosure_eq_depth,
    fun _ _ h => ⟨unit_energy h, spinor_closure_energy h,
      spinor_closure_energy_eq_cardyExponentCoeff h,
      (the_cover_closure_is_read_at_minus_four_pi h).1,
      (K_from_view_spinor_closures h).1, (K_from_view_spinor_closures h).2⟩⟩

/-! ## Axiom footprint -/

#print axioms exists_closing_length
#print axioms closingLength_eq_two
#print axioms closes_iff_closingLength_dvd
#print axioms unit_energy
#print axioms energy_of_winding
#print axioms energy_of_winding_two
#print axioms depth_closingLength
#print axioms two_leg_closure_is_one_turn
#print axioms leg_lift_is_half_odd
#print axioms dbl_coverLift
#print axioms cover_step_addOrderOf
#print axioms coverLift_eq_zero_iff
#print axioms coverClosingLength_eq_four
#print axioms cover_closes_iff_dvd
#print axioms two_legs_lift_to_the_other_sheet
#print axioms passagesInCoverClosure_eq_two
#print axioms passagesInCoverClosure_eq_depth
#print axioms spinor_closure_energy
#print axioms spinor_closure_energy_eq_depth_reading
#print axioms spinor_closure_energy_eq_cardyExponentCoeff
#print axioms the_cover_closure_is_read_at_minus_four_pi
#print axioms K_from_view_spinor_closures
#print axioms the_four_pi_is_the_energy_of_the_cover_closure

end RET.Convergence.TheFourPiIsTheEnergyOfTheTwoLegClosure
