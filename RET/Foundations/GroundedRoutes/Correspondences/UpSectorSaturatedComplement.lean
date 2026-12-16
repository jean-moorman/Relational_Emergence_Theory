/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# UpSectorSaturatedComplement — the three amplitudes `1 + √3 cos(δ + 2πa/3)` of the `ℤ/3` rotation: at the
  peak of the leading amplitude the other two sum to `2 − √3`; the peak is exactly `cos δ = 1`; and the
  square readout's relative sensitivity `2/a` is unbounded while the phase→amplitude rate is bounded

## §1 — the peak

`ampLead δ = 1 + √3 cos δ` is at most `1 + √3` (`amp_le_peak`), and it is at its maximum exactly when
`cos δ = 1` (`peak_iff`), where it equals `1 + √3` (`ampLead_at_peak`). The other two amplitudes are equal
exactly when the reversal fixes the winding at `δ` (`other_two_equal_iff_reversal_fixed`, from
`ACrossedRationalDepthKeepsNoTwoPositionsAlike.a_winding_fixed_by_the_reversal_iff`), and the peak is exactly
the reversal-even reading whose leading amplitude exceeds the other two (`peak_iff_reversal_even_and_lead_above`).

## §2 — the `ℤ/3` sum and the other two

The three amplitudes sum to `3` for every `δ` (`amp_sum_three`, from `KoideZ3Rotation.z3_cos_sum`). So at
the peak the other two sum to `2 − √3` (`other_two_sum_at_peak`), which lies in `(0, 1/3)`
(`two_sub_sqrt_three_bounds`); each is `1 − √3/2` (`other_two_at_peak`), and each square is below `1/20`
(`other_two_squares_small`), while the leading square exceeds `7` (`lead_square_large`).

## §3 — rates

The phase→amplitude rate `√3 sin δ` is bounded by `√3` (`structure_rate_bounded`); the square readout
`m = a²` has relative sensitivity `2/a` (`readout_sensitivity`), unbounded as `a → 0⁺`
(`readout_unbounded`).

The peak enters every §2 statement as the hypothesis `cos δ = 1`.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Foundations.GroundedRoutes.Correspondences.KoideZ3Rotation
import RET.Convergence.ACrossedRationalDepthKeepsNoTwoPositionsAlike
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.UpSectorSaturatedComplement

open Real
open RET.Foundations.GroundedRoutes.Correspondences.KoideZ3Rotation

/-! ## §0 — the three amplitudes of the `ℤ/3` rotation -/

/-- The leading amplitude `1 + √3 cos δ`. -/
noncomputable def ampLead (δ : ℝ) : ℝ := 1 + Real.sqrt 3 * Real.cos δ

/-- The amplitude one `ℤ/3` step on, `1 + √3 cos(δ + 2π/3)`. -/
noncomputable def ampNext (δ : ℝ) : ℝ := 1 + Real.sqrt 3 * Real.cos (δ + 2 * Real.pi / 3)

/-- The amplitude two `ℤ/3` steps on, `1 + √3 cos(δ + 4π/3)`. -/
noncomputable def ampLast (δ : ℝ) : ℝ := 1 + Real.sqrt 3 * Real.cos (δ + 4 * Real.pi / 3)

/-! ## §1 — the peak -/

/-- **F — the leading amplitude is at most `1 + √3`.** -/
theorem amp_le_peak (δ : ℝ) : ampLead δ ≤ 1 + Real.sqrt 3 := by
  unfold ampLead
  have h := mul_nonneg (Real.sqrt_nonneg 3) (sub_nonneg.mpr (Real.cos_le_one δ))
  nlinarith [h]

/-- **F — at `cos δ = 1` the leading amplitude is `1 + √3`.** -/
theorem ampLead_at_peak (δ : ℝ) (hpeak : Real.cos δ = 1) : ampLead δ = 1 + Real.sqrt 3 := by
  unfold ampLead; rw [hpeak]; ring

/-- **F — the leading amplitude is at its maximum exactly when `cos δ = 1`.** -/
theorem peak_iff (δ : ℝ) : (∀ δ', ampLead δ' ≤ ampLead δ) ↔ Real.cos δ = 1 := by
  constructor
  · intro h
    have h0 := h 0
    unfold ampLead at h0
    rw [Real.cos_zero] at h0
    have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have : 1 ≤ Real.cos δ := by nlinarith
    linarith [Real.cos_le_one δ]
  · intro h δ'
    rw [ampLead_at_peak δ h]
    exact amp_le_peak δ'

/-! ## §2 — the `ℤ/3` sum and the other two -/

/-- **F — the three amplitudes sum to `3` for every `δ`.** -/
theorem amp_sum_three (δ : ℝ) : ampLead δ + ampNext δ + ampLast δ = 3 := by
  have key := z3_cos_sum δ
  unfold ampLead ampNext ampLast
  linear_combination Real.sqrt 3 * key

/-- **F — at `cos δ = 1` the other two amplitudes sum to `2 − √3`.** -/
theorem other_two_sum_at_peak (δ : ℝ) (hpeak : Real.cos δ = 1) :
    ampNext δ + ampLast δ = 2 - Real.sqrt 3 := by
  have hsum := amp_sum_three δ
  have hlead := ampLead_at_peak δ hpeak
  linarith [hsum, hlead]

/-- **F — `0 < 2 − √3 < 1/3`.** -/
theorem two_sub_sqrt_three_bounds : (0 : ℝ) < 2 - Real.sqrt 3 ∧ 2 - Real.sqrt 3 < 1 / 3 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  refine ⟨?_, ?_⟩
  · nlinarith [h3, hnn]
  · nlinarith [h3, hnn]

/-! ## §3 — at the peak, each of the other two -/

/-- **F — `cos δ = 1` gives `sin δ = 0`.** -/
theorem peak_implies_sin (δ : ℝ) (hpeak : Real.cos δ = 1) : Real.sin δ = 0 := by
  have hsq : Real.sin δ * Real.sin δ = 0 := by nlinarith [Real.sin_sq_add_cos_sq δ, hpeak]
  rcases mul_eq_zero.mp hsq with h | h <;> exact h

/-- **F — at `cos δ = 1` each of the other two amplitudes is `1 − √3/2`.** -/
theorem other_two_at_peak (δ : ℝ) (hpeak : Real.cos δ = 1) :
    ampNext δ = 1 - Real.sqrt 3 / 2 ∧ ampLast δ = 1 - Real.sqrt 3 / 2 := by
  have hsin := peak_implies_sin δ hpeak
  have c2 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have c4 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    rw [show (4 : ℝ) * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.cos_add, Real.cos_pi,
      Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  constructor
  · unfold ampNext; rw [Real.cos_add, hpeak, hsin, c2]; ring
  · unfold ampLast; rw [Real.cos_add, hpeak, hsin, c4]; ring

/-- The square readout `a ↦ a²`. -/
noncomputable def squareReadout (amp : ℝ) : ℝ := amp ^ 2

/-- **F — at `cos δ = 1` each of the other two squares is below `1/20`.** -/
theorem other_two_squares_small (δ : ℝ) (hpeak : Real.cos δ = 1) :
    squareReadout (ampNext δ) < 1 / 20 ∧ squareReadout (ampLast δ) < 1 / 20 := by
  obtain ⟨ha, hb⟩ := other_two_at_peak δ hpeak
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  unfold squareReadout
  rw [ha, hb]
  refine ⟨?_, ?_⟩ <;> nlinarith [h3, hnn]

/-- **F — at `cos δ = 1` the leading square exceeds `7`.** -/
theorem lead_square_large (δ : ℝ) (hpeak : Real.cos δ = 1) : 7 < squareReadout (ampLead δ) := by
  have hlead := ampLead_at_peak δ hpeak
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  unfold squareReadout
  rw [hlead]
  nlinarith [h3, hnn]

/-! ## §1b — the peak is the reversal-even reading with the leading amplitude above the other two -/

/-- **F — the other two amplitudes differ by `−3 sin δ`.** -/
theorem ampNext_sub_ampLast (δ : ℝ) : ampNext δ - ampLast δ = -3 * Real.sin δ := by
  unfold ampNext ampLast
  have c2 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have s2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have c4 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    rw [show (4 : ℝ) * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.cos_add, Real.cos_pi,
      Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have s4 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show (4 : ℝ) * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.sin_add, Real.cos_pi,
      Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  rw [Real.cos_add, Real.cos_add, c2, s2, c4, s4]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  linear_combination (-(Real.sin δ)) * h3

/-- **F — THE OTHER TWO AMPLITUDES ARE EQUAL EXACTLY WHEN THE REVERSAL FIXES THE WINDING AT `δ`.** -/
theorem other_two_equal_iff_reversal_fixed (δ : ℝ) :
    ampNext δ = ampLast δ ↔
      (starRingEnd ℂ) (Complex.exp ((δ : ℂ) * Complex.I)) = Complex.exp ((δ : ℂ) * Complex.I) := by
  rw [RET.Convergence.ACrossedRationalDepthKeepsNoTwoPositionsAlike.a_winding_fixed_by_the_reversal_iff,
    ← sub_eq_zero, ampNext_sub_ampLast]
  constructor <;> intro h <;> linarith

/-- **F — THE PEAK IS THE REVERSAL-EVEN READING WHOSE LEADING AMPLITUDE EXCEEDS THE OTHER TWO.** -/
theorem peak_iff_reversal_even_and_lead_above (δ : ℝ) :
    Real.cos δ = 1 ↔ (ampNext δ = ampLast δ ∧ ampNext δ < ampLead δ) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro h
    obtain ⟨ha, hb⟩ := other_two_at_peak δ h
    refine ⟨by rw [ha, hb], ?_⟩
    rw [ha, ampLead_at_peak δ h]; linarith
  · rintro ⟨heq, hlt⟩
    have hsin : Real.sin δ = 0 := by
      have := ampNext_sub_ampLast δ; rw [heq, sub_self] at this; linarith
    have hc : Real.cos δ = 1 ∨ Real.cos δ = -1 := by
      have := Real.sin_sq_add_cos_sq δ
      rw [hsin] at this
      have : (Real.cos δ - 1) * (Real.cos δ + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    rcases hc with hc | hc
    · exact hc
    · exfalso
      have hlead : ampLead δ = 1 - Real.sqrt 3 := by unfold ampLead; rw [hc]; ring
      have hsum := amp_sum_three δ
      have : ampNext δ = 1 + Real.sqrt 3 / 2 := by rw [hlead] at hsum; linarith
      rw [this, hlead] at hlt; linarith

#print axioms other_two_equal_iff_reversal_fixed
#print axioms peak_iff_reversal_even_and_lead_above

/-! ## §4 — rates -/

/-- **F — the phase→amplitude rate `√3 sin δ` is bounded by `√3`.** -/
theorem structure_rate_bounded (δ : ℝ) : |Real.sqrt 3 * Real.sin δ| ≤ Real.sqrt 3 := by
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)]
  have hs : |Real.sin δ| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin δ, Real.sin_le_one δ⟩
  nlinarith [mul_nonneg (Real.sqrt_nonneg 3) (sub_nonneg.mpr hs)]

/-- **F — the square readout's relative sensitivity is `2/a`.** -/
theorem readout_sensitivity (a : ℝ) (ha : a ≠ 0) : (2 * a) / a ^ 2 = 2 / a := by
  field_simp

/-- **F — for every bound there is a positive amplitude whose relative sensitivity `2/a` exceeds it.** -/
theorem readout_unbounded : ∀ B : ℝ, ∃ a : ℝ, 0 < a ∧ B < 2 / a := by
  intro B
  refine ⟨1 / (|B| + 1), by positivity, ?_⟩
  have key : 2 / (1 / (|B| + 1)) = 2 * (|B| + 1) := by rw [one_div, div_inv_eq_mul]
  rw [key]
  nlinarith [le_abs_self B, abs_nonneg B]

/-! ## §5 — capstones -/

/-- **F (capstone) — at `cos δ = 1` the leading amplitude is at its maximum, the other two sum to `2 − √3`, and `0 < 2 − √3 < 1/3`.** -/
theorem other_two_of_peak (δ : ℝ) (hpeak : Real.cos δ = 1) :
    (∀ δ', ampLead δ' ≤ ampLead δ) ∧
      ampNext δ + ampLast δ = 2 - Real.sqrt 3 ∧
      (0 < 2 - Real.sqrt 3 ∧ 2 - Real.sqrt 3 < 1 / 3) := by
  refine ⟨?_, other_two_sum_at_peak δ hpeak, two_sub_sqrt_three_bounds⟩
  intro δ'
  rw [ampLead_at_peak δ hpeak]
  exact amp_le_peak δ'

/-- **F — the phase→amplitude rate is bounded and the square readout's relative sensitivity is unbounded.** -/
theorem rates_bounded_and_readout_unbounded :
    (∀ δ, |Real.sqrt 3 * Real.sin δ| ≤ Real.sqrt 3) ∧
      (∀ B : ℝ, ∃ a : ℝ, 0 < a ∧ B < 2 / a) :=
  ⟨structure_rate_bounded, readout_unbounded⟩

#print axioms other_two_of_peak
#print axioms peak_iff
#print axioms rates_bounded_and_readout_unbounded
#print axioms amp_sum_three
#print axioms other_two_sum_at_peak
#print axioms other_two_squares_small
#print axioms readout_unbounded

end RET.Foundations.GroundedRoutes.Correspondences.UpSectorSaturatedComplement
