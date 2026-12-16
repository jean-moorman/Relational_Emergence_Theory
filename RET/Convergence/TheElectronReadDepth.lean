/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheElectronReadDepth — the epoch read from the electron lies in `(294.47, 294.50)`, its
  matter↔Planck offset in `(46.867, 46.871)`, and the cosmological constant at it in
  `(3.05, 3.12) × 10⁻¹²²`

`CalibrationPegInvariance` reads the epoch from the electron,
`dFromElectron M_P m_e a = (2π/systole) · log(M_P · amp(2/9,a)² / m_e)`, proves that at this depth the
electron is placed exactly at the matter anchor (`electron_roundtrip`), and that the cosmological constant
there is `lambdaOfDepth d = 12π · (m_e/(amp_e² · M_P))^{2π}` (`lambda_predicted_from_electron`). This
module evaluates those expressions at the measured inputs

* `electronMass = 0.51099895 × 10⁻³` GeV, `planckMass = 1.220890 × 10¹⁹` GeV (non-reduced, same units),

with the electron at generation `electronGeneration = 1`, and proves:

* **the electron is the lightest generation** — `amp(2/9,1)²` is strictly less than `amp(2/9,0)²` and
  `amp(2/9,2)²` (`electron_is_the_unique_lightest`, `electron_is_the_lightest`);
* `amp(2/9,1) ∈ (0.040327, 0.040377)` (`amp_electron_bounds`) and
  `log(M_P · amp_e² / m_e) ∈ (45.1063, 45.1089)` (`log_ratio_bounds`);
* **the electron-read depth** `dFromElectron … ∈ (294.47, 294.50)` (`electron_read_depth_tight`), so
  `∈ (294.4, 294.6)` (`electron_read_depth_bracket`), strictly below the Λ-read `294.6`
  (`electron_read_depth_below_lambda_read`), short of it by between `0.10` and `0.13`
  (`lambda_read_exceeds_electron_read`);
* **the matter↔Planck offset** at that depth `∈ (46.867, 46.871)` (`electron_read_offset_tight`), so
  `∈ (46.85, 46.89)` (`electron_read_offset_bracket`);
* **the cosmological constant** at that depth `lambdaOfDepth … ∈ (3.05, 3.12) × 10⁻¹²²`
  (`lambda_from_electron_tight`), so `∈ (3.0, 3.2) × 10⁻¹²²` (`lambda_from_electron_bracket`), and the
  same bracket for the closed form `12π · (m_e/(amp_e² · M_P))^{2π}` (`lambda_closed_form_bracket`).

The numerical inputs are `π ∈ (3.141592, 3.141593)` (`Real.pi_gt_d6`, `Real.pi_lt_d6`),
`log 2 ∈ (0.6931471803, 0.6931471808)` (`Real.log_two_gt_d9`, `Real.log_two_lt_d9`), the fourth-order
Taylor bounds on `sin`, `cos` at `1/9` (`Real.sin_bound`, `Real.cos_bound`) doubled to `2/9`, and the
logarithmic series remainder (`Real.abs_log_sub_add_sum_range_le`) at arguments within `0.2` of `1`.
0-sorry, no `native_decide`.
-/

import RET.Foundations.GroundedRoutes.Correspondences.CalibrationPegInvariance
import RET.Foundations.GroundedRoutes.Correspondences.LeptonMassScale
import RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
import RET.Convergence.MatterPlanckOffsetFromDeSitterDepth
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheElectronReadDepth

open Real
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole scaleAddress one_lt_phi)
open RET.Foundations.GroundedRoutes.Correspondences.LeptonMassScale (amp)
open RET.Foundations.GroundedRoutes.Correspondences.CalibrationPegInvariance
  (dFromElectron lambdaOfDepth lambda_predicted_from_electron)
open RET.Convergence.MatterPlanckOffsetFromDeSitterDepth (matterPlanckOffset)

/-! ## §0 — the measured inputs and the electron's generation -/

/-- The electron mass in GeV: `0.51099895 × 10⁻³`. -/
noncomputable def electronMass : ℝ := 51099895 / 10 ^ 11

/-- The (non-reduced) Planck mass in GeV: `1.220890 × 10¹⁹`. -/
noncomputable def planckMass : ℝ := 122089 * 10 ^ 14

/-- The electron's generation index. -/
def electronGeneration : ℕ := 1

theorem electronMass_pos : 0 < electronMass := by unfold electronMass; norm_num

theorem planckMass_pos : 0 < planckMass := by unfold planckMass; norm_num

/-! ## §1 — the logarithmic series, two-sided -/

/-- The logarithmic series with its remainder, as a two-sided bound on `log (1 - x)` for `|x| = a < 1`. -/
theorem log_series_bounds {x a : ℝ} (hxa : |x| = a) (ha : a < 1) (n : ℕ) :
    -(∑ i ∈ Finset.range n, x ^ (i + 1) / ((i : ℝ) + 1)) - a ^ (n + 1) / (1 - a) ≤ Real.log (1 - x) ∧
    Real.log (1 - x) ≤ -(∑ i ∈ Finset.range n, x ^ (i + 1) / ((i : ℝ) + 1)) + a ^ (n + 1) / (1 - a) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [hxa]; exact ha) n
  rw [hxa, abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-! ## §2 — the sine and cosine of the closed phase `2/9` -/

/-- `sin (1/9)` to fourth-order Taylor accuracy. -/
theorem sin_ninth_bounds :
    1 / 9 - 1 / 4374 - 5 / 629856 ≤ Real.sin (1 / 9) ∧
      Real.sin (1 / 9) ≤ 1 / 9 - 1 / 4374 + 5 / 629856 := by
  have h := Real.sin_bound (x := 1 / 9) (by rw [abs_of_pos (by norm_num)]; norm_num)
  rw [abs_of_pos (show (0 : ℝ) < 1 / 9 by norm_num), abs_le] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]

/-- `cos (1/9)` to fourth-order Taylor accuracy. -/
theorem cos_ninth_bounds :
    1 - 1 / 162 - 5 / 629856 ≤ Real.cos (1 / 9) ∧
      Real.cos (1 / 9) ≤ 1 - 1 / 162 + 5 / 629856 := by
  have h := Real.cos_bound (x := 1 / 9) (by rw [abs_of_pos (by norm_num)]; norm_num)
  rw [abs_of_pos (show (0 : ℝ) < 1 / 9 by norm_num), abs_le] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]

/-- `cos (2/9) ∈ (0.975406, 0.975414)`, from `cos (2/9) = 1 − 2 sin² (1/9)`. -/
theorem cos_phase_bounds : 0.975406 < Real.cos (2 / 9) ∧ Real.cos (2 / 9) < 0.975414 := by
  have hC : Real.cos (2 / 9) = 1 - 2 * Real.sin (1 / 9) ^ 2 := by
    rw [show (2 / 9 : ℝ) = 2 * (1 / 9) by norm_num, Real.cos_two_mul, Real.cos_sq']; ring
  obtain ⟨hs1, hs2⟩ := sin_ninth_bounds
  have h1 : Real.sin (1 / 9) ^ 2 ≤ (1 / 9 - 1 / 4374 + 5 / 629856 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hs2 2
  have h2 : (1 / 9 - 1 / 4374 - 5 / 629856 : ℝ) ^ 2 ≤ Real.sin (1 / 9) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hs1 2
  rw [hC]
  norm_num at h1 h2 ⊢
  constructor <;> linarith

/-- `sin (2/9) ∈ (0.220378, 0.220414)`, from `sin (2/9) = 2 sin (1/9) cos (1/9)`. -/
theorem sin_phase_bounds : 0.220378 < Real.sin (2 / 9) ∧ Real.sin (2 / 9) < 0.220414 := by
  have hS : Real.sin (2 / 9) = 2 * (Real.sin (1 / 9) * Real.cos (1 / 9)) := by
    rw [show (2 / 9 : ℝ) = 2 * (1 / 9) by norm_num, Real.sin_two_mul]; ring
  obtain ⟨hs1, hs2⟩ := sin_ninth_bounds
  obtain ⟨hc1, hc2⟩ := cos_ninth_bounds
  have h1 : (1 / 9 - 1 / 4374 - 5 / 629856 : ℝ) * (1 - 1 / 162 - 5 / 629856)
      ≤ Real.sin (1 / 9) * Real.cos (1 / 9) :=
    mul_le_mul hs1 hc1 (by norm_num) (by linarith)
  have h2 : Real.sin (1 / 9) * Real.cos (1 / 9)
      ≤ (1 / 9 - 1 / 4374 + 5 / 629856 : ℝ) * (1 - 1 / 162 + 5 / 629856) :=
    mul_le_mul hs2 hc2 (by linarith) (by norm_num)
  rw [hS]
  norm_num at h1 h2 ⊢
  constructor <;> linarith

/-! ## §3 — the three amplitudes at the closed phase -/

/-- Generation `0`: `amp(2/9,0) = 1 + √2 cos(2/9)`. -/
theorem amp_zero_eq : amp (2 / 9) 0 = 1 + Real.sqrt 2 * Real.cos (2 / 9) := by
  unfold amp; simp

/-- Generation `1`: `amp(2/9,1) = 1 − √2 cos(2/9)/2 − √2 √3 sin(2/9)/2`. -/
theorem amp_one_eq :
    amp (2 / 9) 1 = 1 - Real.sqrt 2 * Real.cos (2 / 9) / 2
      - Real.sqrt 2 * Real.sqrt 3 * Real.sin (2 / 9) / 2 := by
  unfold amp
  have harg : (2 / 9 : ℝ) + 2 * π * ((1 : ℕ) : ℝ) / 3 = 2 / 9 + (π - π / 3) := by push_cast; ring
  rw [harg, Real.cos_add, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  ring

/-- Generation `2`: `amp(2/9,2) = 1 − √2 cos(2/9)/2 + √2 √3 sin(2/9)/2`. -/
theorem amp_two_eq :
    amp (2 / 9) 2 = 1 - Real.sqrt 2 * Real.cos (2 / 9) / 2
      + Real.sqrt 2 * Real.sqrt 3 * Real.sin (2 / 9) / 2 := by
  unfold amp
  have harg : (2 / 9 : ℝ) + 2 * π * ((2 : ℕ) : ℝ) / 3 = (2 / 9 + π / 3) + π := by push_cast; ring
  rw [harg, Real.cos_add_pi, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring

theorem sqrt_two_bounds : (1.41421356 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41421357 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem sqrt_three_bounds : (1.7320508 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.7320509 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- **The electron amplitude: `amp(2/9,1) ∈ (0.040327, 0.040377)`.** -/
theorem amp_electron_bounds : 0.040327 < amp (2 / 9) 1 ∧ amp (2 / 9) 1 < 0.040377 := by
  obtain ⟨hC1, hC2⟩ := cos_phase_bounds
  obtain ⟨hS1, hS2⟩ := sin_phase_bounds
  obtain ⟨h21, h22⟩ := sqrt_two_bounds
  obtain ⟨h31, h32⟩ := sqrt_three_bounds
  have hP1 : (1.41421356 : ℝ) * 0.975406 < Real.sqrt 2 * Real.cos (2 / 9) :=
    mul_lt_mul'' h21 hC1 (by norm_num) (by norm_num)
  have hP2 : Real.sqrt 2 * Real.cos (2 / 9) < (1.41421357 : ℝ) * 0.975414 :=
    mul_lt_mul'' h22 hC2 (Real.sqrt_nonneg _) (by linarith)
  have hR1 : (1.41421356 : ℝ) * 1.7320508 < Real.sqrt 2 * Real.sqrt 3 :=
    mul_lt_mul'' h21 h31 (by norm_num) (by norm_num)
  have hR2 : Real.sqrt 2 * Real.sqrt 3 < (1.41421357 : ℝ) * 1.7320509 :=
    mul_lt_mul'' h22 h32 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hQ1 : (1.41421356 : ℝ) * 1.7320508 * 0.220378
      < Real.sqrt 2 * Real.sqrt 3 * Real.sin (2 / 9) :=
    mul_lt_mul'' hR1 hS1 (by norm_num) (by norm_num)
  have hQ2 : Real.sqrt 2 * Real.sqrt 3 * Real.sin (2 / 9)
      < (1.41421357 : ℝ) * 1.7320509 * 0.220414 :=
    mul_lt_mul'' hR2 hS2 (by positivity) (by linarith)
  rw [amp_one_eq]
  constructor <;> norm_num at hP1 hP2 hQ1 hQ2 ⊢ <;> linarith

/-! ## §4 — the electron is the lightest generation -/

/-- **The electron's amplitude² is strictly the least of the three.** -/
theorem electron_is_the_unique_lightest :
    ∀ a < 3, a ≠ electronGeneration → amp (2 / 9) electronGeneration ^ 2 < amp (2 / 9) a ^ 2 := by
  intro a ha hne
  obtain ⟨hA1, hA2⟩ := amp_electron_bounds
  have hpos : (0 : ℝ) ≤ amp (2 / 9) 1 := by linarith
  have hC := cos_phase_bounds.1
  have hS := sin_phase_bounds.1
  show amp (2 / 9) 1 ^ 2 < amp (2 / 9) a ^ 2
  interval_cases a
  · have h0 : 1 ≤ amp (2 / 9) 0 := by
      rw [amp_zero_eq]
      have : 0 ≤ Real.sqrt 2 * Real.cos (2 / 9) :=
        mul_nonneg (Real.sqrt_nonneg _) (by linarith)
      linarith
    exact pow_lt_pow_left₀ (by linarith) hpos two_ne_zero
  · exact absurd rfl hne
  · have hQ : 0 < Real.sqrt 2 * Real.sqrt 3 * Real.sin (2 / 9) := by
      have : (0 : ℝ) < Real.sin (2 / 9) := by linarith
      positivity
    have h2 : amp (2 / 9) 1 < amp (2 / 9) 2 := by
      rw [amp_one_eq, amp_two_eq]; linarith
    exact pow_lt_pow_left₀ h2 hpos two_ne_zero

/-- **The electron is the lightest generation: `amp(2/9,1)²` is the least of the three.** -/
theorem electron_is_the_lightest :
    ∀ a < 3, amp (2 / 9) electronGeneration ^ 2 ≤ amp (2 / 9) a ^ 2 := by
  intro a ha
  by_cases h : a = electronGeneration
  · rw [h]
  · exact (electron_is_the_unique_lightest a ha h).le

/-! ## §5 — the logarithm of the matter ratio -/

/-- **`log(M_P · amp_e² / m_e) ∈ (45.1063, 45.1089)`.** -/
theorem log_ratio_bounds :
    45.1063 < Real.log (planckMass * amp (2 / 9) 1 ^ 2 / electronMass) ∧
      Real.log (planckMass * amp (2 / 9) 1 ^ 2 / electronMass) < 45.1089 := by
  obtain ⟨hA1, hA2⟩ := amp_electron_bounds
  have hsq1 : (0.040327 : ℝ) ^ 2 < amp (2 / 9) 1 ^ 2 :=
    pow_lt_pow_left₀ hA1 (by norm_num) two_ne_zero
  have hsq2 : amp (2 / 9) 1 ^ 2 < (0.040377 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hA2 (by linarith) two_ne_zero
  have hN1 : planckMass * (0.040327 : ℝ) ^ 2 / electronMass
      < planckMass * amp (2 / 9) 1 ^ 2 / electronMass :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsq1 planckMass_pos) electronMass_pos
  have hN2 : planckMass * amp (2 / 9) 1 ^ 2 / electronMass
      < planckMass * (0.040377 : ℝ) ^ 2 / electronMass :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsq2 planckMass_pos) electronMass_pos
  have hb1 : (2 : ℝ) ^ 65 * (10531 / 10000) < planckMass * (0.040327 : ℝ) ^ 2 / electronMass := by
    unfold planckMass electronMass; norm_num
  have hb2 : planckMass * (0.040377 : ℝ) ^ 2 / electronMass < (2 : ℝ) ^ 65 * (10558 / 10000) := by
    unfold planckMass electronMass; norm_num
  have hlog : ∀ r : ℝ, 0 < r → Real.log ((2 : ℝ) ^ 65 * r) = 65 * Real.log 2 + Real.log r := by
    intro r hr
    rw [Real.log_mul (by positivity) hr.ne', Real.log_pow]; push_cast; ring
  have hr1 := (log_series_bounds (x := -(531 / 10000)) (a := 531 / 10000)
    (by norm_num [abs_neg]) (by norm_num) 4).1
  have hr2 := (log_series_bounds (x := -(558 / 10000)) (a := 558 / 10000)
    (by norm_num [abs_neg]) (by norm_num) 4).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hr1 hr2
  norm_num at hr1 hr2
  have hl1 := Real.log_lt_log (by positivity) (hb1.trans hN1)
  have hl2 := Real.log_lt_log
    (div_pos (mul_pos planckMass_pos (pow_pos (by linarith) 2)) electronMass_pos) (hN2.trans hb2)
  rw [hlog _ (by norm_num)] at hl1 hl2
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  norm_num at l2a l2b
  constructor <;> linarith

/-! ## §6 — the systole's half, `log φ` -/

theorem phi_bounds : (1.61803395 : ℝ) < phi ∧ phi < 1.6180340 := by
  have h1 : (2.2360679 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 5 < (2.2360680 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold phi
  constructor <;> linarith

/-- **`log φ ∈ (0.48121178, 0.48121185)`.** -/
theorem log_phi_bounds : (0.48121178 : ℝ) < Real.log phi ∧ Real.log phi < 0.48121185 := by
  obtain ⟨hp1, hp2⟩ := phi_bounds
  have hlog : ∀ r : ℝ, 0 < r → Real.log (2 * r) = Real.log 2 + Real.log r := by
    intro r hr; rw [Real.log_mul (by norm_num) hr.ne']
  have hl1 : Real.log (2 * (161803395 / 200000000)) < Real.log phi :=
    Real.log_lt_log (by norm_num) (by norm_num at hp1 ⊢; linarith)
  have hl2 : Real.log phi < Real.log (2 * (16180340 / 20000000)) :=
    Real.log_lt_log (by linarith [one_lt_phi]) (by norm_num at hp2 ⊢; linarith)
  rw [hlog _ (by norm_num)] at hl1 hl2
  have hr1 := (log_series_bounds (x := 38196605 / 200000000) (a := 38196605 / 200000000)
    (by norm_num [abs_of_pos]) (by norm_num) 10).1
  have hr2 := (log_series_bounds (x := 3819660 / 20000000) (a := 3819660 / 20000000)
    (by norm_num [abs_of_pos]) (by norm_num) 10).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hr1 hr2
  norm_num at hr1 hr2 hl1 hl2
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  norm_num at l2a l2b
  constructor <;> linarith

/-! ## §7 — the electron-read depth and its offset -/

/-- The electron-read depth is `π · log(M_P · amp_e² / m_e) / log φ`. -/
theorem electron_read_depth_eq :
    dFromElectron planckMass electronMass electronGeneration
      = π * Real.log (planckMass * amp (2 / 9) 1 ^ 2 / electronMass) / Real.log phi := by
  have hlp : Real.log phi ≠ 0 := (Real.log_pos one_lt_phi).ne'
  show (2 * π / systole) * Real.log (planckMass * amp (2 / 9) 1 ^ 2 / electronMass) = _
  unfold systole
  field_simp

/-- **The electron-read depth: `dFromElectron M_P m_e 1 ∈ (294.47, 294.50)`.** -/
theorem electron_read_depth_tight :
    294.47 < dFromElectron planckMass electronMass electronGeneration ∧
      dFromElectron planckMass electronMass electronGeneration < 294.50 := by
  obtain ⟨hL1, hL2⟩ := log_ratio_bounds
  obtain ⟨hp1, hp2⟩ := log_phi_bounds
  have hlp : 0 < Real.log phi := by linarith
  have hπ1 : (3.141592 : ℝ) * 45.1063
      < π * Real.log (planckMass * amp (2 / 9) 1 ^ 2 / electronMass) :=
    mul_lt_mul'' Real.pi_gt_d6 hL1 (by norm_num) (by norm_num)
  have hπ2 : π * Real.log (planckMass * amp (2 / 9) 1 ^ 2 / electronMass)
      < (3.141593 : ℝ) * 45.1089 :=
    mul_lt_mul'' Real.pi_lt_d6 hL2 Real.pi_pos.le (by linarith)
  rw [electron_read_depth_eq]
  constructor
  · rw [lt_div_iff₀ hlp]; norm_num at hπ1 ⊢; linarith
  · rw [div_lt_iff₀ hlp]; norm_num at hπ2 ⊢; linarith

/-- **The electron-read depth lies in `(294.4, 294.6)`.** -/
theorem electron_read_depth_bracket :
    294.4 < dFromElectron planckMass electronMass electronGeneration ∧
      dFromElectron planckMass electronMass electronGeneration < 294.6 := by
  obtain ⟨h1, h2⟩ := electron_read_depth_tight
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

/-- **The electron-read depth is strictly below the Λ-read `294.6`.** -/
theorem electron_read_depth_below_lambda_read :
    dFromElectron planckMass electronMass electronGeneration < 294.6 :=
  electron_read_depth_bracket.2

/-- **The Λ-read `294.6` exceeds the electron-read depth by between `0.10` and `0.13`.** -/
theorem lambda_read_exceeds_electron_read :
    0.10 < 294.6 - dFromElectron planckMass electronMass electronGeneration ∧
      294.6 - dFromElectron planckMass electronMass electronGeneration < 0.13 := by
  obtain ⟨h1, h2⟩ := electron_read_depth_tight
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

/-- The matter↔Planck offset at the electron-read depth is `log(M_P · amp_e² / m_e) / (2 log φ)`. -/
theorem electron_read_offset_eq :
    matterPlanckOffset (dFromElectron planckMass electronMass electronGeneration)
      = Real.log (planckMass * amp (2 / 9) 1 ^ 2 / electronMass) / (2 * Real.log phi) := by
  have hlp : Real.log phi ≠ 0 := (Real.log_pos one_lt_phi).ne'
  rw [electron_read_depth_eq]
  unfold matterPlanckOffset
  field_simp

/-- **The matter↔Planck offset at the electron-read depth lies in `(46.867, 46.871)`.** -/
theorem electron_read_offset_tight :
    46.867 < matterPlanckOffset (dFromElectron planckMass electronMass electronGeneration) ∧
      matterPlanckOffset (dFromElectron planckMass electronMass electronGeneration) < 46.871 := by
  obtain ⟨hL1, hL2⟩ := log_ratio_bounds
  obtain ⟨hp1, hp2⟩ := log_phi_bounds
  have hlp : 0 < 2 * Real.log phi := by linarith
  rw [electron_read_offset_eq]
  constructor
  · rw [lt_div_iff₀ hlp]; norm_num at hL1 ⊢; linarith
  · rw [div_lt_iff₀ hlp]; norm_num at hL2 ⊢; linarith

/-- **The matter↔Planck offset at the electron-read depth lies in `(46.85, 46.89)`.** -/
theorem electron_read_offset_bracket :
    46.85 < matterPlanckOffset (dFromElectron planckMass electronMass electronGeneration) ∧
      matterPlanckOffset (dFromElectron planckMass electronMass electronGeneration) < 46.89 := by
  obtain ⟨h1, h2⟩ := electron_read_offset_tight
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

/-! ## §8 — the cosmological constant at the electron-read depth -/

/-- The cosmological constant at the electron-read depth is `12π · exp(−2π · log(M_P · amp_e² / m_e))`. -/
theorem lambda_at_electron_read_eq :
    lambdaOfDepth (dFromElectron planckMass electronMass electronGeneration)
      = 12 * π * Real.exp (-(2 * π * Real.log (planckMass * amp (2 / 9) 1 ^ 2 / electronMass))) := by
  have hlp : Real.log phi ≠ 0 := (Real.log_pos one_lt_phi).ne'
  unfold lambdaOfDepth scaleAddress
  congr 2
  rw [electron_read_depth_eq]
  unfold systole
  field_simp

set_option exponentiation.threshold 500 in
/-- **The cosmological constant at the electron-read depth lies in `(3.05, 3.12) × 10⁻¹²²`.** -/
theorem lambda_from_electron_tight :
    3.05e-122 < lambdaOfDepth (dFromElectron planckMass electronMass electronGeneration) ∧
      lambdaOfDepth (dFromElectron planckMass electronMass electronGeneration) < 3.12e-122 := by
  obtain ⟨hL1, hL2⟩ := log_ratio_bounds
  set L := Real.log (planckMass * amp (2 / 9) 1 ^ 2 / electronMass) with hLdef
  have hπ1 := Real.pi_gt_d6
  have hπ2 := Real.pi_lt_d6
  have hT1 : 2 * (3.141592 : ℝ) * 45.1063 < 2 * π * L := by
    have := mul_lt_mul'' hπ1 hL1 (by norm_num) (by norm_num); linarith
  have hT2 : 2 * π * L < 2 * (3.141593 : ℝ) * 45.1089 := by
    have := mul_lt_mul'' hπ2 hL2 Real.pi_pos.le (by linarith); linarith
  have hlog : ∀ r : ℝ, 0 < r → Real.log (r / (2 : ℝ) ^ 409) = Real.log r - 409 * Real.log 2 := by
    intro r hr
    rw [Real.log_div hr.ne' (by positivity), Real.log_pow]; push_cast; ring
  have hr1 := (log_series_bounds (x := -(70 / 1000)) (a := 70 / 1000)
    (by norm_num [abs_neg]) (by norm_num) 5).2
  have hr2 := (log_series_bounds (x := -(94 / 1000)) (a := 94 / 1000)
    (by norm_num [abs_neg]) (by norm_num) 5).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hr1 hr2
  norm_num at hr1 hr2
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  norm_num at l2a l2b
  -- the two exponentials, against `1.070 / 2⁴⁰⁹` and `1.094 / 2⁴⁰⁹`
  have he1 : (1070 / 1000 : ℝ) / 2 ^ 409 < Real.exp (-(2 * (3.141593 : ℝ) * 45.1089)) := by
    rw [← Real.log_lt_iff_lt_exp (by positivity), hlog _ (by norm_num)]
    norm_num; linarith
  have he2 : Real.exp (-(2 * (3.141592 : ℝ) * 45.1063)) < (1094 / 1000 : ℝ) / 2 ^ 409 := by
    rw [← Real.lt_log_iff_exp_lt (by positivity), hlog _ (by norm_num)]
    norm_num; linarith
  have hx1 : Real.exp (-(2 * (3.141593 : ℝ) * 45.1089)) < Real.exp (-(2 * π * L)) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hx2 : Real.exp (-(2 * π * L)) < Real.exp (-(2 * (3.141592 : ℝ) * 45.1063)) :=
    Real.exp_lt_exp.mpr (by linarith)
  rw [lambda_at_electron_read_eq]
  have hE : 0 < Real.exp (-(2 * π * L)) := Real.exp_pos _
  constructor
  · have h1 : 12 * (3.141592 : ℝ) * ((1070 / 1000 : ℝ) / 2 ^ 409)
        < 12 * π * Real.exp (-(2 * π * L)) :=
      mul_lt_mul'' (by linarith) (he1.trans hx1) (by norm_num) (by positivity)
    have h0 : (3.05e-122 : ℝ) < 12 * (3.141592 : ℝ) * ((1070 / 1000 : ℝ) / 2 ^ 409) := by norm_num
    linarith
  · have h1 : 12 * π * Real.exp (-(2 * π * L))
        < 12 * (3.141593 : ℝ) * ((1094 / 1000 : ℝ) / 2 ^ 409) :=
      mul_lt_mul'' (by linarith) (hx2.trans he2) (by positivity) hE.le
    have h0 : 12 * (3.141593 : ℝ) * ((1094 / 1000 : ℝ) / 2 ^ 409) < (3.12e-122 : ℝ) := by norm_num
    linarith

/-- **The cosmological constant at the electron-read depth lies in `(3.0, 3.2) × 10⁻¹²²`.** -/
theorem lambda_from_electron_bracket :
    3.0e-122 < lambdaOfDepth (dFromElectron planckMass electronMass electronGeneration) ∧
      lambdaOfDepth (dFromElectron planckMass electronMass electronGeneration) < 3.2e-122 := by
  obtain ⟨h1, h2⟩ := lambda_from_electron_tight
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

/-- **The closed form `12π · (m_e/(amp_e² · M_P))^{2π}` lies in `(3.05, 3.12) × 10⁻¹²²`.** It equals the
cosmological constant at the electron-read depth (`lambda_predicted_from_electron`). -/
theorem lambda_closed_form_bracket :
    3.05e-122 < 12 * π * (electronMass / (amp (2 / 9) electronGeneration ^ 2 * planckMass))
        ^ (2 * π) ∧
      12 * π * (electronMass / (amp (2 / 9) electronGeneration ^ 2 * planckMass)) ^ (2 * π)
        < 3.12e-122 := by
  have hamp : amp (2 / 9) electronGeneration ≠ 0 := by
    have := amp_electron_bounds.1
    show amp (2 / 9) 1 ≠ 0
    intro h; rw [h] at this; norm_num at this
  rw [← lambda_predicted_from_electron planckMass electronMass electronGeneration planckMass_pos
    electronMass_pos hamp]
  exact lambda_from_electron_tight

/-! ## §9 — assembled -/

/-- **The electron read on the one ruler.** At the measured `m_e` and `M_P`: the electron is the
strictly lightest generation; the epoch read from it lies in `(294.47, 294.50)`, below the Λ-read `294.6`;
its matter↔Planck offset lies in `(46.867, 46.871)`; and the cosmological constant there lies in
`(3.05, 3.12) × 10⁻¹²²`. -/
theorem the_electron_read_depth :
    (∀ a < 3, a ≠ electronGeneration →
      amp (2 / 9) electronGeneration ^ 2 < amp (2 / 9) a ^ 2) ∧
    (294.47 < dFromElectron planckMass electronMass electronGeneration ∧
      dFromElectron planckMass electronMass electronGeneration < 294.50) ∧
    (46.867 < matterPlanckOffset (dFromElectron planckMass electronMass electronGeneration) ∧
      matterPlanckOffset (dFromElectron planckMass electronMass electronGeneration) < 46.871) ∧
    (3.05e-122 < lambdaOfDepth (dFromElectron planckMass electronMass electronGeneration) ∧
      lambdaOfDepth (dFromElectron planckMass electronMass electronGeneration) < 3.12e-122) :=
  ⟨electron_is_the_unique_lightest, electron_read_depth_tight, electron_read_offset_tight,
   lambda_from_electron_tight⟩

/-! ## Axiom footprint -/

#print axioms electronMass_pos
#print axioms planckMass_pos
#print axioms log_series_bounds
#print axioms sin_ninth_bounds
#print axioms cos_ninth_bounds
#print axioms cos_phase_bounds
#print axioms sin_phase_bounds
#print axioms amp_zero_eq
#print axioms amp_one_eq
#print axioms amp_two_eq
#print axioms sqrt_two_bounds
#print axioms sqrt_three_bounds
#print axioms amp_electron_bounds
#print axioms electron_is_the_unique_lightest
#print axioms electron_is_the_lightest
#print axioms log_ratio_bounds
#print axioms phi_bounds
#print axioms log_phi_bounds
#print axioms electron_read_depth_eq
#print axioms electron_read_depth_tight
#print axioms electron_read_depth_bracket
#print axioms electron_read_depth_below_lambda_read
#print axioms lambda_read_exceeds_electron_read
#print axioms electron_read_offset_eq
#print axioms electron_read_offset_tight
#print axioms electron_read_offset_bracket
#print axioms lambda_at_electron_read_eq
#print axioms lambda_from_electron_tight
#print axioms lambda_from_electron_bracket
#print axioms lambda_closed_form_bracket
#print axioms the_electron_read_depth

end RET.Convergence.TheElectronReadDepth
