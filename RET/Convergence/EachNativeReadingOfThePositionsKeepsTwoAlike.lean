/-
Copyright (c) 2026 RET program. GPL-3.0.

# EachNativeReadingOfThePositionsKeepsTwoAlike — the squared amplitude ratio `(r/s)²` of a reading of
  the three positions, read from its sums, is `6 Σ f² / (Σ f)² − 2 = 4 N(f) / (Σ f)²` with `N` the
  Eisenstein form; computed on the readings the shipped structure supplies — the carried passage, the
  relating's body point, the legs-carried weights, a single position, and the reading the
  three-position exchange carries to itself — it is `1`, `1`, `1/4`, `4` and `4 − 2√3`, and each of
  these readings keeps two positions alike, so `sin 3δ = 0`; and no nonzero rational reading has
  `3 Σ f² = 2 (Σ f)²`

## §1 — the ratio from the sums

`ampSq f := 6 Σ f² / (Σ f)² − 2`. For `pairReading s r δ` with `s ≠ 0` it is `(r/s)²`
(`ampSq_pairReading`), and `ampSq f · (Σ f)² = 4 eis f`, `eis f = Σ f² − f₀f₁ − f₁f₂ − f₂f₀`
(`ampSq_eq_eis`). From the spread and the even cubic, `cos 3δ` is read off the reading
(`cos_three_delta_from_the_reading`).

## §2 — the carried passage

`TheGranularCouplingCarriesTheLegsOnTheirPositions.carriedLegs p` is the reading
`(systole·p, systole·(1 − p), 0)` carried onto the positions (`carriedLegs_is_a_carried_reading`). Its
ratio is `4 − 12 p (1 − p)` (`the_passage_ratio`), at least `1`, and `1` exactly at `p = ½`
(`the_passage_ratio_least_iff_weld`). If reversing every cell is the ends' exchange on the ruler, the
split is `½` (`TheThreeLivesWithinTheRung.reversal_is_the_ends_exchange_iff_half`), the ratio is `1`,
and the two legs' positions read alike (`the_passage_at_the_forced_split`).

## §3 — the relating's body point

`pureQ 0 1 t` is the relating's point (`TheBodyIsTheOrbitOfARelatingsPoint`); its reading
`(0, 1, t)` has ratio `6(1 + t²)/(1 + t)² − 2` (`the_body_point_ratio`). The `jH`–`kH` exchange carries
`body t` into itself exactly at `t = 1`
(`ThePositionsAreTheAnticommutingUnits.swapJK_preserves_the_body_iff`); there the ratio is `1`
(`the_body_point_at_the_forced_parameter`).

## §4 — the weights, a single position, the exchange-fixed reading

  * the legs-carried weights of `D, S, B` (`TheRankIsTheNumberOfLegsCarried.views_weights`) are
    `(1, 1, 2)`, ratio `1/4` (`the_weights_reading`);
  * a single position `(1, 0, 0)` has ratio `4` (`the_single_position_reading`);
  * `exch f b := (1/√3) Σ_a f a · w^(a·b)`, `w = exp(−2πi/3)` (`w_eq_exp`, `w_cube`), carries a real
    reading to itself exactly when `f 1 = f 2` and `f 0 = (1 + √3) f 1`
    (`exch_fixed_iff`); the reading `(1 + √3, 1, 1)` has ratio `4 − 2√3`
    (`the_exchange_fixed_reading`).

For any presentation `pairReading s r δ` of these readings with `r ≥ 0`, `cos 3δ` is `−1` for
`(1, 1, 0)` and `(0, 1, 1)`, and `1` for `(1, 1, 2)`, `(1, 0, 0)` and `(1 + √3, 1, 1)`
(`native_readings_cos_three_delta`). Each keeps two positions alike, so `sin 3δ = 0`
(`each_native_reading_keeps_two_alike`).

## §5 — the doubled Eisenstein cone

`2 (a² − ab + b²) = c²` has only the zero integer point (`no_point_on_the_doubled_eisenstein_cone`), by
descent through `ZMod 2`. So `3 Σ x² = 2 (Σ x)²` has no nonzero integer point
(`no_integer_reading_on_the_cone`), none rational (`no_rational_reading_on_the_cone`), and no reading
with rational entries and nonzero sum has `ampSq = 2` (`no_rational_reading_has_ratio_two`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheCollectivePhaseIsTheAngleOfTheEvenAndOddCubics
import RET.Convergence.TheGranularCouplingCarriesTheLegsOnTheirPositions
import RET.Convergence.TheThreeLivesWithinTheRung
import RET.Convergence.TheRankIsTheNumberOfLegsCarried
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.EachNativeReadingOfThePositionsKeepsTwoAlike

open Real
open RET.Convergence.TheThreePositionReadingIsASingletAndARotatingPair
  (pairReading pair_sums the_pair_amplitude_is_the_spread carryTriple cos_two_pi_div_three
   sin_two_pi_div_three)
open RET.Convergence.TheCollectivePhaseIsTheAngleOfTheEvenAndOddCubics
  (mean evenCubic oddCubic the_even_cubic mean_pairReading two_alike_iff_sin_three_delta)
open RET.Convergence.TheGranularCouplingCarriesTheLegsOnTheirPositions (carriedLegs carry)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (systole systole_pos)
open RET.Convergence.ThePositionsAreTheAnticommutingUnits (pureQ body swapJK swapJK_preserves_the_body_iff)
open RET.Convergence.TheRankIsTheNumberOfLegsCarried (wt2 views_weights)
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds (Cell rev ends)
open RET.Convergence.TheThreeLivesWithinTheRung (span reversal_is_the_ends_exchange_iff_half)
open RET.Convergence.RHConverterFixedPointAssembly (feScale)

/-! ## §1 — the ratio from the sums -/

/-- The **squared amplitude ratio** read from the sums. -/
noncomputable def ampSq (f : Fin 3 → ℝ) : ℝ :=
  6 * (f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2) / (f 0 + f 1 + f 2) ^ 2 - 2

/-- The **Eisenstein form** of a reading. -/
def eis (f : Fin 3 → ℝ) : ℝ := f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 - f 0 * f 1 - f 1 * f 2 - f 2 * f 0

/-- **F — on a pair reading the ratio from the sums is `(r/s)²`.** -/
theorem ampSq_pairReading (s r δ : ℝ) (hs : s ≠ 0) : ampSq (pairReading s r δ) = (r / s) ^ 2 := by
  unfold ampSq
  rw [(pair_sums s r δ).1, (pair_sums s r δ).2]
  field_simp
  ring

/-- **F — the ratio times the sum squared is four times the Eisenstein form.** -/
theorem ampSq_eq_eis (f : Fin 3 → ℝ) (hS : f 0 + f 1 + f 2 ≠ 0) :
    ampSq f * (f 0 + f 1 + f 2) ^ 2 = 4 * eis f := by
  unfold ampSq eis
  field_simp
  ring

/-- **F — `cos 3δ` is read off the reading**: with `R > 0` the root of two thirds of the spread,
`r = R` and `cos 3δ = evenCubic f / ((3/4) R³)`. -/
theorem cos_three_delta_from_the_reading (f : Fin 3 → ℝ) (s r δ : ℝ) (hr : 0 ≤ r)
    (hf : f = pairReading s r δ) (R : ℝ) (hR : 0 < R)
    (hspread : 2 / 3 * ((f 0 - mean f) ^ 2 + (f 1 - mean f) ^ 2 + (f 2 - mean f) ^ 2) = R ^ 2) :
    r = R ∧ Real.cos (3 * δ) = evenCubic f / (3 / 4 * R ^ 3) := by
  subst hf
  rw [mean_pairReading] at hspread
  have h1 := the_pair_amplitude_is_the_spread s r δ
  have hsq : r ^ 2 = R ^ 2 := by rw [h1, hspread]
  have hrR : r = R := by nlinarith [sq_nonneg (r - R), sq_nonneg (r + R)]
  refine ⟨hrR, ?_⟩
  rw [the_even_cubic, hrR]
  have : (0 : ℝ) < 3 / 4 * R ^ 3 := by positivity
  field_simp

/-- The presentation of a reading as a pair reading exists, with nonzero singlet when the sum is
nonzero. -/
theorem presentation_with_singlet (f : Fin 3 → ℝ) (hS : f 0 + f 1 + f 2 ≠ 0) :
    ∃ s r δ : ℝ, 0 ≤ r ∧ s ≠ 0 ∧ f = pairReading s r δ := by
  obtain ⟨s, r, δ, hr, hf⟩ :=
    RET.Convergence.TheThreePositionReadingIsASingletAndARotatingPair.every_reading_is_a_pair_reading f
  refine ⟨s, r, δ, hr, ?_, hf⟩
  intro h0
  apply hS
  have := (pair_sums s r δ).1
  rw [← hf, h0] at this
  linarith

/-- **F — for any presentation with nonzero singlet the ratio is `ampSq f`.** -/
theorem ratio_of_any_presentation (f : Fin 3 → ℝ) (s r δ : ℝ) (hs : s ≠ 0)
    (hf : f = pairReading s r δ) : (r / s) ^ 2 = ampSq f := by
  rw [hf, ampSq_pairReading s r δ hs]

/-! ## §2 — the carried passage -/

/-- **F — the carried passage is the reading `(systole·p, systole·(1 − p), 0)` carried onto the
positions.** -/
theorem carriedLegs_is_a_carried_reading (p : ℝ) :
    carriedLegs p = carryTriple ![systole * p, systole * (1 - p), 0] := by
  simp [carriedLegs, carry, carryTriple]

/-- **F — THE PASSAGE'S RATIO IS `4 − 12 p (1 − p)`.** -/
theorem the_passage_ratio (p : ℝ) :
    ampSq ![systole * p, systole * (1 - p), 0] = 4 - 12 * p * (1 - p) := by
  have hs : systole ≠ 0 := systole_pos.ne'
  unfold ampSq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have : systole * p + systole * (1 - p) + 0 = systole := by ring
  rw [this]
  field_simp
  ring

/-- **F — it is at least `1`, and `1` exactly at `p = ½`.** -/
theorem the_passage_ratio_least_iff_weld (p : ℝ) :
    1 ≤ ampSq ![systole * p, systole * (1 - p), 0] ∧
    (ampSq ![systole * p, systole * (1 - p), 0] = 1 ↔ p = 1 / 2) := by
  rw [the_passage_ratio]
  refine ⟨by nlinarith [sq_nonneg (2 * p - 1)], ?_⟩
  constructor
  · intro h
    have : (2 * p - 1) ^ 2 = 0 := by nlinarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  · rintro rfl; norm_num

/-- **F — AT THE FORCED SPLIT the ratio is `1` and the two legs' positions read alike.** -/
theorem the_passage_at_the_forced_split (p : ℝ) (hp : 0 ≤ p)
    (hrev : ∀ c : Cell, span p (rev c) = feScale '' span p c) :
    p = 1 / 2 ∧ ampSq ![systole * p, systole * (1 - p), 0] = 1 ∧
    (![systole * p, systole * (1 - p), 0] : Fin 3 → ℝ) 0 = ![systole * p, systole * (1 - p), 0] 1 := by
  have h := (reversal_is_the_ends_exchange_iff_half p hp).mp hrev
  refine ⟨h, (the_passage_ratio_least_iff_weld p).2.2 h, ?_⟩
  subst h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-! ## §3 — the relating's body point -/

/-- **F — the body point's reading `(0, 1, t)` has ratio `6(1 + t²)/(1 + t)² − 2`.** -/
theorem the_body_point_ratio (t : ℝ) :
    ampSq ![0, 1, t] = 6 * (1 + t ^ 2) / (1 + t) ^ 2 - 2 := by
  unfold ampSq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  congr 2 <;> ring

/-- **F — at the parameter where the `jH`–`kH` exchange keeps the body, the ratio is `1`.** -/
theorem the_body_point_at_the_forced_parameter (t : ℝ) (ht : 0 < t)
    (hkeep : ∀ x ∈ body t, swapJK x ∈ body t) : t = 1 ∧ ampSq ![0, 1, t] = 1 := by
  have h := (swapJK_preserves_the_body_iff t ht).mp hkeep
  refine ⟨h, ?_⟩
  subst h
  rw [the_body_point_ratio]; norm_num

/-! ## §4 — the weights, a single position, the exchange-fixed reading -/

/-- **F — the legs-carried weights of `D, S, B` are `(1, 1, 2)`, ratio `1/4`.** -/
theorem the_weights_reading :
    (![(wt2 (ends .D) : ℝ), (wt2 (ends .S) : ℝ), (wt2 (ends .B) : ℝ)] : Fin 3 → ℝ) = ![1, 1, 2] ∧
    ampSq ![1, 1, 2] = 1 / 4 := by
  obtain ⟨-, hD, hS, hB⟩ := views_weights
  refine ⟨?_, ?_⟩
  · rw [hD, hS, hB]; norm_num
  · unfold ampSq; simp; norm_num

/-- **F — a single position `(1, 0, 0)` has ratio `4`.** -/
theorem the_single_position_reading : ampSq ![1, 0, 0] = 4 := by
  unfold ampSq; simp; norm_num

/-- `exp(−2πi/3)`. -/
noncomputable def w : ℂ := ⟨-(1 / 2), -(Real.sqrt 3 / 2)⟩

theorem sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- **F — `w = exp(−2πi/3)`.** -/
theorem w_eq_exp : w = Complex.exp (((-(2 * π / 3) : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, cos_two_pi_div_three]; rfl
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, sin_two_pi_div_three]; rfl

theorem w_sq : w ^ 2 = ⟨-(1 / 2), Real.sqrt 3 / 2⟩ := by
  apply Complex.ext <;> simp [sq, w, Complex.mul_re, Complex.mul_im] <;> nlinarith [sqrt3_sq]

/-- **F — `w³ = 1`.** -/
theorem w_cube : w ^ 3 = 1 := by
  rw [pow_succ, w_sq]
  apply Complex.ext <;> simp [w, Complex.mul_re, Complex.mul_im] <;> nlinarith [sqrt3_sq]

theorem w_four : w ^ 4 = w := by rw [pow_succ, w_cube, one_mul]

/-- The **three-position exchange**: a reading integrated against the readout characters. -/
noncomputable def exch (f : Fin 3 → ℝ) (b : Fin 3) : ℂ :=
  ((1 / Real.sqrt 3 : ℝ) : ℂ) * ∑ a : Fin 3, (f a : ℂ) * w ^ (a.val * b.val)

theorem sum_zero (f : Fin 3 → ℝ) : ∑ a : Fin 3, (f a : ℂ) * w ^ (a.val * (0 : Fin 3).val) =
    (f 0 : ℂ) + (f 1 : ℂ) + (f 2 : ℂ) := by
  rw [Fin.sum_univ_three]; simp

theorem sum_one (f : Fin 3 → ℝ) : ∑ a : Fin 3, (f a : ℂ) * w ^ (a.val * (1 : Fin 3).val) =
    (f 0 : ℂ) + (f 1 : ℂ) * w + (f 2 : ℂ) * w ^ 2 := by
  rw [Fin.sum_univ_three]; simp

theorem sum_two (f : Fin 3 → ℝ) : ∑ a : Fin 3, (f a : ℂ) * w ^ (a.val * (2 : Fin 3).val) =
    (f 0 : ℂ) + (f 1 : ℂ) * w ^ 2 + (f 2 : ℂ) * w := by
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, pow_zero, mul_one, one_mul]
  rw [show (2 * 2 : ℕ) = 4 from rfl, w_four]

theorem exch_zero (f : Fin 3 → ℝ) :
    exch f 0 = ⟨(f 0 + f 1 + f 2) / Real.sqrt 3, 0⟩ := by
  unfold exch; rw [sum_zero]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im] <;> ring

theorem exch_one (f : Fin 3 → ℝ) :
    exch f 1 = ⟨(f 0 - f 1 / 2 - f 2 / 2) / Real.sqrt 3, (f 2 - f 1) / 2⟩ := by
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  unfold exch; rw [sum_one, w_sq]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, w] <;> field_simp <;> ring

theorem exch_two (f : Fin 3 → ℝ) :
    exch f 2 = ⟨(f 0 - f 1 / 2 - f 2 / 2) / Real.sqrt 3, (f 1 - f 2) / 2⟩ := by
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  unfold exch; rw [sum_two, w_sq]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, w] <;> field_simp <;> ring

/-- **F — THE EXCHANGE CARRIES A REAL READING TO ITSELF EXACTLY WHEN `f 1 = f 2` AND
`f 0 = (1 + √3) f 1`.** -/
theorem exch_fixed_iff (f : Fin 3 → ℝ) :
    (∀ b : Fin 3, exch f b = (f b : ℂ)) ↔ f 1 = f 2 ∧ f 0 = (1 + Real.sqrt 3) * f 1 := by
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have h3sq := sqrt3_sq
  constructor
  · intro h
    have h1 := h 1
    rw [exch_one] at h1
    have hre := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    simp only [Complex.ofReal_re, Complex.ofReal_im] at hre him
    have e12 : f 1 = f 2 := by linarith
    refine ⟨e12, ?_⟩
    rw [← e12] at hre
    field_simp at hre
    linarith
  · rintro ⟨e12, e0⟩ b
    fin_cases b
    · show exch f 0 = (f 0 : ℂ)
      rw [exch_zero]
      apply Complex.ext
      · simp only [Complex.ofReal_re]
        show (f 0 + f 1 + f 2) / Real.sqrt 3 = f 0
        rw [← e12, e0]; field_simp; linear_combination (-(f 1)) * h3sq
      · simp
    · show exch f 1 = (f 1 : ℂ)
      rw [exch_one]
      apply Complex.ext
      · simp only [Complex.ofReal_re]
        show (f 0 - f 1 / 2 - f 2 / 2) / Real.sqrt 3 = f 1
        rw [← e12, e0]; field_simp; ring
      · simp only [Complex.ofReal_im]; show (f 2 - f 1) / 2 = 0; rw [e12]; ring
    · show exch f 2 = (f 2 : ℂ)
      rw [exch_two]
      apply Complex.ext
      · simp only [Complex.ofReal_re]
        show (f 0 - f 1 / 2 - f 2 / 2) / Real.sqrt 3 = f 2
        rw [← e12, e0]; field_simp; ring
      · simp only [Complex.ofReal_im]; show (f 1 - f 2) / 2 = 0; rw [e12]; ring

/-- **F — the exchange-fixed reading `(1 + √3, 1, 1)` has ratio `4 − 2√3`.** -/
theorem the_exchange_fixed_reading :
    (∀ b : Fin 3, exch ![1 + Real.sqrt 3, 1, 1] b = ((![1 + Real.sqrt 3, 1, 1] b : ℝ) : ℂ)) ∧
    ampSq ![1 + Real.sqrt 3, 1, 1] = 4 - 2 * Real.sqrt 3 := by
  refine ⟨(exch_fixed_iff _).2 ⟨rfl, by simp⟩, ?_⟩
  unfold ampSq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have h3 := sqrt3_sq
  have hpos : (0 : ℝ) < 1 + Real.sqrt 3 + 1 + 1 := by positivity
  field_simp
  nlinarith [h3]

/-- **F — `cos 3δ` FOR THE NATIVE READINGS.** For any presentation with `r ≥ 0`: `−1` for `(1, 1, 0)`
and `(0, 1, 1)`; `1` for `(1, 1, 2)`, `(1, 0, 0)` and `(1 + √3, 1, 1)`. -/
theorem native_readings_cos_three_delta (s r δ : ℝ) (hr : 0 ≤ r) :
    (![1, 1, 0] = pairReading s r δ → Real.cos (3 * δ) = -1) ∧
    (![0, 1, 1] = pairReading s r δ → Real.cos (3 * δ) = -1) ∧
    (![1, 1, 2] = pairReading s r δ → Real.cos (3 * δ) = 1) ∧
    (![1, 0, 0] = pairReading s r δ → Real.cos (3 * δ) = 1) ∧
    (![1 + Real.sqrt 3, 1, 1] = pairReading s r δ → Real.cos (3 * δ) = 1) := by
  refine ⟨fun hf => ?_, fun hf => ?_, fun hf => ?_, fun hf => ?_, fun hf => ?_⟩
  · have := (cos_three_delta_from_the_reading _ s r δ hr hf (2 / 3) (by norm_num)
      (by simp [mean]; norm_num)).2
    rw [this]; simp [evenCubic, mean]; norm_num
  · have := (cos_three_delta_from_the_reading _ s r δ hr hf (2 / 3) (by norm_num)
      (by simp [mean]; norm_num)).2
    rw [this]; simp [evenCubic, mean]; norm_num
  · have := (cos_three_delta_from_the_reading _ s r δ hr hf (2 / 3) (by norm_num)
      (by simp [mean]; norm_num)).2
    rw [this]; simp [evenCubic, mean]; norm_num
  · have := (cos_three_delta_from_the_reading _ s r δ hr hf (2 / 3) (by norm_num)
      (by simp [mean]; norm_num)).2
    rw [this]; simp [evenCubic, mean]; norm_num
  · have h3 := sqrt3_sq
    have h3p : (0 : ℝ) < Real.sqrt 3 := by positivity
    have h6 : Real.sqrt 3 ^ 6 = 27 := by
      rw [show Real.sqrt 3 ^ 6 = (Real.sqrt 3 ^ 2) ^ 3 by ring, h3]; norm_num
    set g : Fin 3 → ℝ := ![1 + Real.sqrt 3, 1, 1] with hg
    have d0 : g 0 - mean g = 2 * Real.sqrt 3 / 3 := by simp [hg, mean]; ring
    have d1 : g 1 - mean g = -(Real.sqrt 3 / 3) := by simp [hg, mean]; ring
    have d2 : g 2 - mean g = -(Real.sqrt 3 / 3) := by simp [hg, mean]; ring
    have hsp : 2 / 3 * ((g 0 - mean g) ^ 2 + (g 1 - mean g) ^ 2 + (g 2 - mean g) ^ 2) =
        (2 / Real.sqrt 3) ^ 2 := by
      rw [d0, d1, d2]; field_simp; nlinarith [h3]
    have := (cos_three_delta_from_the_reading g s r δ hr hf (2 / Real.sqrt 3) (by positivity) hsp).2
    rw [this]
    unfold evenCubic
    rw [d0, d1, d2]
    field_simp
    nlinarith [h6]

/-- **F — EACH NATIVE READING KEEPS TWO POSITIONS ALIKE**, so for any presentation with `r ≠ 0`,
`sin 3δ = 0`. -/
theorem each_native_reading_keeps_two_alike (s r δ : ℝ) (hr : r ≠ 0)
    (hf : pairReading s r δ = ![1, 1, 0] ∨ pairReading s r δ = ![0, 1, 1] ∨
      pairReading s r δ = ![1, 1, 2] ∨ pairReading s r δ = ![1, 0, 0] ∨
      pairReading s r δ = ![1 + Real.sqrt 3, 1, 1]) :
    Real.sin (3 * δ) = 0 := by
  apply (two_alike_iff_sin_three_delta s r δ hr).mp
  rcases hf with h | h | h | h | h <;> rw [h] <;> simp

/-! ## §5 — the doubled Eisenstein cone -/

theorem zmod_two_sq : ∀ x : ZMod 2, x ^ 2 = 0 → x = 0 := by decide

theorem zmod_two_eis : ∀ x y : ZMod 2, x ^ 2 - x * y + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide

theorem even_of_zmod (a : ℤ) (h : (a : ZMod 2) = 0) : ∃ a', a = 2 * a' := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  obtain ⟨a', ha⟩ := h
  exact ⟨a', by push_cast at ha; exact ha⟩

/-- **F — `2 (a² − ab + b²) = c²` HAS ONLY THE ZERO INTEGER POINT.** -/
theorem no_point_on_the_doubled_eisenstein_cone :
    ∀ n : ℕ, ∀ a b c : ℤ, a.natAbs + b.natAbs + c.natAbs ≤ n →
      2 * (a ^ 2 - a * b + b ^ 2) = c ^ 2 → a = 0 ∧ b = 0 ∧ c = 0 := by
  intro n
  induction n with
  | zero =>
      intro a b c hn _
      refine ⟨?_, ?_, ?_⟩ <;> omega
  | succ n ih =>
      intro a b c hn h
      have hc2 : (c : ZMod 2) = 0 := by
        apply zmod_two_sq
        have := congrArg (fun z : ℤ => (z : ZMod 2)) h
        push_cast at this
        rw [← this, show (2 : ZMod 2) = 0 from rfl, zero_mul]
      obtain ⟨c', rfl⟩ := even_of_zmod c hc2
      have h' : a ^ 2 - a * b + b ^ 2 = 2 * c' ^ 2 := by linarith
      have hab := zmod_two_eis (a : ZMod 2) (b : ZMod 2) (by
        have := congrArg (fun z : ℤ => (z : ZMod 2)) h'
        push_cast at this
        rw [this, show (2 : ZMod 2) = 0 from rfl, zero_mul])
      obtain ⟨a', rfl⟩ := even_of_zmod a hab.1
      obtain ⟨b', rfl⟩ := even_of_zmod b hab.2
      have h'' : 2 * (a' ^ 2 - a' * b' + b' ^ 2) = c' ^ 2 := by linarith
      have hsum : a'.natAbs + b'.natAbs + c'.natAbs ≤ n := by
        have e1 : (2 * a').natAbs = 2 * a'.natAbs := by rw [Int.natAbs_mul]; rfl
        have e2 : (2 * b').natAbs = 2 * b'.natAbs := by rw [Int.natAbs_mul]; rfl
        have e3 : (2 * c').natAbs = 2 * c'.natAbs := by rw [Int.natAbs_mul]; rfl
        rw [e1, e2, e3] at hn
        omega
      obtain ⟨h1, h2, h3⟩ := ih a' b' c' hsum h''
      subst h1 h2 h3
      simp

/-- **F — `3 Σ x² = 2 (Σ x)²` HAS NO NONZERO INTEGER POINT.** -/
theorem no_integer_reading_on_the_cone (x0 x1 x2 : ℤ)
    (h : 3 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) = 2 * (x0 + x1 + x2) ^ 2) : x0 = 0 ∧ x1 = 0 ∧ x2 = 0 := by
  have hc : 2 * ((x0 - x2) ^ 2 - (x0 - x2) * (x1 - x2) + (x1 - x2) ^ 2) = (x0 + x1 + x2) ^ 2 := by
    linear_combination h
  obtain ⟨ha, hb, hs⟩ :=
    no_point_on_the_doubled_eisenstein_cone _ _ _ _ le_rfl hc
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- **F — and no nonzero rational point.** -/
theorem no_rational_reading_on_the_cone (q0 q1 q2 : ℚ)
    (h : 3 * (q0 ^ 2 + q1 ^ 2 + q2 ^ 2) = 2 * (q0 + q1 + q2) ^ 2) : q0 = 0 ∧ q1 = 0 ∧ q2 = 0 := by
  set D : ℤ := (q0.den : ℤ) * q1.den * q2.den
  have hD : (D : ℚ) ≠ 0 := by
    simp only [D]; push_cast
    have := q0.den_nz; have := q1.den_nz; have := q2.den_nz
    positivity
  have e0 : q0 * D = (q0.num * q1.den * q2.den : ℤ) := by
    simp only [D]; push_cast
    rw [← Rat.mul_den_eq_num q0]; ring
  have e1 : q1 * D = (q1.num * q0.den * q2.den : ℤ) := by
    simp only [D]; push_cast
    rw [← Rat.mul_den_eq_num q1]; ring
  have e2 : q2 * D = (q2.num * q0.den * q1.den : ℤ) := by
    simp only [D]; push_cast
    rw [← Rat.mul_den_eq_num q2]; ring
  have hz := no_integer_reading_on_the_cone (q0.num * q1.den * q2.den) (q1.num * q0.den * q2.den)
    (q2.num * q0.den * q1.den) (by
      have : (3 * ((q0 * D) ^ 2 + (q1 * D) ^ 2 + (q2 * D) ^ 2) : ℚ) =
          2 * (q0 * D + q1 * D + q2 * D) ^ 2 := by linear_combination (D : ℚ) ^ 2 * h
      rw [e0, e1, e2] at this
      exact_mod_cast this)
  obtain ⟨z0, z1, z2⟩ := hz
  refine ⟨?_, ?_, ?_⟩
  · have : q0 * D = 0 := by rw [e0, z0]; simp
    exact (mul_eq_zero.mp this).resolve_right hD
  · have : q1 * D = 0 := by rw [e1, z1]; simp
    exact (mul_eq_zero.mp this).resolve_right hD
  · have : q2 * D = 0 := by rw [e2, z2]; simp
    exact (mul_eq_zero.mp this).resolve_right hD

/-- **F — NO READING WITH RATIONAL ENTRIES AND NONZERO SUM HAS `ampSq = 2`.** -/
theorem no_rational_reading_has_ratio_two (q0 q1 q2 : ℚ) (hS : q0 + q1 + q2 ≠ 0) :
    ampSq ![(q0 : ℝ), q1, q2] ≠ 2 := by
  intro h
  unfold ampSq at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h
  have hSr : ((q0 : ℝ) + q1 + q2) ≠ 0 := by exact_mod_cast hS
  have hS2 : ((q0 : ℝ) + q1 + q2) ^ 2 ≠ 0 := pow_ne_zero 2 hSr
  have key : (3 * (q0 ^ 2 + q1 ^ 2 + q2 ^ 2) : ℝ) = 2 * (q0 + q1 + q2) ^ 2 := by
    field_simp at h
    linarith
  have keyq : 3 * (q0 ^ 2 + q1 ^ 2 + q2 ^ 2) = 2 * (q0 + q1 + q2) ^ 2 := by exact_mod_cast key
  obtain ⟨z0, z1, z2⟩ := no_rational_reading_on_the_cone q0 q1 q2 keyq
  exact hS (by rw [z0, z1, z2]; ring)

/-! ## §6 — capstone -/

/-- **F (capstone) — each native reading of the positions keeps two alike.**

(i) On a pair reading with `s ≠ 0`, `ampSq = (r/s)²`, and `ampSq · (Σ f)² = 4 eis f`.
(ii) The carried passage's ratio is `4 − 12 p (1 − p) ≥ 1`; at the split forced by reversal being the
ends' exchange it is `1`, and the legs' positions read alike.
(iii) The body point's ratio at the parameter where the exchange keeps the body is `1`.
(iv) The weights `(1, 1, 2)` have ratio `1/4`; a single position `4`; the exchange carries a real
reading to itself exactly when it is a multiple of `(1 + √3, 1, 1)`, of ratio `4 − 2√3`.
(v) For each of these readings, any presentation with `r ≠ 0` has `sin 3δ = 0`.
(vi) No reading with rational entries and nonzero sum has `ampSq = 2`. -/
theorem each_native_reading_of_the_positions_keeps_two_alike :
    (∀ s r δ : ℝ, s ≠ 0 → ampSq (pairReading s r δ) = (r / s) ^ 2) ∧
    (∀ f : Fin 3 → ℝ, f 0 + f 1 + f 2 ≠ 0 → ampSq f * (f 0 + f 1 + f 2) ^ 2 = 4 * eis f) ∧
    (∀ p : ℝ, ampSq ![systole * p, systole * (1 - p), 0] = 4 - 12 * p * (1 - p)) ∧
    (∀ p : ℝ, 0 ≤ p → (∀ c : Cell, span p (rev c) = feScale '' span p c) →
      ampSq ![systole * p, systole * (1 - p), 0] = 1) ∧
    (∀ t : ℝ, 0 < t → (∀ x ∈ body t, swapJK x ∈ body t) → ampSq ![0, 1, t] = 1) ∧
    ampSq ![1, 1, 2] = 1 / 4 ∧ ampSq ![1, 0, 0] = 4 ∧
    (∀ f : Fin 3 → ℝ, (∀ b : Fin 3, exch f b = (f b : ℂ)) ↔ f 1 = f 2 ∧ f 0 = (1 + Real.sqrt 3) * f 1) ∧
    ampSq ![1 + Real.sqrt 3, 1, 1] = 4 - 2 * Real.sqrt 3 ∧
    (∀ s r δ : ℝ, r ≠ 0 →
      (pairReading s r δ = ![1, 1, 0] ∨ pairReading s r δ = ![0, 1, 1] ∨
        pairReading s r δ = ![1, 1, 2] ∨ pairReading s r δ = ![1, 0, 0] ∨
        pairReading s r δ = ![1 + Real.sqrt 3, 1, 1]) → Real.sin (3 * δ) = 0) ∧
    (∀ q0 q1 q2 : ℚ, q0 + q1 + q2 ≠ 0 → ampSq ![(q0 : ℝ), q1, q2] ≠ 2) :=
  ⟨ampSq_pairReading, ampSq_eq_eis, the_passage_ratio,
   fun p hp hrev => (the_passage_at_the_forced_split p hp hrev).2.1,
   fun t ht hk => (the_body_point_at_the_forced_parameter t ht hk).2,
   the_weights_reading.2, the_single_position_reading, exch_fixed_iff,
   the_exchange_fixed_reading.2, each_native_reading_keeps_two_alike,
   no_rational_reading_has_ratio_two⟩

/-! ## Axiom footprint -/

#print axioms ampSq_pairReading
#print axioms ampSq_eq_eis
#print axioms cos_three_delta_from_the_reading
#print axioms presentation_with_singlet
#print axioms ratio_of_any_presentation
#print axioms carriedLegs_is_a_carried_reading
#print axioms the_passage_ratio
#print axioms the_passage_ratio_least_iff_weld
#print axioms the_passage_at_the_forced_split
#print axioms the_body_point_ratio
#print axioms the_body_point_at_the_forced_parameter
#print axioms the_weights_reading
#print axioms the_single_position_reading
#print axioms w_eq_exp
#print axioms w_cube
#print axioms exch_fixed_iff
#print axioms the_exchange_fixed_reading
#print axioms native_readings_cos_three_delta
#print axioms each_native_reading_keeps_two_alike
#print axioms no_point_on_the_doubled_eisenstein_cone
#print axioms no_integer_reading_on_the_cone
#print axioms no_rational_reading_on_the_cone
#print axioms no_rational_reading_has_ratio_two
#print axioms each_native_reading_of_the_positions_keeps_two_alike

end RET.Convergence.EachNativeReadingOfThePositionsKeepsTwoAlike
