/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheSpiralReadingIsForced — the reading of the closure coordinate is the spiral or its mirror, two
  presentations of one closure exchanged by the reversal: on the mediator's axis it is the winding
  `θ ↦ exp(±2πiθ/p)`, and one leg reads on one side of the radial axis because within one leg the
  reading is never on the radial register and the leg carries the passage's direction; on the radial axis
  it is the scale ruler; it identifies
  exactly the return's reach, whose least positive step, one forward step, is the ratio of the halving
  towers

## §1 — the sided machinery (`Sided`)

`Sided.WindingReading p χ` adds to a reading of the mediator's axis that it is isometric, closes at the
step, does not read every point as the bedrock, and reads the half-winding over `[0, p/2]` with
non-negative imaginary part. Then the half-step is the half-turn (`Sided.the_half_step_is_the_half_turn`),
the halvings are forced (`Sided.the_halvings_agree`), small steps read near the bedrock
(`Sided.small_steps_read_near_one`), and the reading is the winding `exp(2πiθ/p)`
(`Sided.the_winding_reading_is_forced`), with no continuity assumed. The section serves one
presentation at a time; no statement outside it assumes a side.

## §2 — a winding reading, privileging no side

A `WindingReading p χ` for a step `p > 0`:

  * **it is a reading**: `χ 0 = 1`, `χ (a + b) = χ a · χ b`;
  * **it is isometric**: `‖χ θ‖ = 1`;
  * **it closes at the step**: `χ p = 1`; and **it does not read every point as the bedrock**;
  * **one leg carries the passage's direction**: over `[0, p/2]` the radial part `Re χ` never turns back
    (it is antitone there).

Were a point `θ ∈ (0, p/2]` read as the bedrock, the leg's direction would read all of `[0, θ]` as the
bedrock, and so every point (`WindingReading.the_leg_is_not_the_bedrock`); hence the reading **closes first
at the step** (`WindingReading.closes_first_at_the_step`), the half-step reads the half-turn, and the
quarter-step reads radial part `0`; by the leg's direction every
halving of the quarter-step reads with non-negative radial part, so it is the square root of the one before,
and its radial part is at least the sector `Sided.sector n` (`WindingReading.the_halvings_pin_the_sectors`).
So small steps read near the bedrock, `‖χ θ − 1‖² ≤ 2/2ⁿ` on `[0, p/2ⁿ⁺²]`
(`WindingReading.small_steps_read_near_the_bedrock`), and the reading is continuous
(`WindingReading.continuous`): the regularity is derived from the passage's direction, as on the radial
register. Within one leg `(0, p/2)` the reading is never on the radial register: a point read there would read `±1`, and its double, shorter than `p`, would close
(`WindingReading.the_leg_is_off_the_radial_register`). So the leg reads on one side of the radial axis
(`WindingReading.one_side`, by the intermediate value theorem). On the side of `i` it is the winding, on
the other its mirror (`the_winding_reading_is_forced`); either way it identifies exactly the multiples of
the step (`WindingReading.identifies_the_returns_reach`) and reads the half-step as the half-turn
(`the_half_step_is_the_half_turn`). The winding and its mirror are winding readings.

## §3 — the spiral, and its mirror

A `SpiralReading R` of the whole closure coordinate: a reading; privileging no orientation of the
winding (`R z̄ = (R z)‾`); carrying the passage's direction along the radial axis; reading one rung's
real part as a leg's generator stretch (`TheLegRestsOnlyAtTheOrigin.IsALegsGeneratorStretch`); reading
every cascade term's isometric coordinate as the bedrock (`TheReturnClosesTheIsometricRegister`); not
reading every point of the mediator's axis as the bedrock; and carrying the passage's direction along one
leg of the mediator's axis. Then:

  * along the radial axis it is the scale ruler (`SpiralReading.reads_the_radial_axis`), reading one rung
    as `φ²` (`SpiralReading.one_rung`);
  * along the mediator's axis it is a winding reading at the pitch
    (`the_mediator_axis_is_a_winding_reading`), so one leg reads on one side (`SpiralReading.one_side`);
  * **a spiral reading is `spiralRead` or its mirror `conj ∘ spiralRead`, and each is one**
    (`spiral_readings_are_the_two_presentations`); the mirror is `spiralRead` with the isometric
    coordinate reversed, the reversal exchanges the two, and they differ
    (`the_reversal_exchanges_the_two_presentations`);
  * in either presentation it identifies exactly the return's reach
    (`SpiralReading.identifies_the_returns_reach`), reaches the half-turn, and reads the quarter-step as
    a mediator of the radial pair, which is off the radial register
    (`SpiralReading.the_quarter_reads_a_radial_mediator`, from
    `MutualForcingNoSelfMediation.no_real_radial_mediator`).

## §4 — the remaining clauses are load-bearing

  * **without the return's closure**: the half-rate winding meets every other clause and reads the
    return's step as `−1` (`closing_with_the_return_is_load_bearing`);
  * **without `not_everywhere_the_bedrock`**: the radial-only reading meets every other clause and reads
    every point of the mediator's axis as the bedrock (`the_radial_only_reading_is_load_bearing`); at the
    winding level the constant reading does (`the_bedrock_reading_is_load_bearing`);
  * **without the leg's direction**: no counter-reading is shipped. One would be a discontinuous character
    `θ ↦ exp(2πi·L(θ)/p)` with `L = id + (p/2)·c`, `c` a `ℚ`-linear coordinate vanishing at `p` and equal to
    `1` at `p√2/8` (so `L ≠ ±id`), built from a basis of `ℝ` over `ℚ`; it closes exactly on the pitch
    lattice and is never on the radial register within one leg, but its radial part turns back along the
    leg.

## §5 — the pitch is one forward step, the ratio of the halving towers

The least positive step at which a spiral reading closes is
`TheHalvingTowersReadTheHalfTurnAndTheRung.nativePitch = 2·turnDepth/rungDepth`
(`SpiralReading.the_least_closing_step_is_the_towers_ratio`), and one forward step of the return
displaces the isometric coordinate by exactly that ratio (`one_forward_step_is_the_towers_ratio`, from
`ThePitchIsTheLeastIsometricPeriod.one_forward_step_is_the_least_period`). For every winding reading, the
half-step read with its inverse is the turning tower's seed (`the_turning_seed_is_the_half_step`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheRadialRegisterIsTheLimitOfTheHalvings
import RET.Convergence.TheReturnClosesTheIsometricRegister
import RET.Convergence.ThePitchIsTheLeastIsometricPeriod
import RET.Convergence.TheHalvingTowersReadTheHalfTurnAndTheRung
import RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheSpiralReadingIsForced

open Complex
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole scaleAddress scaleAddress_pos group_law systole_pos)
open RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection (scaleAddress_one)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (pitch pitch_pos pitch_weld spiralRead spiralRead_add spiralRead_zero spiralRead_ofReal
   spiralRead_eq_one_iff)
open RET.Convergence.TheRadialRegisterIsTheLimitOfTheHalvings
  (RadialReading the_radial_reading_is_forced)
open RET.Convergence.TheLegRestsOnlyAtTheOrigin (IsALegsGeneratorStretch isALegsGeneratorStretch_iff)
open RET.Convergence.GPNStrongReturnFlow (GenC)
open RET.Convergence.SevenCouplingTower (TowerLevel)
open RET.Convergence.TheReturnClosesTheIsometricRegister
  (isoCoord isoCoord_eq_degree_mul_pitch lattice_is_realised range_isoCoord_eq_lattice)
open RET.Convergence.TheHalvingTowersReadTheHalfTurnAndTheRung (turnTrace nativePitch nativePitch_eq_pitch)

/-- The **winding** at step `p`: `θ ↦ exp(2πiθ/p)`. -/
noncomputable def winding (p : ℝ) (θ : ℝ) : ℂ := Complex.exp (((2 * Real.pi / p * θ : ℝ) : ℂ) * I)

theorem winding_eq_one_iff {p : ℝ} (hp : 0 < p) (θ : ℝ) : winding p θ = 1 ↔ ∃ n : ℤ, θ = n * p := by
  unfold winding
  rw [Complex.exp_eq_one_iff]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have him := congrArg Complex.im hn
    simp at him
    field_simp at him
    linarith [mul_comm p (n : ℝ)]
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    apply Complex.ext <;> simp
    field_simp

namespace Sided

/-! ## §1 — the sided machinery -/

/-- A **sided winding reading** of the mediator's axis closing at the step `p`: a reading, isometric, reading
the step as the bedrock, not reading every point as the bedrock, and reading the forward half-winding
on the mediator's side. -/
structure WindingReading (p : ℝ) (χ : ℝ → ℂ) : Prop where
  identity : χ 0 = 1
  compose : ∀ a b : ℝ, χ (a + b) = χ a * χ b
  isometric : ∀ θ : ℝ, ‖χ θ‖ = 1
  closes_at_the_step : χ p = 1
  not_everywhere_the_bedrock : ∃ θ : ℝ, χ θ ≠ 1
  forward_side : ∀ θ : ℝ, 0 ≤ θ → θ ≤ p / 2 → 0 ≤ (χ θ).im

section winding

variable {p : ℝ} {χ : ℝ → ℂ}

theorem unit_parts (h : WindingReading p χ) (θ : ℝ) : (χ θ).re ^ 2 + (χ θ).im ^ 2 = 1 := by
  have h1 := h.isometric θ
  have h2 : Complex.normSq (χ θ) = ‖χ θ‖ ^ 2 := Complex.normSq_eq_norm_sq _
  rw [h1, Complex.normSq_apply] at h2
  nlinarith [h2]

theorem ne_zero (h : WindingReading p χ) (θ : ℝ) : χ θ ≠ 0 := by
  intro h0; have := h.isometric θ; rw [h0, norm_zero] at this; norm_num at this

theorem doubling (h : WindingReading p χ) (θ : ℝ) : χ (θ + θ) = χ θ * χ θ := h.compose θ θ

theorem zmul (h : WindingReading p χ) (a : ℝ) (m : ℤ) : χ (m * a) = χ a ^ m := by
  have hnat : ∀ k : ℕ, χ (k * a) = χ a ^ k := by
    intro k
    induction k with
    | zero => simp [h.identity]
    | succ j ih => push_cast; rw [add_mul, one_mul, h.compose, ih, pow_succ]
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · push_cast; rw [hnat k, zpow_natCast]
  · have hinv : χ (-(k * a)) * χ (k * a) = 1 := by
      rw [← h.compose, neg_add_cancel, h.identity]
    push_cast
    rw [zpow_neg, zpow_natCast, ← hnat k, neg_mul]
    exact eq_inv_of_mul_eq_one_left hinv

/-- No `p / 2ⁿ` with `n ≥ 1` is in the return's reach. -/
theorem not_in_reach (hp : 0 < p) (n : ℕ) : ¬ ∃ m : ℤ, p / 2 ^ (n + 1) = m * p := by
  rintro ⟨m, hm⟩
  have h2 : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  have h3 : (m : ℝ) * 2 ^ (n + 1) = 1 := by
    rw [div_eq_iff h2.ne'] at hm
    have e : p * ((m : ℝ) * 2 ^ (n + 1) - 1) = 0 := by linear_combination (-1 : ℝ) * hm
    rcases mul_eq_zero.mp e with h0 | h0
    · exact absurd h0 hp.ne'
    · linarith
  have h4 : (2 : ℝ) * ((m : ℝ) * 2 ^ n) = 1 := by rw [pow_succ] at h3; linarith
  have h5 : (2 : ℤ) * (m * 2 ^ n) = 1 := by exact_mod_cast h4
  omega

theorem half_add (p : ℝ) (n : ℕ) : p / 2 ^ (n + 1) + p / 2 ^ (n + 1) = p / 2 ^ n := by
  rw [pow_succ]; field_simp; ring

/-- **F — on `[0, p/4]` the reading is in the closed first quadrant.** -/
theorem the_quarter_step_is_in_the_first_quadrant (hp : 0 < p) (h : WindingReading p χ) (r : ℝ)
    (h0 : 0 ≤ r) (h1 : r ≤ p / 4) : 0 ≤ (χ r).re := by
  have hb := h.forward_side r h0 (by linarith)
  have h2 := h.forward_side (r + r) (by linarith) (by linarith)
  rw [doubling h, Complex.mul_im] at h2
  rcases lt_or_eq_of_le hb with hbpos | hbzero
  · nlinarith
  · by_contra hneg
    push Not at hneg
    have hu := unit_parts h r
    rw [← hbzero] at hu
    have ha : (χ r).re = -1 := by nlinarith
    have hχr : χ r = -1 := by
      apply Complex.ext
      · rw [ha]; simp
      · rw [← hbzero]; simp
    set z := χ (r / 2)
    have hz : z * z = -1 := by
      show χ (r / 2) * χ (r / 2) = -1
      rw [← doubling h, add_halves, hχr]
    have hzI : z = I ∨ z = -I := by
      have h0' : (z - I) * (z + I) = 0 := by linear_combination hz - I_mul_I
      rcases mul_eq_zero.mp h0' with h3 | h3
      · left; linear_combination h3
      · right; linear_combination h3
    have hzim := h.forward_side (r / 2) (by linarith) (by linarith)
    have hzeq : z = I := by
      rcases hzI with h3 | h3
      · exact h3
      · exfalso; change 0 ≤ z.im at hzim; rw [h3] at hzim; simp at hzim; linarith
    have h3 := h.forward_side (r + r / 2) (by linarith) (by linarith)
    rw [h.compose, hχr] at h3
    change 0 ≤ (-1 * z).im at h3
    rw [hzeq] at h3
    simp at h3
    linarith

/-- The sector bound's sequence. -/
noncomputable def sector : ℕ → ℝ
  | 0 => 0
  | n + 1 => Real.sqrt ((1 + sector n) / 2)

theorem sector_bounds (n : ℕ) : 0 ≤ sector n ∧ sector n ≤ 1 ∧ 1 - sector n ≤ 1 / 2 ^ n := by
  induction n with
  | zero => simp [sector]
  | succ k ih =>
      obtain ⟨h0, h1, h2⟩ := ih
      have hx0 : 0 ≤ (1 + sector k) / 2 := by linarith
      have hx1 : (1 + sector k) / 2 ≤ 1 := by linarith
      have hle : (1 + sector k) / 2 ≤ Real.sqrt ((1 + sector k) / 2) := by
        rw [Real.le_sqrt hx0 hx0]; nlinarith
      refine ⟨Real.sqrt_nonneg _, ?_, ?_⟩
      · show Real.sqrt _ ≤ 1
        rw [Real.sqrt_le_one]; exact hx1
      · show 1 - Real.sqrt _ ≤ 1 / 2 ^ (k + 1)
        rw [pow_succ]
        have : 1 / (2 ^ k * 2 : ℝ) = (1 / 2 ^ k) / 2 := by field_simp
        rw [this]; linarith

/-- **F — each halving halves the sector.** -/
theorem the_sector_halves (hp : 0 < p) (h : WindingReading p χ) (n : ℕ) :
    ∀ r : ℝ, 0 ≤ r → r ≤ p / 2 ^ (n + 2) → sector n ≤ (χ r).re := by
  induction n with
  | zero =>
      intro r h0 h1
      simp only [sector]
      exact the_quarter_step_is_in_the_first_quadrant hp h r h0 (by norm_num at h1 ⊢; linarith)
  | succ k ih =>
      intro r h0 h1
      have hp2 : p / 2 ^ (k + 1 + 2) ≤ p / 4 := by
        apply div_le_div_of_nonneg_left hp.le (by norm_num)
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (k + 1 + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      have ha := the_quarter_step_is_in_the_first_quadrant hp h r h0 (by linarith)
      have hdbl : r + r ≤ p / 2 ^ (k + 2) := by
        have : p / 2 ^ (k + 1 + 2) + p / 2 ^ (k + 1 + 2) = p / 2 ^ (k + 2) := by
          have := half_add p (k + 2); rwa [show k + 2 + 1 = k + 1 + 2 by omega] at this
        linarith
      have hc := ih (r + r) (by linarith) hdbl
      rw [doubling h, Complex.mul_re] at hc
      have hu := unit_parts h r
      have hsq : (1 + sector k) / 2 ≤ (χ r).re ^ 2 := by nlinarith
      show Real.sqrt _ ≤ (χ r).re
      calc Real.sqrt ((1 + sector k) / 2) ≤ Real.sqrt ((χ r).re ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (χ r).re := Real.sqrt_sq ha

/-- **F — small steps read near the bedrock.** -/
theorem small_steps_read_near_one (hp : 0 < p) (h : WindingReading p χ) (n : ℕ) (r : ℝ)
    (h0 : 0 ≤ r) (h1 : r ≤ p / 2 ^ (n + 2)) : ‖χ r - 1‖ ^ 2 ≤ 2 / 2 ^ n := by
  have hs := the_sector_halves hp h n r h0 h1
  obtain ⟨-, -, hb⟩ := sector_bounds n
  have hu := unit_parts h r
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  have : (2 : ℝ) / 2 ^ n = 2 * (1 / 2 ^ n) := by ring
  rw [this]
  nlinarith

theorem sq_norm_sub_le (x y : ℂ) : ‖x - y‖ ^ 2 ≤ 2 * (‖x - 1‖ ^ 2 + ‖y - 1‖ ^ 2) := by
  have h := norm_sub_le (x - 1) (y - 1)
  rw [show x - 1 - (y - 1) = x - y by ring] at h
  have := sq_nonneg (‖x - 1‖ - ‖y - 1‖)
  have hn : 0 ≤ ‖x - y‖ := norm_nonneg _
  nlinarith

/-- **F — two points whose squared distance is at most `8/2ⁿ` at every stage are equal.** -/
theorem eq_of_bound {x y : ℂ} (hb : ∀ n : ℕ, ‖x - y‖ ^ 2 ≤ 8 / 2 ^ n) : x = y := by
  have hD : ‖x - y‖ ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < ‖x - y‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (8 / ‖x - y‖ ^ 2) (by norm_num : (1 : ℝ) < 2)
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have := hb n
    rw [div_lt_iff₀ hpos] at hn
    rw [le_div_iff₀ h2n] at this
    nlinarith
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hD
  rw [norm_eq_zero, sub_eq_zero] at this
  exact this

/-- **F — two winding readings agreeing at every dyadic fraction of the step agree everywhere.** -/
theorem eq_of_dyadic_agree (hp : 0 < p) {χ' : ℝ → ℂ} (h : WindingReading p χ)
    (h' : WindingReading p χ') (hd : ∀ n : ℕ, χ (p / 2 ^ n) = χ' (p / 2 ^ n)) (θ : ℝ) :
    χ θ = χ' θ := by
  apply eq_of_bound
  intro n
  set s := p / 2 ^ (n + 2) with hs_def
  have hs : 0 < s := by positivity
  set k := ⌊θ / s⌋
  set r := θ - k * s
  have hk1 : (k : ℝ) ≤ θ / s := Int.floor_le _
  have hk2 : θ / s < k + 1 := Int.lt_floor_add_one _
  have hr0 : 0 ≤ r := by
    have := (le_div_iff₀ hs).mp hk1; simp only [r]; linarith
  have hr1 : r ≤ s := by
    have := (div_lt_iff₀ hs).mp hk2; simp only [r]; linarith
  have hθ : θ = k * s + r := by simp only [r]; ring
  have hkd : χ (k * s) = χ' (k * s) := by rw [zmul h, zmul h', hs_def, hd (n + 2)]
  have hdiff : χ θ - χ' θ = χ (k * s) * (χ r - χ' r) := by
    rw [hθ, h.compose, h'.compose, hkd]; ring
  have hnorm : ‖χ θ - χ' θ‖ = ‖χ r - χ' r‖ := by
    rw [hdiff, norm_mul, h.isometric, one_mul]
  rw [hnorm]
  have h1 := small_steps_read_near_one hp h n r hr0 hr1
  have h2 := small_steps_read_near_one hp h' n r hr0 hr1
  have := sq_norm_sub_le (χ r) (χ' r)
  have : (8 : ℝ) / 2 ^ n = 2 * (2 / 2 ^ n + 2 / 2 ^ n) := by ring
  linarith

/-- **F — a winding reading reading every dyadic fraction of the step as the bedrock reads every point
as the bedrock.** -/
theorem eq_one_of_dyadic_one (hp : 0 < p) (h : WindingReading p χ) (hd : ∀ n : ℕ, χ (p / 2 ^ n) = 1)
    (θ : ℝ) : χ θ = 1 := by
  apply eq_of_bound
  intro n
  set s := p / 2 ^ (n + 2) with hs_def
  have hs : 0 < s := by positivity
  set k := ⌊θ / s⌋
  set r := θ - k * s
  have hk1 : (k : ℝ) ≤ θ / s := Int.floor_le _
  have hk2 : θ / s < k + 1 := Int.lt_floor_add_one _
  have hr0 : 0 ≤ r := by
    have := (le_div_iff₀ hs).mp hk1; simp only [r]; linarith
  have hr1 : r ≤ s := by
    have := (div_lt_iff₀ hs).mp hk2; simp only [r]; linarith
  have hθ : θ = k * s + r := by simp only [r]; ring
  have hkd : χ (k * s) = 1 := by rw [zmul h, hs_def, hd (n + 2), one_zpow]
  have hnorm : ‖χ θ - 1‖ = ‖χ r - 1‖ := by rw [hθ, h.compose, hkd, one_mul]
  rw [hnorm]
  have h1 := small_steps_read_near_one hp h n r hr0 hr1
  have : (2 : ℝ) / 2 ^ n ≤ 8 / 2 ^ n := by gcongr; norm_num
  linarith

/-- **F — a reading of the half-step as the bedrock reads every halving as the bedrock.** -/
theorem halvings_close_of_half_closes (hp : 0 < p) (h : WindingReading p χ) (h1 : χ (p / 2) = 1) :
    ∀ n : ℕ, χ (p / 2 ^ n) = 1 := by
  have hsucc : ∀ n : ℕ, χ (p / 2 ^ (n + 1)) = 1 := by
    intro n
    induction n with
    | zero => simpa using h1
    | succ k ih =>
        set w := χ (p / 2 ^ (k + 1 + 1))
        have hw : w * w = 1 := by rw [← doubling h, half_add, ih]
        have hle : p / 2 ^ (k + 1 + 1) ≤ p / 4 := by
          apply div_le_div_of_nonneg_left hp.le (by norm_num)
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (k + 1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hre := the_quarter_step_is_in_the_first_quadrant hp h _ (by positivity) hle
        have h0 : (w - 1) * (w + 1) = 0 := by linear_combination hw
        rcases mul_eq_zero.mp h0 with h2 | h2
        · linear_combination h2
        · exfalso
          have : w = -1 := by linear_combination h2
          change 0 ≤ w.re at hre
          rw [this] at hre; norm_num at hre
  intro n
  rcases n with _ | n
  · simpa using h.closes_at_the_step
  · exact hsucc n

/-- **F — THE HALF-STEP IS THE HALF-TURN.** It squares to the step's reading, the bedrock; were it the
bedrock, every halving would be, and so every point would read as the bedrock. -/
theorem the_half_step_is_the_half_turn (hp : 0 < p) (h : WindingReading p χ) : χ (p / 2) = -1 := by
  have hsq : χ (p / 2) * χ (p / 2) = 1 := by
    rw [← doubling h, add_halves, h.closes_at_the_step]
  have hne : χ (p / 2) ≠ 1 := by
    intro h1
    obtain ⟨θ, hθ⟩ := h.not_everywhere_the_bedrock
    apply hθ
    exact eq_one_of_dyadic_one hp h (halvings_close_of_half_closes hp h h1) θ
  have h0 : (χ (p / 2) - 1) * (χ (p / 2) + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact absurd (by linear_combination h1) hne
  · linear_combination h1

/-- **F — no halving past the step closes.** -/
theorem the_halvings_do_not_close (hp : 0 < p) (h : WindingReading p χ) (n : ℕ) :
    χ (p / 2 ^ (n + 1)) ≠ 1 := by
  intro h1
  have hmul : χ (((2 ^ n : ℕ) : ℤ) * (p / 2 ^ (n + 1))) = χ (p / 2 ^ (n + 1)) ^ (((2 ^ n : ℕ) : ℤ)) :=
    zmul h _ _
  have harg : (((2 ^ n : ℕ) : ℤ) : ℝ) * (p / 2 ^ (n + 1)) = p / 2 := by
    push_cast; rw [pow_succ]; field_simp
  rw [harg, h1, one_zpow, the_half_step_is_the_half_turn hp h] at hmul
  norm_num at hmul

/-- **F — THE HALVINGS AGREE.** -/
theorem the_halvings_agree (hp : 0 < p) {χ' : ℝ → ℂ} (h : WindingReading p χ)
    (h' : WindingReading p χ') (n : ℕ) : χ (p / 2 ^ n) = χ' (p / 2 ^ n) := by
  induction n with
  | zero => simp only [pow_zero, div_one]; rw [h.closes_at_the_step, h'.closes_at_the_step]
  | succ k ih =>
      set w := χ (p / 2 ^ (k + 1))
      set v := χ' (p / 2 ^ (k + 1))
      have hw : w * w = χ (p / 2 ^ k) := by rw [← doubling h, half_add]
      have hv : v * v = χ' (p / 2 ^ k) := by rw [← doubling h', half_add]
      have h0 : (w - v) * (w + v) = 0 := by linear_combination hw - hv + ih
      have hle : p / 2 ^ (k + 1) ≤ p / 2 := by
        apply div_le_div_of_nonneg_left hp.le (by norm_num)
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hnn : 0 ≤ p / 2 ^ (k + 1) := by positivity
      rcases mul_eq_zero.mp h0 with h1 | h1
      · linear_combination h1
      · exfalso
        have hwv : w = -v := by linear_combination h1
        have him1 := h.forward_side _ hnn hle
        have him2 := h'.forward_side _ hnn hle
        have hvim : v.im = 0 := by
          have : w.im = -v.im := by rw [hwv]; simp
          change 0 ≤ w.im at him1
          change 0 ≤ v.im at him2
          linarith
        have hvv : v * v = 1 := by
          have hu := unit_parts h' (p / 2 ^ (k + 1))
          change v.re ^ 2 + v.im ^ 2 = 1 at hu
          apply Complex.ext
          · simp [Complex.mul_re, hvim]; nlinarith [hu]
          · simp [Complex.mul_im, hvim]
        rw [hv] at hvv
        rcases k with _ | k
        · have hw2 := the_half_step_is_the_half_turn hp h
          have hv2 := the_half_step_is_the_half_turn hp h'
          have : w = v := by
            show χ (p / 2 ^ (0 + 1)) = χ' (p / 2 ^ (0 + 1))
            simp only [zero_add, pow_one]; rw [hw2, hv2]
          rw [this] at hwv
          have hv0 : v = 0 := by linear_combination hwv / 2
          exact ne_zero h' _ hv0
        · exact the_halvings_do_not_close hp h' k hvv

/-- **F — ANY TWO WINDING READINGS ARE EQUAL.** -/
theorem winding_readings_are_equal (hp : 0 < p) {χ' : ℝ → ℂ} (h : WindingReading p χ)
    (h' : WindingReading p χ') (θ : ℝ) : χ θ = χ' θ :=
  eq_of_dyadic_agree hp h h' (the_halvings_agree hp h h') θ

end winding

/-- **F — the winding is a winding reading.** -/
theorem the_winding_is_a_winding_reading {p : ℝ} (hp : 0 < p) : WindingReading p (winding p) where
  identity := by simp [winding]
  compose := fun a b => by
    unfold winding; rw [← Complex.exp_add]; congr 1; push_cast; ring
  isometric := fun θ => Complex.norm_exp_ofReal_mul_I _
  closes_at_the_step := (winding_eq_one_iff hp p).mpr ⟨1, by simp⟩
  not_everywhere_the_bedrock := by
    refine ⟨p / 2, fun h1 => ?_⟩
    obtain ⟨n, hn⟩ := (winding_eq_one_iff hp (p / 2)).mp h1
    have h2 : (2 * n : ℝ) = 1 := by
      have : p * (2 * n - 1) = 0 := by linear_combination (-2 : ℝ) * hn
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hp.ne'
      · linarith
    have : (2 * n : ℤ) = 1 := by exact_mod_cast h2
    omega
  forward_side := fun θ h0 h1 => by
    unfold winding
    rw [Complex.exp_ofReal_mul_I_im]
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · have : 2 * Real.pi / p * θ ≤ 2 * Real.pi / p * (p / 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h2 : 2 * Real.pi / p * (p / 2) = Real.pi := by field_simp
      linarith

/-- **F — THE WINDING READING IS FORCED.** -/
theorem the_winding_reading_is_forced {p : ℝ} (hp : 0 < p) {χ : ℝ → ℂ} (h : WindingReading p χ)
    (θ : ℝ) : χ θ = winding p θ :=
  winding_readings_are_equal hp h (the_winding_is_a_winding_reading hp) θ

/-- **F — A WINDING READING IDENTIFIES EXACTLY THE MULTIPLES OF ITS STEP.** Reading the step as the
bedrock, and not every point, it reads nothing else as the bedrock. -/
theorem WindingReading.identifies_the_returns_reach {p : ℝ} (hp : 0 < p) {χ : ℝ → ℂ}
    (h : WindingReading p χ) (θ : ℝ) : χ θ = 1 ↔ ∃ n : ℤ, θ = n * p := by
  rw [the_winding_reading_is_forced hp h, winding_eq_one_iff hp]

end Sided

/-! ## §2 — a winding reading, privileging no side -/

/-- A **winding reading** of the mediator's axis closing at the step `p`: a reading, isometric, reading
the step as the bedrock, not reading every point as the bedrock, and carrying the passage's direction
along one leg: over `[0, p/2]` its radial part never turns back. -/
structure WindingReading (p : ℝ) (χ : ℝ → ℂ) : Prop where
  identity : χ 0 = 1
  compose : ∀ a b : ℝ, χ (a + b) = χ a * χ b
  isometric : ∀ θ : ℝ, ‖χ θ‖ = 1
  closes_at_the_step : χ p = 1
  not_everywhere_the_bedrock : ∃ θ : ℝ, χ θ ≠ 1
  the_leg_carries_the_direction : AntitoneOn (fun θ => (χ θ).re) (Set.Icc 0 (p / 2))

section winding

variable {p : ℝ} {χ : ℝ → ℂ}

theorem WindingReading.zmul (h : WindingReading p χ) (a : ℝ) (m : ℤ) : χ (m * a) = χ a ^ m := by
  have hnat : ∀ k : ℕ, χ (k * a) = χ a ^ k := by
    intro k
    induction k with
    | zero => simp [h.identity]
    | succ j ih => push_cast; rw [add_mul, one_mul, h.compose, ih, pow_succ]
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · push_cast; rw [hnat k, zpow_natCast]
  · have hinv : χ (-(k * a)) * χ (k * a) = 1 := by
      rw [← h.compose, neg_add_cancel, h.identity]
    push_cast
    rw [zpow_neg, zpow_natCast, ← hnat k, neg_mul]
    exact eq_inv_of_mul_eq_one_left hinv

/-- **F — the reading of a square is twice the square of the reading's radial part, less one.** -/
theorem WindingReading.re_sq (h : WindingReading p χ) (θ : ℝ) :
    (χ θ * χ θ).re = 2 * (χ θ).re ^ 2 - 1 := by
  have hn := h.isometric θ
  have hns : (χ θ).re ^ 2 + (χ θ).im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq (χ θ)
    rw [hn, Complex.normSq_apply] at this; nlinarith [this]
  rw [Complex.mul_re]; nlinarith [hns]

/-- **F — a reading whose radial part is `1` is the bedrock.** -/
theorem WindingReading.eq_one_of_re_eq_one (h : WindingReading p χ) {θ : ℝ} (hr : (χ θ).re = 1) :
    χ θ = 1 := by
  have hn := h.isometric θ
  have hns : (χ θ).re ^ 2 + (χ θ).im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq (χ θ)
    rw [hn, Complex.normSq_apply] at this; nlinarith [this]
  rw [hr] at hns
  apply Complex.ext
  · simpa using hr
  · simp; nlinarith [hns]

/-- **F — the radial part of a reading is at most `1`.** -/
theorem WindingReading.re_le_one (h : WindingReading p χ) (θ : ℝ) : (χ θ).re ≤ 1 := by
  have := Complex.re_le_norm (χ θ); rw [h.isometric] at this; exact this

/-- **F — a reading that is the bedrock on a whole initial segment `[0, ε]` is the bedrock everywhere.** -/
theorem WindingReading.eq_one_of_eq_one_near_zero (h : WindingReading p χ) {ε : ℝ} (hε : 0 < ε)
    (h1 : ∀ t, 0 ≤ t → t ≤ ε → χ t = 1) (θ : ℝ) : χ θ = 1 := by
  set k := ⌊θ / ε⌋
  set r := θ - k * ε
  have hk1 : (k : ℝ) ≤ θ / ε := Int.floor_le _
  have hk2 : θ / ε < k + 1 := Int.lt_floor_add_one _
  have hr0 : 0 ≤ r := by have := (le_div_iff₀ hε).mp hk1; simp only [r]; linarith
  have hr1 : r ≤ ε := by have := (div_lt_iff₀ hε).mp hk2; simp only [r]; linarith
  have hθ : θ = k * ε + r := by simp only [r]; ring
  rw [hθ, h.compose, h.zmul, h1 ε hε.le le_rfl, one_zpow, one_mul, h1 r hr0 hr1]

/-- **F — WITHIN ONE LEG NO POINT IS READ AS THE BEDROCK.** Were `θ ∈ (0, p/2]` read as `1`, the leg's
direction would read every point of `[0, θ]` with radial part at least `1`, hence as the bedrock, and so
every point. -/
theorem WindingReading.the_leg_is_not_the_bedrock (h : WindingReading p χ) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ ≤ p / 2) : χ θ ≠ 1 := by
  intro hθ
  obtain ⟨t₀, ht₀⟩ := h.not_everywhere_the_bedrock
  apply ht₀
  refine h.eq_one_of_eq_one_near_zero h0 (fun t ht0 ht1 => ?_) t₀
  apply h.eq_one_of_re_eq_one
  have hmono : (χ θ).re ≤ (χ t).re :=
    h.the_leg_carries_the_direction ⟨ht0, by linarith⟩ ⟨h0.le, h1⟩ ht1
  rw [hθ, Complex.one_re] at hmono
  exact le_antisymm (h.re_le_one t) hmono

/-- **F — THE READING CLOSES FIRST AT THE STEP.** A point of `(0, p)` read as the bedrock lies in the
first leg, or its complement `p − θ` does, and the leg reads no point as the bedrock. -/
theorem WindingReading.closes_first_at_the_step (hp : 0 < p) (h : WindingReading p χ) (θ : ℝ)
    (h0 : 0 < θ) (h1 : θ < p) : χ θ ≠ 1 := by
  rcases le_or_gt θ (p / 2) with hle | hgt
  · exact h.the_leg_is_not_the_bedrock h0 hle
  · intro hθ
    apply h.the_leg_is_not_the_bedrock (θ := p - θ) (by linarith) (by linarith)
    have hc : χ (p - θ) * χ θ = 1 := by rw [← h.compose, sub_add_cancel, h.closes_at_the_step]
    rwa [hθ, mul_one] at hc

/-- **F — the half-step is the half-turn**: it squares to the bedrock and, inside the first leg's end,
is not the bedrock. -/
theorem WindingReading.half_step_is_the_half_turn (hp : 0 < p) (h : WindingReading p χ) :
    χ (p / 2) = -1 := by
  have hs : χ (p / 2) * χ (p / 2) = 1 := by rw [← h.compose, add_halves, h.closes_at_the_step]
  have hne := h.the_leg_is_not_the_bedrock (half_pos hp) le_rfl
  have h0 : (χ (p / 2) - 1) * (χ (p / 2) + 1) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact absurd (by linear_combination h1) hne
  · linear_combination h1

/-- **F — the quarter-step's radial part is the leg's midpoint, `0`.** -/
theorem WindingReading.quarter_step_re (hp : 0 < p) (h : WindingReading p χ) : (χ (p / 4)).re = 0 := by
  have hs : χ (p / 4) * χ (p / 4) = -1 := by
    rw [← h.compose, show p / 4 + p / 4 = p / 2 by ring, h.half_step_is_the_half_turn hp]
  have := h.re_sq (p / 4)
  rw [hs] at this; simp at this; nlinarith [this]

/-- **F — THE HALVINGS PIN THE LEG'S SECTORS.** By the leg's direction the quarter-step and every halving of
it read with non-negative radial part, so each halving is the square root of the one before: the reading
of `p/2ⁿ⁺²` has radial part at least `Sided.sector n`. -/
theorem WindingReading.the_halvings_pin_the_sectors (hp : 0 < p) (h : WindingReading p χ) (n : ℕ) :
    Sided.sector n ≤ (χ (p / 2 ^ (n + 2))).re := by
  have hq : ∀ k : ℕ, p / 2 ^ (k + 2) ≤ p / 4 := fun k => by
    apply div_le_div_of_nonneg_left hp.le (by norm_num)
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hre0 : ∀ k : ℕ, 0 ≤ (χ (p / 2 ^ (k + 2))).re := fun k => by
    rw [← h.quarter_step_re hp]
    exact h.the_leg_carries_the_direction ⟨by positivity, by linarith [hq k]⟩
      ⟨by positivity, by linarith⟩ (hq k)
  induction n with
  | zero => simp only [Sided.sector]; exact hre0 0
  | succ k ih =>
      have hsq : χ (p / 2 ^ (k + 1 + 2)) * χ (p / 2 ^ (k + 1 + 2)) = χ (p / 2 ^ (k + 2)) := by
        rw [← h.compose]
        have := Sided.half_add p (k + 2)
        rw [show k + 2 + 1 = k + 1 + 2 by omega] at this
        rw [this]
      have hr := h.re_sq (p / 2 ^ (k + 1 + 2))
      rw [hsq] at hr
      have hpos := hre0 (k + 1)
      show Real.sqrt ((1 + Sided.sector k) / 2) ≤ _
      rw [Real.sqrt_le_left hpos]
      nlinarith [ih, hr]

/-- **F — SMALL STEPS READ NEAR THE BEDROCK**, from the leg's direction and the halvings: on
`[0, p/2ⁿ⁺²]`, `‖χ θ − 1‖² ≤ 2/2ⁿ`, and the reading of `−θ` is the mirror of the reading of `θ`. -/
theorem WindingReading.small_steps_read_near_the_bedrock (hp : 0 < p) (h : WindingReading p χ) :
    ∀ ε > 0, ∃ δ > 0, ∀ θ : ℝ, |θ| < δ → ‖χ θ - 1‖ < ε := by
  have hnorm : ∀ θ, ‖χ θ - 1‖ ^ 2 = 2 - 2 * (χ θ).re := fun θ => by
    have hn := h.isometric θ
    have hns : (χ θ).re ^ 2 + (χ θ).im ^ 2 = 1 := by
      have := Complex.normSq_eq_norm_sq (χ θ)
      rw [hn, Complex.normSq_apply] at this; nlinarith [this]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    nlinarith [hns]
  have hbound : ∀ n : ℕ, ∀ θ, 0 ≤ θ → θ ≤ p / 2 ^ (n + 2) → ‖χ θ - 1‖ ^ 2 ≤ 2 / 2 ^ n := by
    intro n θ h0 h1
    have hle : p / 2 ^ (n + 2) ≤ p / 2 := by
      apply div_le_div_of_nonneg_left hp.le (by norm_num)
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hmono : (χ (p / 2 ^ (n + 2))).re ≤ (χ θ).re :=
      h.the_leg_carries_the_direction ⟨h0, by linarith⟩ ⟨by positivity, hle⟩ h1
    have hs := h.the_halvings_pin_the_sectors hp n
    obtain ⟨-, -, hb⟩ := Sided.sector_bounds n
    rw [hnorm]
    have : (2 : ℝ) / 2 ^ n = 2 * (1 / 2 ^ n) := by ring
    rw [this]; linarith
  have hneg : ∀ θ, χ (-θ) = (starRingEnd ℂ) (χ θ) := fun θ => by
    have hmul : χ θ * χ (-θ) = 1 := by rw [← h.compose, add_neg_cancel, h.identity]
    have hc : χ θ * (starRingEnd ℂ) (χ θ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h.isometric]; norm_num
    have hne : χ θ ≠ 0 := by intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
    exact mul_left_cancel₀ hne (hmul.trans hc.symm)
  intro ε hε
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 / ε ^ 2) (by norm_num : (1 : ℝ) < 2)
  have hε2 : 0 < ε ^ 2 := by positivity
  have hsmall : (2 : ℝ) / 2 ^ n < ε ^ 2 := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε2] at hn; linarith
  refine ⟨p / 2 ^ (n + 2), by positivity, fun θ hθ => ?_⟩
  have key : ∀ t, 0 ≤ t → t ≤ p / 2 ^ (n + 2) → ‖χ t - 1‖ < ε := fun t h0 h1 => by
    have := hbound n t h0 h1
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith)
  rcases le_or_gt 0 θ with h0 | h0
  · exact key θ h0 (le_of_lt (lt_of_abs_lt hθ))
  · have hθ' : -θ ≤ p / 2 ^ (n + 2) := by have := neg_abs_le θ; rw [abs_lt] at hθ; linarith
    have := key (-θ) (by linarith) hθ'
    rw [show θ = -(-θ) by ring, hneg, show (starRingEnd ℂ) (χ (-θ)) - 1 = (starRingEnd ℂ) (χ (-θ) - 1) by simp,
      Complex.norm_conj]
    exact this

/-- **F — a winding reading is continuous**: near every point it reads near that point's reading,
since `χ a − χ b = χ b · (χ (a − b) − 1)` and `‖χ b‖ = 1`. -/
theorem WindingReading.continuous (hp : 0 < p) (h : WindingReading p χ) : Continuous χ := by
  rw [Metric.continuous_iff]
  intro b ε hε
  obtain ⟨δ, hδ, hs⟩ := h.small_steps_read_near_the_bedrock hp ε hε
  refine ⟨δ, hδ, fun a ha => ?_⟩
  rw [dist_eq_norm] at ha ⊢
  have hsplit : χ a - χ b = χ b * (χ (a - b) - 1) := by
    rw [mul_sub, ← h.compose, mul_one, add_sub_cancel]
  rw [hsplit, norm_mul, h.isometric, one_mul]
  exact hs (a - b) (by rwa [Real.norm_eq_abs] at ha)

/-- **F — the reading of the half-step squares to the bedrock**, so it lies on the radial register. -/
theorem WindingReading.half_step_sq (h : WindingReading p χ) : χ (p / 2) * χ (p / 2) = 1 := by
  rw [← h.compose, add_halves, h.closes_at_the_step]

/-- **F — WITHIN ONE LEG THE READING IS OFF THE RADIAL REGISTER.** A point of `(0, p/2)` read on the
radial register would read `±1`, and its double, a positive step shorter than `p`, would close. -/
theorem WindingReading.the_leg_is_off_the_radial_register (hp : 0 < p) (h : WindingReading p χ) (θ : ℝ)
    (h0 : 0 < θ) (h1 : θ < p / 2) : (χ θ).im ≠ 0 := by
  intro him
  have hn := h.isometric θ
  have hns : Complex.normSq (χ θ) = 1 := by rw [Complex.normSq_eq_norm_sq, hn]; norm_num
  rw [Complex.normSq_apply, him, mul_zero, add_zero] at hns
  have hsq : χ θ * χ θ = 1 := by
    apply Complex.ext
    · simp [Complex.mul_re, him]; linarith
    · simp [Complex.mul_im, him]
  apply h.closes_first_at_the_step hp (θ + θ) (by linarith) (by linarith)
  rw [h.compose, hsq]

/-- **F — SO THE LEG READS ON ONE SIDE OF THE RADIAL AXIS.** Its ends read on the radial register; a
reading changing sides inside the leg would, being continuous, cross the radial register inside it. -/
theorem WindingReading.one_side (hp : 0 < p) (h : WindingReading p χ) :
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ p / 2 → 0 ≤ (χ θ).im) ∨ (∀ θ : ℝ, 0 ≤ θ → θ ≤ p / 2 → (χ θ).im ≤ 0) := by
  by_contra hc
  push_neg at hc
  obtain ⟨⟨a, ha0, ha1, ha⟩, ⟨b, hb0, hb1, hb⟩⟩ := hc
  set f : ℝ → ℝ := fun θ => (χ θ).im
  have hf : Continuous f := Complex.continuous_im.comp (h.continuous hp)
  have hend0 : f 0 = 0 := by simp [f, h.identity]
  have hendp : f (p / 2) = 0 := by
    have hs := h.half_step_sq
    have : χ (p / 2) = 1 ∨ χ (p / 2) = -1 := by
      have h0 : (χ (p / 2) - 1) * (χ (p / 2) + 1) = 0 := by linear_combination hs
      rcases mul_eq_zero.mp h0 with h1 | h1
      · left; linear_combination h1
      · right; linear_combination h1
    rcases this with h1 | h1 <;> simp [f, h1]
  have hai : 0 < a ∧ a < p / 2 := by
    refine ⟨lt_of_le_of_ne ha0 ?_, lt_of_le_of_ne ha1 ?_⟩
    · rintro rfl; exact absurd hend0 (ne_of_lt ha)
    · rintro rfl; exact absurd hendp (ne_of_lt ha)
  have hbi : 0 < b ∧ b < p / 2 := by
    refine ⟨lt_of_le_of_ne hb0 ?_, lt_of_le_of_ne hb1 ?_⟩
    · rintro rfl; exact absurd hend0 (ne_of_gt hb)
    · rintro rfl; exact absurd hendp (ne_of_gt hb)
  have hcross : ∃ c, 0 < c ∧ c < p / 2 ∧ f c = 0 := by
    rcases le_total a b with hab | hab
    · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hab hf.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (f a) (f b) from ⟨ha.le, hb.le⟩)
      exact ⟨c, by linarith [hc.1, hai.1], by linarith [hc.2, hbi.2], hfc⟩
    · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hab hf.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (f a) (f b) from ⟨ha.le, hb.le⟩)
      exact ⟨c, by linarith [hc.1, hbi.1], by linarith [hc.2, hai.2], hfc⟩
  obtain ⟨c, hc0, hc1, hfc⟩ := hcross
  exact h.the_leg_is_off_the_radial_register hp c hc0 hc1 hfc

/-- **F — a winding reading's mirror is a winding reading.** -/
theorem WindingReading.mirror (h : WindingReading p χ) :
    WindingReading p (fun θ => (starRingEnd ℂ) (χ θ)) where
  identity := by simp [h.identity]
  compose := fun a b => by simp [h.compose]
  isometric := fun θ => by simpa using h.isometric θ
  closes_at_the_step := by simp [h.closes_at_the_step]
  not_everywhere_the_bedrock := by
    obtain ⟨θ, hθ⟩ := h.not_everywhere_the_bedrock
    exact ⟨θ, fun hc => hθ (by simpa using congrArg (starRingEnd ℂ) hc)⟩
  the_leg_carries_the_direction := fun a ha b hb hab => by
    simpa using h.the_leg_carries_the_direction ha hb hab

/-- **F — a winding reading on the side of `i` is a sided winding reading.** -/
theorem WindingReading.sided (hp : 0 < p) (h : WindingReading p χ)
    (hf : ∀ θ : ℝ, 0 ≤ θ → θ ≤ p / 2 → 0 ≤ (χ θ).im) : Sided.WindingReading p χ where
  identity := h.identity
  compose := h.compose
  isometric := h.isometric
  closes_at_the_step := h.closes_at_the_step
  not_everywhere_the_bedrock := h.not_everywhere_the_bedrock
  forward_side := hf

/-- **F — THE WINDING READING IS FORCED, AS THE WINDING OR ITS MIRROR.** -/
theorem the_winding_reading_is_forced (hp : 0 < p) (h : WindingReading p χ) :
    (∀ θ, χ θ = winding p θ) ∨ (∀ θ, χ θ = (starRingEnd ℂ) (winding p θ)) := by
  rcases h.one_side hp with hf | hb
  · exact Or.inl fun θ =>
      Sided.the_winding_reading_is_forced hp (h.sided hp hf) θ
  · right
    have hm := h.mirror.sided hp (fun θ h0 h1 => by simpa using hb θ h0 h1)
    intro θ
    have := Sided.the_winding_reading_is_forced hp hm θ
    simp only at this
    rw [← this, Complex.conj_conj]

/-- **F — A WINDING READING IDENTIFIES EXACTLY THE MULTIPLES OF ITS STEP**, in either presentation. -/
theorem WindingReading.identifies_the_returns_reach (hp : 0 < p) (h : WindingReading p χ) (θ : ℝ) :
    χ θ = 1 ↔ ∃ n : ℤ, θ = n * p := by
  rcases the_winding_reading_is_forced hp h with hw | hw
  · rw [hw, winding_eq_one_iff hp]
  · rw [hw, ← winding_eq_one_iff hp]
    constructor
    · intro h1; simpa using congrArg (starRingEnd ℂ) h1
    · intro h1; rw [h1, map_one]

/-- **F — THE HALF-STEP IS THE HALF-TURN**, in either presentation. -/
theorem the_half_step_is_the_half_turn (hp : 0 < p) (h : WindingReading p χ) : χ (p / 2) = -1 := by
  have hw := Sided.the_half_step_is_the_half_turn hp (Sided.the_winding_is_a_winding_reading hp)
  rcases the_winding_reading_is_forced hp h with h1 | h1
  · rw [h1, hw]
  · rw [h1, hw]; simp

/-- **F — the winding is a winding reading.** -/
theorem the_winding_is_a_winding_reading (hp : 0 < p) : WindingReading p (winding p) where
  identity := (Sided.the_winding_is_a_winding_reading hp).identity
  compose := (Sided.the_winding_is_a_winding_reading hp).compose
  isometric := (Sided.the_winding_is_a_winding_reading hp).isometric
  closes_at_the_step := (Sided.the_winding_is_a_winding_reading hp).closes_at_the_step
  not_everywhere_the_bedrock := (Sided.the_winding_is_a_winding_reading hp).not_everywhere_the_bedrock
  the_leg_carries_the_direction := fun a ha b hb hab => by
    simp only [winding, Complex.exp_ofReal_mul_I_re]
    have hc : 0 < 2 * Real.pi / p := by positivity
    have hπ : 2 * Real.pi / p * (p / 2) = Real.pi := by field_simp
    apply Real.antitoneOn_cos
    · exact ⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩
    · exact ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩
    · exact mul_le_mul_of_nonneg_left hab hc.le

/-- **F — and so is its mirror.** -/
theorem the_mirror_winding_is_a_winding_reading (hp : 0 < p) :
    WindingReading p (fun θ => (starRingEnd ℂ) (winding p θ)) :=
  (the_winding_is_a_winding_reading hp).mirror

end winding

/-- **F — WITHOUT `not_everywhere_the_bedrock`, the bedrock reading remains.** The constant reading `1`
is a reading, isometric, reads the step as the bedrock, its leg carries the passage's direction, and it
reads every point as the bedrock. -/
theorem the_bedrock_reading_is_load_bearing (p : ℝ) :
    let B : ℝ → ℂ := fun _ => 1
    B 0 = 1 ∧ (∀ a b : ℝ, B (a + b) = B a * B b) ∧ (∀ θ : ℝ, ‖B θ‖ = 1) ∧ B p = 1 ∧
    AntitoneOn (fun θ => (B θ).re) (Set.Icc 0 (p / 2)) ∧ ∀ θ : ℝ, B θ = 1 :=
  ⟨rfl, fun _ _ => by simp, fun _ => by simp, rfl, fun _ _ _ _ _ => le_rfl, fun _ => rfl⟩

/-- **F — at the return's step the winding is the spiral along the mediator's axis.** -/
theorem the_winding_at_the_pitch_is_the_spiral (θ : ℝ) :
    winding pitch θ = spiralRead ((θ : ℂ) * I) := by
  unfold winding spiralRead
  congr 1
  have hw : 2 * Real.pi / pitch = systole := by
    have := pitch_weld; field_simp [pitch_pos.ne']; linarith
  rw [hw]; push_cast; ring



/-! ## §3 — the spiral, and its mirror -/

/-- A **spiral reading** of the closure coordinate: a reading; privileging no orientation of the
winding; carrying the passage's direction along the radial axis; reading one rung's real part as a
leg's generator stretch; reading every cascade term's isometric coordinate as the bedrock; not reading
every point of the mediator's axis as the bedrock; and carrying the passage's direction along one leg of
the mediator's axis: over `[0, pitch/2]` its radial part never turns back. -/
structure SpiralReading (R : ℂ → ℂ) : Prop where
  identity : R 0 = 1
  compose : ∀ z w : ℂ, R (z + w) = R z * R w
  no_privileged_orientation : ∀ z : ℂ, R ((starRingEnd ℂ) z) = (starRingEnd ℂ) (R z)
  carries_the_direction : Monotone (fun x : ℝ => (R (x : ℂ)).re)
  reads_the_generator : IsALegsGeneratorStretch (R 1).re
  closes_with_the_return : ∀ g : GenC Empty, R ((isoCoord g : ℂ) * I) = 1
  not_everywhere_the_bedrock : ∃ θ : ℝ, R ((θ : ℂ) * I) ≠ 1
  the_leg_carries_the_direction :
    AntitoneOn (fun θ : ℝ => (R ((θ : ℂ) * I)).re) (Set.Icc 0 (pitch / 2))

section spiral

variable {R : ℂ → ℂ}

theorem radial_is_real (h : SpiralReading R) (x : ℝ) : (R (x : ℂ)).im = 0 := by
  have hc := h.no_privileged_orientation (x : ℂ)
  rw [Complex.conj_ofReal] at hc
  have := congrArg Complex.im hc
  simp at this
  linarith

theorem radial_is_positive (h : SpiralReading R) (x : ℝ) : 0 < (R (x : ℂ)).re := by
  have hsplit : R (x : ℂ) = R ((x / 2 : ℝ) : ℂ) * R ((x / 2 : ℝ) : ℂ) := by
    rw [← h.compose]; push_cast; ring_nf
  have him := radial_is_real h (x / 2)
  have hre : (R (x : ℂ)).re = (R ((x / 2 : ℝ) : ℂ)).re ^ 2 := by
    rw [hsplit, Complex.mul_re, him]; ring
  have hne : R (x : ℂ) ≠ 0 := by
    intro h0
    have := h.compose (x : ℂ) (-(x : ℂ))
    rw [add_neg_cancel, h.identity, h0, zero_mul] at this
    exact one_ne_zero this
  rcases lt_or_eq_of_le (sq_nonneg (R ((x / 2 : ℝ) : ℂ)).re) with hpos | hzero
  · rw [hre]; exact hpos
  · exfalso; apply hne
    apply Complex.ext
    · rw [hre, ← hzero]; simp
    · rw [radial_is_real h x]; simp

theorem the_radial_axis_is_a_radial_reading (h : SpiralReading R) :
    RadialReading (fun x : ℝ => (R (x : ℂ)).re) where
  positive := radial_is_positive h
  compose := fun s t => by
    show (R ((s + t : ℝ) : ℂ)).re = (R (s : ℂ)).re * (R (t : ℂ)).re
    rw [Complex.ofReal_add, h.compose, Complex.mul_re, radial_is_real h s, radial_is_real h t]; ring
  carries_the_direction := h.carries_the_direction
  reads_the_generator := by
    show IsALegsGeneratorStretch (R ((1 : ℝ) : ℂ)).re
    rw [Complex.ofReal_one]; exact h.reads_the_generator



theorem the_mediator_axis_is_isometric (h : SpiralReading R) (θ : ℝ) : ‖R ((θ : ℂ) * I)‖ = 1 := by
  have hc : (starRingEnd ℂ) ((θ : ℂ) * I) = -((θ : ℂ) * I) := by simp [map_mul]
  have hmul : R ((θ : ℂ) * I) * (starRingEnd ℂ) (R ((θ : ℂ) * I)) = 1 := by
    rw [← h.no_privileged_orientation, hc, ← h.compose, add_neg_cancel, h.identity]
  rw [Complex.mul_conj] at hmul
  have hns : Complex.normSq (R ((θ : ℂ) * I)) = 1 := by exact_mod_cast hmul
  rw [Complex.normSq_eq_norm_sq] at hns
  have hn := norm_nonneg (R ((θ : ℂ) * I))
  nlinarith [hns]

/-- **F — SpiralReading reads one rung as `φ²`.** -/
theorem SpiralReading.one_rung (h : SpiralReading R) : R 1 = ((phi ^ 2 : ℝ) : ℂ) := by
  have hre := (the_radial_axis_is_a_radial_reading h).one_rung
  have him := radial_is_real h 1
  simp only [Complex.ofReal_one] at hre him
  apply Complex.ext
  · rw [hre, Complex.ofReal_re]
  · rw [him, Complex.ofReal_im]

/-- **F — along the radial axis it is the scale ruler.** -/
theorem SpiralReading.reads_the_radial_axis (h : SpiralReading R) (x : ℝ) :
    R (x : ℂ) = ((scaleAddress x : ℝ) : ℂ) := by
  apply Complex.ext
  · exact the_radial_reading_is_forced (the_radial_axis_is_a_radial_reading h) x
  · rw [radial_is_real h]; simp

/-- **F — the reading closes at the pitch**: one forward step of the return is a cascade term whose
isometric coordinate is the pitch. -/
theorem closes_at_the_pitch (h : SpiralReading R) : R ((pitch : ℂ) * I) = 1 := by
  obtain ⟨g, hg⟩ := lattice_is_realised (α := Empty) 1
  have := h.closes_with_the_return g
  rw [hg] at this
  simpa using this

/-- **F — the mediator's axis is a winding reading closing at the pitch.** -/
theorem the_mediator_axis_is_a_winding_reading (h : SpiralReading R) :
    WindingReading pitch (fun θ : ℝ => R ((θ : ℂ) * I)) where
  identity := by simp [h.identity]
  compose := fun a b => by
    show R (((a + b : ℝ) : ℂ) * I) = R ((a : ℂ) * I) * R ((b : ℂ) * I)
    rw [← h.compose]; push_cast; ring_nf
  isometric := the_mediator_axis_is_isometric h
  closes_at_the_step := closes_at_the_pitch h
  not_everywhere_the_bedrock := h.not_everywhere_the_bedrock
  the_leg_carries_the_direction := h.the_leg_carries_the_direction

/-- **F — THE LEG READS ON ONE SIDE OF THE RADIAL AXIS**: within one leg the reading is never on the
radial register, and it is continuous by the leg's direction. -/
theorem SpiralReading.one_side (h : SpiralReading R) :
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ pitch / 2 → 0 ≤ (R ((θ : ℂ) * I)).im) ∨
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ pitch / 2 → (R ((θ : ℂ) * I)).im ≤ 0) :=
  (the_mediator_axis_is_a_winding_reading h).one_side pitch_pos

/-- **F — THE SPIRAL READING CLOSES FIRST AT THE FORWARD STEP**: no positive step on the mediator's axis
shorter than the pitch reads as the bedrock. -/
theorem SpiralReading.closes_first_at_the_forward_step (h : SpiralReading R) (θ : ℝ) (h0 : 0 < θ)
    (h1 : θ < pitch) : R ((θ : ℂ) * I) ≠ 1 :=
  (the_mediator_axis_is_a_winding_reading h).closes_first_at_the_step pitch_pos θ h0 h1

/-- **F — THE SPIRAL READING IS FORCED, AS THE SPIRAL OR ITS MIRROR.** -/
theorem the_spiral_reading_is_forced (h : SpiralReading R) :
    (∀ z, R z = spiralRead z) ∨ (∀ z, R z = (starRingEnd ℂ) (spiralRead z)) := by
  have hz : ∀ z : ℂ, z = ((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * I := fun z => (Complex.re_add_im z).symm
  have hrad : ∀ x : ℝ, R (x : ℂ) = spiralRead (x : ℂ) := fun x => by
    rw [h.reads_the_radial_axis, spiralRead_ofReal]
  rcases the_winding_reading_is_forced pitch_pos (the_mediator_axis_is_a_winding_reading h) with hw | hw
  · left; intro z
    have hiso : R ((z.im : ℂ) * I) = spiralRead ((z.im : ℂ) * I) := by
      rw [← the_winding_at_the_pitch_is_the_spiral]; exact hw z.im
    rw [hz z, h.compose, hrad, hiso, ← spiralRead_add]
  · right; intro z
    have hiso : R ((z.im : ℂ) * I) = (starRingEnd ℂ) (spiralRead ((z.im : ℂ) * I)) := by
      rw [← the_winding_at_the_pitch_is_the_spiral]; exact hw z.im
    have hr : R (z.re : ℂ) = (starRingEnd ℂ) (spiralRead (z.re : ℂ)) := by
      rw [hrad, spiralRead_ofReal, Complex.conj_ofReal]
    rw [hz z, h.compose, hr, hiso, ← map_mul, ← spiralRead_add]

/-- **F — A SPIRAL READING IDENTIFIES EXACTLY THE RETURN'S REACH**, in either presentation. -/
theorem SpiralReading.identifies_the_returns_reach (h : SpiralReading R) (θ : ℝ) :
    R ((θ : ℂ) * I) = 1 ↔ ∃ g : GenC Empty, isoCoord g = θ := by
  have hk := (the_mediator_axis_is_a_winding_reading h).identifies_the_returns_reach pitch_pos θ
  simp only at hk
  rw [hk]
  have hr := Set.ext_iff.mp (range_isoCoord_eq_lattice (α := Empty)) θ
  simp only [Set.mem_range, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul] at hr
  rw [hr]
  constructor
  · rintro ⟨n, rfl⟩; exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩; exact ⟨n, rfl⟩

/-- **F — and the return's reach is the pitch lattice.** -/
theorem SpiralReading.kernel_is_the_pitch_lattice (h : SpiralReading R) (θ : ℝ) :
    R ((θ : ℂ) * I) = 1 ↔ ∃ n : ℤ, θ = n * pitch :=
  (the_mediator_axis_is_a_winding_reading h).identifies_the_returns_reach pitch_pos θ

/-- **F — it reaches the half-turn**: half the deck step reads `−1`, in either presentation. -/
theorem SpiralReading.reaches_the_half_turn (h : SpiralReading R) :
    R (((pitch / 2 : ℝ) : ℂ) * I) = -1 :=
  the_half_step_is_the_half_turn pitch_pos (the_mediator_axis_is_a_winding_reading h)

/-- **F — THE QUARTER-STEP READS A MEDIATOR OF THE RADIAL PAIR, OFF THE RADIAL REGISTER.** It squares to
the half-turn `φψ = −1`, and no element of the radial register squares to `φψ`
(`MutualForcingNoSelfMediation.no_real_radial_mediator`). -/
theorem SpiralReading.the_quarter_reads_a_radial_mediator (h : SpiralReading R) :
    R (((pitch / 4 : ℝ) : ℂ) * I) * R (((pitch / 4 : ℝ) : ℂ) * I) = -1 ∧
      (R (((pitch / 4 : ℝ) : ℂ) * I)).im ≠ 0 := by
  have hsq : R (((pitch / 4 : ℝ) : ℂ) * I) * R (((pitch / 4 : ℝ) : ℂ) * I) = -1 := by
    rw [← h.compose, ← h.reaches_the_half_turn]; congr 1; push_cast; ring
  refine ⟨hsq, fun him => ?_⟩
  apply RET.Convergence.MutualForcingNoSelfMediation.no_real_radial_mediator
  refine ⟨(R (((pitch / 4 : ℝ) : ℂ) * I)).re, ?_⟩
  have hre := congrArg Complex.re hsq
  simp only [Complex.mul_re, him, mul_zero, sub_zero, Complex.neg_re, Complex.one_re] at hre
  rw [RET.Convergence.MutualForcingNoSelfMediation.phi_mul_psi', sq]; exact hre

end spiral

/-- **F — the mirror of a spiral reading is a spiral reading.** -/
theorem SpiralReading.mirror {R : ℂ → ℂ} (h : SpiralReading R) :
    SpiralReading (fun z => (starRingEnd ℂ) (R z)) where
  identity := by simp [h.identity]
  compose := fun z w => by simp [h.compose]
  no_privileged_orientation := fun z => by simp [h.no_privileged_orientation]
  carries_the_direction := fun a b hab => by simpa using h.carries_the_direction hab
  reads_the_generator := by simpa using h.reads_the_generator
  closes_with_the_return := fun g => by simp [h.closes_with_the_return g]
  not_everywhere_the_bedrock := by
    obtain ⟨θ, hθ⟩ := h.not_everywhere_the_bedrock
    exact ⟨θ, fun hc => hθ (by simpa using congrArg (starRingEnd ℂ) hc)⟩
  the_leg_carries_the_direction := fun a ha b hb hab => by
    simpa using h.the_leg_carries_the_direction ha hb hab

/-- **F — the spiral reads the quarter-step as the quarter-turn `i`.** -/
theorem spiralRead_quarter_step : spiralRead (((pitch / 4 : ℝ) : ℂ) * I) = I := by
  rw [← the_winding_at_the_pitch_is_the_spiral]
  unfold winding
  have e : 2 * Real.pi / pitch * (pitch / 4) = Real.pi / 2 := by field_simp [pitch_pos.ne']; ring
  rw [e]
  exact RET.Convergence.MutualForcingNoSelfMediation.radial_mediator_is_quarter_turn

/-- **F — and `spiralRead` is one.** -/
theorem spiralRead_is_a_spiral_reading : SpiralReading spiralRead where
  identity := spiralRead_zero
  compose := spiralRead_add
  no_privileged_orientation := fun z => by
    unfold spiralRead
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal]
  carries_the_direction := fun a b hab => by
    simp only [spiralRead_ofReal, Complex.ofReal_re]
    exact RET.Convergence.TheRadialRegisterIsTheLimitOfTheHalvings.scaleAddress_is_a_radial_reading.carries_the_direction hab
  reads_the_generator := by
    have := spiralRead_ofReal 1
    push_cast at this
    rw [this, Complex.ofReal_re]
    exact RET.Convergence.TheRadialRegisterIsTheLimitOfTheHalvings.scaleAddress_is_a_radial_reading.reads_the_generator
  closes_with_the_return := fun g => by
    rw [isoCoord_eq_degree_mul_pitch, spiralRead_eq_one_iff]
    exact ⟨RET.Convergence.GPNStrongIntegerBase.degree g, by push_cast; ring⟩
  not_everywhere_the_bedrock := by
    obtain ⟨θ, hθ⟩ := (the_winding_is_a_winding_reading pitch_pos).not_everywhere_the_bedrock
    exact ⟨θ, by rw [← the_winding_at_the_pitch_is_the_spiral]; exact hθ⟩
  the_leg_carries_the_direction := fun a ha b hb hab => by
    simp only
    rw [← the_winding_at_the_pitch_is_the_spiral, ← the_winding_at_the_pitch_is_the_spiral]
    exact (the_winding_is_a_winding_reading pitch_pos).the_leg_carries_the_direction ha hb hab

/-- **F — THE TWO PRESENTATIONS ARE EXCHANGED BY THE REVERSAL.** The mirror spiral `conj ∘ spiralRead`
is a spiral reading; it is `spiralRead` with the isometric coordinate reversed; the reversal carries
each presentation to the other; and the two differ, the spiral reading the quarter-step as `i` and the
mirror as `−i`. -/
theorem the_reversal_exchanges_the_two_presentations :
    SpiralReading (fun z => (starRingEnd ℂ) (spiralRead z)) ∧
    (∀ z, (starRingEnd ℂ) (spiralRead z) = spiralRead ((starRingEnd ℂ) z)) ∧
    (∀ z, (starRingEnd ℂ) ((starRingEnd ℂ) (spiralRead z)) = spiralRead z) ∧
    spiralRead (((pitch / 4 : ℝ) : ℂ) * I) = I ∧
    (starRingEnd ℂ) (spiralRead (((pitch / 4 : ℝ) : ℂ) * I)) = -I ∧
    (fun z => (starRingEnd ℂ) (spiralRead z)) ≠ spiralRead := by
  refine ⟨spiralRead_is_a_spiral_reading.mirror,
    fun z => (spiralRead_is_a_spiral_reading.no_privileged_orientation z).symm,
    fun z => Complex.conj_conj _, spiralRead_quarter_step, by rw [spiralRead_quarter_step]; simp, ?_⟩
  intro hC
  have h1 := congrFun hC (((pitch / 4 : ℝ) : ℂ) * I)
  simp only [spiralRead_quarter_step] at h1
  have h2 := congrArg Complex.im h1
  simp at h2
  norm_num at h2

/-- **F — THE SPIRAL READINGS ARE EXACTLY THE TWO PRESENTATIONS.** A reading is a spiral reading
exactly when it is `spiralRead` or its mirror. -/
theorem spiral_readings_are_the_two_presentations (R : ℂ → ℂ) :
    SpiralReading R ↔ (R = spiralRead ∨ R = fun z => (starRingEnd ℂ) (spiralRead z)) := by
  constructor
  · intro h
    rcases the_spiral_reading_is_forced h with h1 | h1
    · exact Or.inl (funext h1)
    · exact Or.inr (funext h1)
  · rintro (rfl | rfl)
    · exact spiralRead_is_a_spiral_reading
    · exact spiralRead_is_a_spiral_reading.mirror

/-! ## §4 — the remaining clauses are load-bearing -/

/-- The **half-rate winding**: the spiral's radial part with half its winding rate. -/
noncomputable def halfRate (z : ℂ) : ℂ := Complex.exp ((systole : ℂ) * ((z.re : ℂ) + (z.im / 2 : ℝ) * I))

/-- **F — WITHOUT THE RETURN'S CLOSURE, the half-rate winding remains.** It is a reading, privileges no
orientation, carries the direction, reads one rung's real part as a leg's generator stretch, closes at
no positive step shorter than the pitch, its leg carries the passage's direction, and it reads the
return's step as `−1`. -/
theorem closing_with_the_return_is_load_bearing :
    halfRate 0 = 1 ∧ (∀ z w, halfRate (z + w) = halfRate z * halfRate w) ∧
    (∀ z, halfRate ((starRingEnd ℂ) z) = (starRingEnd ℂ) (halfRate z)) ∧
    Monotone (fun x : ℝ => (halfRate (x : ℂ)).re) ∧ IsALegsGeneratorStretch (halfRate 1).re ∧
    (∀ θ : ℝ, 0 < θ → θ < pitch → halfRate ((θ : ℂ) * I) ≠ 1) ∧
    AntitoneOn (fun θ : ℝ => (halfRate ((θ : ℂ) * I)).re) (Set.Icc 0 (pitch / 2)) ∧
    halfRate ((pitch : ℂ) * I) = -1 := by
  have hreal : ∀ x : ℝ, halfRate (x : ℂ) = spiralRead (x : ℂ) := fun x => by
    simp [halfRate, spiralRead]
  have hiso : ∀ θ : ℝ, halfRate ((θ : ℂ) * I) = winding pitch (θ / 2) := fun θ => by
    rw [the_winding_at_the_pitch_is_the_spiral]
    simp [halfRate, spiralRead]
  have hS := spiralRead_is_a_spiral_reading
  refine ⟨by simp [halfRate], fun z w => ?_, fun z => ?_, ?_, ?_, fun θ h0 h1 => ?_, fun a ha b hb hab => ?_, ?_⟩
  · unfold halfRate; rw [← Complex.exp_add]; congr 1
    apply Complex.ext <;> simp <;> ring
  · have hform : ∀ w : ℂ, halfRate w =
        Complex.exp (((systole * w.re : ℝ) : ℂ) + ((systole * (w.im / 2) : ℝ) : ℂ) * I) := by
      intro w; unfold halfRate; congr 1; push_cast; ring
    rw [hform, hform, ← Complex.exp_conj]
    congr 1
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_re,
      Complex.conj_im]
    push_cast; ring
  · intro a b hab; simp only [hreal]; exact hS.carries_the_direction hab
  · have := hreal 1; push_cast at this; rw [this]; exact hS.reads_the_generator
  · rw [hiso]
    exact (the_winding_is_a_winding_reading pitch_pos).closes_first_at_the_step pitch_pos (θ / 2)
      (by linarith) (by linarith [pitch_pos])
  · simp only [hiso]
    exact (the_winding_is_a_winding_reading pitch_pos).the_leg_carries_the_direction
      ⟨by linarith [ha.1], by linarith [ha.2, pitch_pos]⟩ ⟨by linarith [hb.1], by linarith [hb.2, pitch_pos]⟩
      (by linarith)
  · rw [hiso]
    exact the_half_step_is_the_half_turn pitch_pos (the_winding_is_a_winding_reading pitch_pos)

/-- The **radial-only reading**: the spiral's radial part, constant along the mediator's axis. -/
noncomputable def radialOnly (z : ℂ) : ℂ := spiralRead (z.re : ℂ)

/-- **F — WITHOUT `not_everywhere_the_bedrock`, the radial-only reading remains.** It is a reading,
privileges no orientation, carries the direction, reads one rung's real part as a leg's generator stretch,
reads every cascade term's isometric coordinate as the bedrock, its leg carries the passage's direction,
and it reads every point of the mediator's axis as the bedrock. -/
theorem the_radial_only_reading_is_load_bearing :
    radialOnly 0 = 1 ∧ (∀ z w, radialOnly (z + w) = radialOnly z * radialOnly w) ∧
    (∀ z, radialOnly ((starRingEnd ℂ) z) = (starRingEnd ℂ) (radialOnly z)) ∧
    Monotone (fun x : ℝ => (radialOnly (x : ℂ)).re) ∧ IsALegsGeneratorStretch (radialOnly 1).re ∧
    (∀ g : GenC Empty, radialOnly ((isoCoord g : ℂ) * I) = 1) ∧
    AntitoneOn (fun θ : ℝ => (radialOnly ((θ : ℂ) * I)).re) (Set.Icc 0 (pitch / 2)) ∧
    ∀ θ : ℝ, radialOnly ((θ : ℂ) * I) = 1 := by
  have hS := spiralRead_is_a_spiral_reading
  have h1 : ∀ θ : ℝ, radialOnly ((θ : ℂ) * I) = 1 := fun θ => by simp [radialOnly, spiralRead_zero]
  have hreal : ∀ x : ℝ, radialOnly x = spiralRead x := fun x => by simp [radialOnly]
  refine ⟨by simp [radialOnly, spiralRead_zero], fun z w => ?_, fun z => ?_, ?_, ?_, fun g => h1 _,
    fun a _ b _ _ => by simp only [h1]; exact le_rfl, h1⟩
  · simp only [radialOnly, Complex.add_re]; push_cast; exact spiralRead_add _ _
  · simp only [radialOnly, Complex.conj_re, spiralRead_ofReal, Complex.conj_ofReal]
  · intro a b hab; simp only [hreal]; exact hS.carries_the_direction hab
  · have := hreal 1; push_cast at this; rw [this]; exact hS.reads_the_generator

/-! ## §5 — the pitch is one forward step, the ratio of the halving towers -/

/-- **F — THE LEAST STEP AT WHICH A SPIRAL READING CLOSES IS THE RATIO OF THE HALVING TOWERS.** -/
theorem SpiralReading.the_least_closing_step_is_the_towers_ratio {R : ℂ → ℂ} (h : SpiralReading R) :
    IsLeast {θ : ℝ | 0 < θ ∧ R ((θ : ℂ) * I) = 1} nativePitch := by
  rw [nativePitch_eq_pitch]
  refine ⟨⟨pitch_pos, closes_at_the_pitch h⟩, ?_⟩
  rintro θ ⟨hθ, h1⟩
  by_contra hlt
  push_neg at hlt
  exact (the_mediator_axis_is_a_winding_reading h).closes_first_at_the_step pitch_pos θ hθ hlt h1

/-- **F — ONE FORWARD STEP DISPLACES THE ISOMETRIC COORDINATE BY THE RATIO OF THE HALVING TOWERS.** -/
theorem one_forward_step_is_the_towers_ratio (L : TowerLevel) (x : GenC Empty) :
    isoCoord (GenC.fwd L x) - isoCoord x = nativePitch := by
  rw [nativePitch_eq_pitch]
  exact (RET.Convergence.ThePitchIsTheLeastIsometricPeriod.one_forward_step_is_the_least_period L x).2

/-- **F — the turning seed is the trace of the forced half-step.** For every winding reading of the
return's step, the half-step `χ(p/2)` read with its inverse is the turning tower's seed. -/
theorem the_turning_seed_is_the_half_step {p : ℝ} (hp : 0 < p) {χ : ℝ → ℂ}
    (h : RET.Convergence.TheSpiralReadingIsForced.WindingReading p χ) :
    χ (p / 2) + (χ (p / 2))⁻¹ = ((turnTrace 0 : ℝ) : ℂ) := by
  rw [RET.Convergence.TheSpiralReadingIsForced.the_half_step_is_the_half_turn hp h]
  simp [turnTrace]
  norm_num




/-! ## §6 — capstone -/

/-- **F (capstone) — the spiral reading is forced, as two presentations of one closure.**

(i) On the mediator's axis, a winding reading — isometric, closing at the step, not reading every point as
the bedrock, its leg carrying the passage's direction — closes first at the step, reads one leg on one
side of the radial axis, is the
winding `exp(2πiθ/p)` or its mirror, and identifies exactly the multiples of the step.
(ii) On the whole closure coordinate, a spiral reading is `spiralRead` or its mirror, and each is one;
the reversal exchanges them and they differ. A spiral reading identifies exactly the return's reach, and
reads the quarter-step as a mediator of the radial pair, off the radial register.
(iii) Without the return's closure the half-rate winding reads the return's step as `−1`; without
`not_everywhere_the_bedrock` the radial-only reading reads every point of the mediator's axis as the
bedrock.
(iv) The least step at which a spiral reading closes is the ratio of the halving towers, and one forward
step displaces the isometric coordinate by it. -/
theorem the_spiral_reading_is_forced_capstone :
    (∀ (p : ℝ), 0 < p → ∀ χ : ℝ → ℂ, WindingReading p χ →
      ((∀ θ, χ θ = winding p θ) ∨ (∀ θ, χ θ = (starRingEnd ℂ) (winding p θ)))) ∧
    (∀ (p : ℝ), 0 < p → ∀ χ : ℝ → ℂ, WindingReading p χ → ∀ θ, χ θ = 1 ↔ ∃ n : ℤ, θ = n * p) ∧
    (∀ p : ℝ, 0 < p → WindingReading p (winding p) ∧
      WindingReading p (fun θ => (starRingEnd ℂ) (winding p θ))) ∧
    (∀ R : ℂ → ℂ, SpiralReading R ↔
      (R = spiralRead ∨ R = fun z => (starRingEnd ℂ) (spiralRead z))) ∧
    (fun z => (starRingEnd ℂ) (spiralRead z)) ≠ spiralRead ∧
    (∀ R : ℂ → ℂ, SpiralReading R → ∀ θ : ℝ,
      R ((θ : ℂ) * I) = 1 ↔ ∃ g : GenC Empty, isoCoord g = θ) ∧
    (∀ R : ℂ → ℂ, SpiralReading R → (R (((pitch / 4 : ℝ) : ℂ) * I)).im ≠ 0) ∧
    halfRate ((pitch : ℂ) * I) = -1 ∧
    (∀ θ : ℝ, radialOnly ((θ : ℂ) * I) = 1) ∧
    (∀ R : ℂ → ℂ, SpiralReading R → IsLeast {θ : ℝ | 0 < θ ∧ R ((θ : ℂ) * I) = 1} nativePitch) ∧
    (∀ (L : TowerLevel) (x : GenC Empty), isoCoord (GenC.fwd L x) - isoCoord x = nativePitch) :=
  ⟨fun p hp χ h => the_winding_reading_is_forced hp h,
   fun p hp χ h θ => h.identifies_the_returns_reach hp θ,
   fun p hp => ⟨the_winding_is_a_winding_reading hp, the_mirror_winding_is_a_winding_reading hp⟩,
   spiral_readings_are_the_two_presentations,
   the_reversal_exchanges_the_two_presentations.2.2.2.2.2,
   fun _ h θ => h.identifies_the_returns_reach θ,
   fun _ h => h.the_quarter_reads_a_radial_mediator.2,
   closing_with_the_return_is_load_bearing.2.2.2.2.2.2.2,
   the_radial_only_reading_is_load_bearing.2.2.2.2.2.2.2,
   fun _ h => h.the_least_closing_step_is_the_towers_ratio,
   one_forward_step_is_the_towers_ratio⟩

/-! ## Axiom footprint -/

#print axioms Sided.the_half_step_is_the_half_turn
#print axioms Sided.the_halvings_agree
#print axioms Sided.winding_readings_are_equal
#print axioms Sided.the_winding_reading_is_forced
#print axioms WindingReading.the_halvings_pin_the_sectors
#print axioms WindingReading.small_steps_read_near_the_bedrock
#print axioms WindingReading.continuous
#print axioms WindingReading.the_leg_is_off_the_radial_register
#print axioms WindingReading.one_side
#print axioms the_winding_reading_is_forced
#print axioms WindingReading.identifies_the_returns_reach
#print axioms the_half_step_is_the_half_turn
#print axioms the_winding_is_a_winding_reading
#print axioms the_mirror_winding_is_a_winding_reading
#print axioms WindingReading.closes_first_at_the_step
#print axioms WindingReading.the_leg_is_not_the_bedrock
#print axioms the_winding_at_the_pitch_is_the_spiral
#print axioms SpiralReading.one_rung
#print axioms SpiralReading.reads_the_radial_axis
#print axioms the_mediator_axis_is_a_winding_reading
#print axioms SpiralReading.one_side
#print axioms the_spiral_reading_is_forced
#print axioms SpiralReading.identifies_the_returns_reach
#print axioms SpiralReading.kernel_is_the_pitch_lattice
#print axioms SpiralReading.reaches_the_half_turn
#print axioms SpiralReading.the_quarter_reads_a_radial_mediator
#print axioms SpiralReading.mirror
#print axioms spiralRead_is_a_spiral_reading
#print axioms the_reversal_exchanges_the_two_presentations
#print axioms spiral_readings_are_the_two_presentations
#print axioms closing_with_the_return_is_load_bearing
#print axioms the_radial_only_reading_is_load_bearing
#print axioms the_bedrock_reading_is_load_bearing
#print axioms SpiralReading.closes_first_at_the_forward_step
#print axioms SpiralReading.the_least_closing_step_is_the_towers_ratio
#print axioms one_forward_step_is_the_towers_ratio
#print axioms the_turning_seed_is_the_half_step
#print axioms the_spiral_reading_is_forced_capstone

end RET.Convergence.TheSpiralReadingIsForced
