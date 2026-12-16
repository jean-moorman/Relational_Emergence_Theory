/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCollectivePhaseIsTheAngleOfTheEvenAndOddCubics — for a pair reading `s + r cos(δ + 2πa/3)` the
  cubed deviations sum to `(3/4) r³ cos 3δ` and the product of the three differences is
  `(3√3/4) r³ sin 3δ`; two positions read alike exactly when `sin 3δ = 0`; exchanging two positions
  keeps the first and negates the second, so it carries `3δ` to `−3δ`; and on the forced winding
  reading a rational fraction of the step reads as a root of unity, while a nonzero rational number of
  radians is read at no rational fraction of the step

## §1 — the two cubics

For `pairReading s r δ` (`TheThreePositionReadingIsASingletAndARotatingPair`):

  * `evenCubic f := Σ (f a − mean)³ = (3/4) r³ cos 3δ` (`the_even_cubic`);
  * `oddCubic f := (f 0 − f 1)(f 1 − f 2)(f 2 − f 0) = (3√3/4) r³ sin 3δ` (`the_odd_cubic`).

So `(evenCubic, oddCubic / √3) = (3/4) r³ (cos 3δ, sin 3δ)`: the collective phase `3δ` is the polar
angle of the two cubics.

## §2 — coincidence and the exchange of two positions

  * two of the three positions read alike exactly when `oddCubic f = 0`
    (`odd_cubic_zero_iff_two_alike`); for `r ≠ 0` that is exactly `sin 3δ = 0`
    (`two_alike_iff_sin_three_delta`), and then `cos 3δ = 1` or `cos 3δ = −1`
    (`two_alike_cos_three_delta`);
  * exchanging two positions keeps `evenCubic` and negates `oddCubic`
    (`the_exchange_keeps_the_even_and_negates_the_odd`); so if the exchanged reading is
    `pairReading s' r' δ'` with `r ≠ 0`, then `cos 3δ' = cos 3δ` and `sin 3δ' = −sin 3δ`
    (`the_exchange_reverses_the_collective_phase`);
  * a reading fixed by an exchange of two positions has `sin 3δ = 0` (`exchange_fixed_has_no_odd_phase`).

## §3 — fractions of the step on the winding reading

For any `TheSpiralReadingIsForced.WindingReading p χ` with `p > 0`:

  * `χ (q · p) = exp(2πi q)` for every `q`, or `exp(−2πi q)` for every `q`, the two presentations
    (`a_fraction_of_the_step_reads_its_turn`), and for `q : ℚ`,
    `χ (q · p) ^ q.den = 1` (`a_rational_fraction_reads_a_root_of_unity`);
  * if `χ θ = exp(x i)` with `x` a nonzero rational, then `θ / p` is not rational
    (`a_rational_radian_is_no_rational_fraction_of_the_step`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheThreePositionReadingIsASingletAndARotatingPair
import RET.Convergence.TheSpiralReadingIsForced
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheCollectivePhaseIsTheAngleOfTheEvenAndOddCubics

open Real
open RET.Foundations.GroundedRoutes.Correspondences.KoideZ3Rotation (z3_cos_sum z3_cos_sq_sum)
open RET.Convergence.TheThreePositionReadingIsASingletAndARotatingPair
  (pairReading pairReading_zero pairReading_one pairReading_two cos_two_pi_div_three
   sin_two_pi_div_three cos_four_pi_div_three sin_four_pi_div_three the_singlet_is_the_mean
   the_pair_amplitude_is_the_spread the_presentation_is_determined)
open RET.Convergence.TheSpiralReadingIsForced (WindingReading winding the_winding_reading_is_forced)

/-! ## §1 — the two cubics -/

/-- The mean of a reading. -/
noncomputable def mean (f : Fin 3 → ℝ) : ℝ := (f 0 + f 1 + f 2) / 3

/-- The **even cubic**: the sum of the cubed deviations from the mean. -/
noncomputable def evenCubic (f : Fin 3 → ℝ) : ℝ :=
  (f 0 - mean f) ^ 3 + (f 1 - mean f) ^ 3 + (f 2 - mean f) ^ 3

/-- The **odd cubic**: the product of the three differences. -/
def oddCubic (f : Fin 3 → ℝ) : ℝ := (f 0 - f 1) * (f 1 - f 2) * (f 2 - f 0)

theorem mean_pairReading (s r δ : ℝ) : mean (pairReading s r δ) = s :=
  (the_singlet_is_the_mean s r δ).symm

theorem cos_cube (x : ℝ) : Real.cos x ^ 3 = (Real.cos (3 * x) + 3 * Real.cos x) / 4 := by
  rw [Real.cos_three_mul]; ring

/-- **F — THE EVEN CUBIC IS `(3/4) r³ cos 3δ`.** -/
theorem the_even_cubic (s r δ : ℝ) :
    evenCubic (pairReading s r δ) = 3 / 4 * r ^ 3 * Real.cos (3 * δ) := by
  unfold evenCubic
  rw [mean_pairReading, pairReading_zero, pairReading_one, pairReading_two]
  have h1 : Real.cos (3 * (δ + 2 * π / 3)) = Real.cos (3 * δ) := by
    rw [show 3 * (δ + 2 * π / 3) = 3 * δ + 2 * π by ring, Real.cos_add_two_pi]
  have h2 : Real.cos (3 * (δ + 4 * π / 3)) = Real.cos (3 * δ) := by
    rw [show 3 * (δ + 4 * π / 3) = 3 * δ + 2 * π + 2 * π by ring, Real.cos_add_two_pi,
      Real.cos_add_two_pi]
  have hs := z3_cos_sum δ
  have e : (s + r * Real.cos δ - s) ^ 3 + (s + r * Real.cos (δ + 2 * π / 3) - s) ^ 3 +
      (s + r * Real.cos (δ + 4 * π / 3) - s) ^ 3 =
      r ^ 3 * (Real.cos δ ^ 3 + Real.cos (δ + 2 * π / 3) ^ 3 + Real.cos (δ + 4 * π / 3) ^ 3) := by
    ring
  rw [e, cos_cube, cos_cube, cos_cube, h1, h2]
  linear_combination (3 / 4 * r ^ 3) * hs

/-- **F — THE ODD CUBIC IS `(3√3/4) r³ sin 3δ`.** -/
theorem the_odd_cubic (s r δ : ℝ) :
    oddCubic (pairReading s r δ) = 3 * Real.sqrt 3 / 4 * r ^ 3 * Real.sin (3 * δ) := by
  unfold oddCubic
  rw [pairReading_zero, pairReading_one, pairReading_two, Real.cos_add, Real.cos_add,
    cos_two_pi_div_three, sin_two_pi_div_three, cos_four_pi_div_three, sin_four_pi_div_three,
    Real.sin_three_mul]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp := Real.sin_sq_add_cos_sq δ
  linear_combination (-(r ^ 3 * Real.sqrt 3 * Real.sin δ ^ 3 / 4)) * h3 +
    (9 / 4 * r ^ 3 * Real.sqrt 3 * Real.sin δ) * hp

/-! ## §2 — coincidence and the exchange of two positions -/

/-- **F — TWO POSITIONS READ ALIKE EXACTLY WHEN THE ODD CUBIC VANISHES.** -/
theorem odd_cubic_zero_iff_two_alike (f : Fin 3 → ℝ) :
    oddCubic f = 0 ↔ f 0 = f 1 ∨ f 1 = f 2 ∨ f 2 = f 0 := by
  unfold oddCubic
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · left; linarith
      · right; left; linarith
    · right; right; linarith
  · rintro (h | h | h) <;> rw [h] <;> ring

/-- **F — FOR `r ≠ 0`, TWO POSITIONS READ ALIKE EXACTLY WHEN `sin 3δ = 0`.** -/
theorem two_alike_iff_sin_three_delta (s r δ : ℝ) (hr : r ≠ 0) :
    (pairReading s r δ 0 = pairReading s r δ 1 ∨ pairReading s r δ 1 = pairReading s r δ 2 ∨
      pairReading s r δ 2 = pairReading s r δ 0) ↔ Real.sin (3 * δ) = 0 := by
  rw [← odd_cubic_zero_iff_two_alike, the_odd_cubic]
  have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hc : 3 * Real.sqrt 3 / 4 * r ^ 3 ≠ 0 := by
    have : r ^ 3 ≠ 0 := pow_ne_zero 3 hr
    positivity
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h1
    · exact absurd h1 hc
    · exact h1
  · intro h; rw [h, mul_zero]

/-- **F — and then `cos 3δ` is `1` or `−1`.** -/
theorem two_alike_cos_three_delta (δ : ℝ) (h : Real.sin (3 * δ) = 0) :
    Real.cos (3 * δ) = 1 ∨ Real.cos (3 * δ) = -1 := by
  have hp := Real.sin_sq_add_cos_sq (3 * δ)
  rw [h] at hp
  have : (Real.cos (3 * δ) - 1) * (Real.cos (3 * δ) + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with h1 | h1
  · left; linarith
  · right; linarith

/-- **F — EXCHANGING TWO POSITIONS KEEPS THE EVEN CUBIC AND NEGATES THE ODD ONE.** -/
theorem the_exchange_keeps_the_even_and_negates_the_odd (f : Fin 3 → ℝ) (i j : Fin 3)
    (hij : i ≠ j) :
    evenCubic (f ∘ Equiv.swap i j) = evenCubic f ∧ oddCubic (f ∘ Equiv.swap i j) = -oddCubic f := by
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [evenCubic, oddCubic, mean, Function.comp, Equiv.swap_apply_def] <;>
    constructor <;> ring

/-- **F — THE EXCHANGE OF TWO POSITIONS REVERSES THE COLLECTIVE PHASE.** -/
theorem the_exchange_reverses_the_collective_phase (s r δ s' r' δ' : ℝ) (hr : 0 < r)
    (hr' : 0 ≤ r') (i j : Fin 3) (hij : i ≠ j)
    (h : pairReading s r δ ∘ Equiv.swap i j = pairReading s' r' δ') :
    Real.cos (3 * δ') = Real.cos (3 * δ) ∧ Real.sin (3 * δ') = -Real.sin (3 * δ) := by
  obtain ⟨he, ho⟩ := the_exchange_keeps_the_even_and_negates_the_odd (pairReading s r δ) i j hij
  rw [h] at he ho
  -- the amplitude is the same
  have hm : mean (pairReading s' r' δ') = mean (pairReading s r δ) := by
    rw [← h]
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [mean, Function.comp, Equiv.swap_apply_def] <;> ring
  rw [mean_pairReading, mean_pairReading] at hm
  have hsp : r' ^ 2 = r ^ 2 := by
    rw [the_pair_amplitude_is_the_spread s' r' δ', the_pair_amplitude_is_the_spread s r δ, ← h, hm]
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [Function.comp, Equiv.swap_apply_def] <;> ring
  have hrr : r' = r := by nlinarith [sq_nonneg (r - r'), sq_nonneg (r + r')]
  subst hrr
  rw [the_even_cubic, the_even_cubic] at he
  rw [the_odd_cubic, the_odd_cubic] at ho
  have hc : (0 : ℝ) < 3 / 4 * r' ^ 3 := by positivity
  have hd : (0 : ℝ) < 3 * Real.sqrt 3 / 4 * r' ^ 3 := by positivity
  constructor
  · exact mul_left_cancel₀ hc.ne' he
  · have : 3 * Real.sqrt 3 / 4 * r' ^ 3 * Real.sin (3 * δ') =
        3 * Real.sqrt 3 / 4 * r' ^ 3 * (-Real.sin (3 * δ)) := by rw [ho]; ring
    exact mul_left_cancel₀ hd.ne' this

/-- **F — A READING FIXED BY AN EXCHANGE OF TWO POSITIONS HAS NO ODD PHASE.** -/
theorem exchange_fixed_has_no_odd_phase (s r δ : ℝ) (i j : Fin 3) (hij : i ≠ j)
    (h : pairReading s r δ ∘ Equiv.swap i j = pairReading s r δ) :
    oddCubic (pairReading s r δ) = 0 ∧ (r ≠ 0 → Real.sin (3 * δ) = 0) := by
  have ho := (the_exchange_keeps_the_even_and_negates_the_odd (pairReading s r δ) i j hij).2
  rw [h] at ho
  have h0 : oddCubic (pairReading s r δ) = 0 := by linarith
  refine ⟨h0, fun hr => ?_⟩
  exact (two_alike_iff_sin_three_delta s r δ hr).mp ((odd_cubic_zero_iff_two_alike _).mp h0)

/-! ## §3 — fractions of the step on the winding reading -/

section winding

variable {p : ℝ} {χ : ℝ → ℂ}

/-- **F — A FRACTION `q` OF THE STEP READS AS THE TURN `exp(2πi q)`, OR AS ITS MIRROR `exp(−2πi q)`.** -/
theorem a_fraction_of_the_step_reads_its_turn (hp : 0 < p) (h : WindingReading p χ) :
    (∀ q : ℝ, χ (q * p) = Complex.exp (((2 * π * q : ℝ) : ℂ) * Complex.I)) ∨
    (∀ q : ℝ, χ (q * p) = Complex.exp (((2 * π * (-q) : ℝ) : ℂ) * Complex.I)) := by
  rcases the_winding_reading_is_forced hp h with hw | hw
  · left; intro q
    rw [hw, winding]
    congr 3
    field_simp
  · right; intro q
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [hw, winding, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    field_simp

/-- **F — A RATIONAL FRACTION OF THE STEP READS AS A ROOT OF UNITY.** -/
theorem a_rational_fraction_reads_a_root_of_unity (hp : 0 < p) (h : WindingReading p χ) (q : ℚ) :
    χ ((q : ℝ) * p) ^ q.den = 1 := by
  have hz := h.zmul ((q : ℝ) * p) (q.den : ℤ)
  have hq : ((q.den : ℤ) : ℝ) * ((q : ℝ) * p) = (q.num : ℝ) * p := by
    have : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
    push_cast
    linear_combination p * this
  rw [hq, h.zmul p q.num, h.closes_at_the_step, one_zpow] at hz
  rw [← zpow_natCast]
  exact hz.symm

/-- A nonzero rational number of radians is not the turn of a rational fraction. -/
theorem no_rational_turn_is_a_rational_radian (c x : ℚ) (hx : x ≠ 0)
    (hθ : Complex.exp (((2 * π * (c : ℝ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((x : ℝ) : ℂ) * Complex.I)) : False := by
  rw [Complex.exp_eq_exp_iff_exists_int] at hθ
  obtain ⟨n, hn⟩ := hθ
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re] at him
  have hrel : 2 * π * ((c : ℝ) - n) = (x : ℝ) := by
    have : 2 * π * (c : ℝ) = (x : ℝ) + n * (2 * π) := by
      simpa [Complex.ofReal_re, Complex.re_ofNat, Complex.im_ofNat] using him
    linarith
  have hqn : ((c : ℝ) - n) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hrel
    exact hx (by exact_mod_cast hrel.symm)
  apply irrational_pi
  refine ⟨x / (2 * (c - n)), ?_⟩
  push_cast
  field_simp
  linarith

/-- **F — A NONZERO RATIONAL NUMBER OF RADIANS IS READ AT NO RATIONAL FRACTION OF THE STEP**, in either
presentation. -/
theorem a_rational_radian_is_no_rational_fraction_of_the_step (hp : 0 < p) (h : WindingReading p χ)
    (θ : ℝ) (x : ℚ) (hx : x ≠ 0) (hθ : χ θ = Complex.exp (((x : ℝ) : ℂ) * Complex.I)) :
    ¬ ∃ q : ℚ, θ = q * p := by
  rintro ⟨q, rfl⟩
  rcases a_fraction_of_the_step_reads_its_turn hp h with hw | hw
  · rw [hw] at hθ
    exact no_rational_turn_is_a_rational_radian q x hx hθ
  · rw [hw] at hθ
    exact no_rational_turn_is_a_rational_radian (-q) x hx (by push_cast at hθ ⊢; exact hθ)

end winding

/-! ## §4 — capstone -/

/-- **F (capstone) — the collective phase is the angle of the even and odd cubics.**

(i) For a pair reading the even cubic is `(3/4) r³ cos 3δ` and the odd cubic `(3√3/4) r³ sin 3δ`.
(ii) Two positions read alike exactly when the odd cubic vanishes, for `r ≠ 0` exactly when
`sin 3δ = 0`, and then `cos 3δ = ±1`.
(iii) Exchanging two positions keeps the even cubic and negates the odd; it carries
`(cos 3δ, sin 3δ)` to `(cos 3δ, −sin 3δ)`; a reading it fixes has no odd phase.
(iv) On a winding reading a rational fraction `q` of the step reads `exp(±2πi q)`, a root of unity; a
nonzero rational number of radians is read at no rational fraction of the step. -/
theorem the_collective_phase_is_the_angle_of_the_even_and_odd_cubics :
    (∀ s r δ : ℝ, evenCubic (pairReading s r δ) = 3 / 4 * r ^ 3 * Real.cos (3 * δ) ∧
      oddCubic (pairReading s r δ) = 3 * Real.sqrt 3 / 4 * r ^ 3 * Real.sin (3 * δ)) ∧
    (∀ f : Fin 3 → ℝ, oddCubic f = 0 ↔ f 0 = f 1 ∨ f 1 = f 2 ∨ f 2 = f 0) ∧
    (∀ s r δ : ℝ, r ≠ 0 →
      ((pairReading s r δ 0 = pairReading s r δ 1 ∨ pairReading s r δ 1 = pairReading s r δ 2 ∨
        pairReading s r δ 2 = pairReading s r δ 0) ↔ Real.sin (3 * δ) = 0)) ∧
    (∀ f : Fin 3 → ℝ, ∀ i j : Fin 3, i ≠ j →
      evenCubic (f ∘ Equiv.swap i j) = evenCubic f ∧ oddCubic (f ∘ Equiv.swap i j) = -oddCubic f) ∧
    (∀ s r δ s' r' δ' : ℝ, 0 < r → 0 ≤ r' → ∀ i j : Fin 3, i ≠ j →
      pairReading s r δ ∘ Equiv.swap i j = pairReading s' r' δ' →
      Real.cos (3 * δ') = Real.cos (3 * δ) ∧ Real.sin (3 * δ') = -Real.sin (3 * δ)) ∧
    (∀ (p : ℝ) (χ : ℝ → ℂ), 0 < p → WindingReading p χ →
      (∀ q : ℚ, χ ((q : ℝ) * p) ^ q.den = 1) ∧
      (∀ (θ : ℝ) (x : ℚ), x ≠ 0 → χ θ = Complex.exp (((x : ℝ) : ℂ) * Complex.I) →
        ¬ ∃ q : ℚ, θ = q * p)) :=
  ⟨fun s r δ => ⟨the_even_cubic s r δ, the_odd_cubic s r δ⟩, odd_cubic_zero_iff_two_alike,
   two_alike_iff_sin_three_delta, the_exchange_keeps_the_even_and_negates_the_odd,
   the_exchange_reverses_the_collective_phase,
   fun _ _ hp h => ⟨a_rational_fraction_reads_a_root_of_unity hp h,
     a_rational_radian_is_no_rational_fraction_of_the_step hp h⟩⟩

/-! ## Axiom footprint -/

#print axioms mean_pairReading
#print axioms cos_cube
#print axioms the_even_cubic
#print axioms the_odd_cubic
#print axioms odd_cubic_zero_iff_two_alike
#print axioms two_alike_iff_sin_three_delta
#print axioms two_alike_cos_three_delta
#print axioms the_exchange_keeps_the_even_and_negates_the_odd
#print axioms the_exchange_reverses_the_collective_phase
#print axioms exchange_fixed_has_no_odd_phase
#print axioms a_fraction_of_the_step_reads_its_turn
#print axioms a_rational_fraction_reads_a_root_of_unity
#print axioms no_rational_turn_is_a_rational_radian
#print axioms a_rational_radian_is_no_rational_fraction_of_the_step
#print axioms the_collective_phase_is_the_angle_of_the_even_and_odd_cubics

end RET.Convergence.TheCollectivePhaseIsTheAngleOfTheEvenAndOddCubics
