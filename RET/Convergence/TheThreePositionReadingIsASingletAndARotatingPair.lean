/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheThreePositionReadingIsASingletAndARotatingPair — a commutative readout of a Hurwitz unit into
  the nonzero complex numbers is `exp(2πi a/3)` for some `a < 3`; every real reading of the three
  positions is a singlet plus a pair rotating through `2π/3` per position, `s + r cos(δ + 2πa/3)`, with
  `s` the mean and `r² = (2/3) Σ (f a − s)²`; the shift by one position turns `δ` by `2π/3`; carried
  onto the positions, the reading squares to minus the sum of its squares, pairs with the shift-fixed
  axis `(1,1,1)` to the sum of its entries, and its sum of squares over its sum squared is
  `(2 + (r/s)²)/6`, with `(r/s)²/2` the squared tangent of its angle to the axis

## §1 — the readout lands on thirds of a turn

`CommutativeReadoutKeepsOnlyTheAspect.readout_cubes_to_one`: a composition-respecting map from the 24
units into a commutative group cubes to the unit. Into `ℂˣ` this places each value at
`exp(2πi a/3)`, `a < 3` (`readout_lands_on_a_third_of_a_turn`).

## §2 — every reading is a singlet plus a rotating pair

`pairReading s r δ` is the triple `s + r cos δ, s + r cos(δ + 2π/3), s + r cos(δ + 4π/3)`. Every
`f : Fin 3 → ℝ` is one, with `r ≥ 0` (`every_reading_is_a_pair_reading`). For any such presentation
`s` is the mean (`the_singlet_is_the_mean`) and `r² = (2/3) Σ (f a − s)²`
(`the_pair_amplitude_is_the_spread`); so `s` and `r` are determined by `f`, and the presentation places
no condition on `f`.

## §3 — the shift by one position

`pairReading s r δ (a + 1) = pairReading s r (δ + 2π/3) a` (`the_shift_turns_the_pair`). A reading
fixed by the shift is constant (`shift_fixed_iff_constant`), and a pair reading fixed by the shift has
`r = 0` (`shift_fixed_pair_reading_has_no_pair`).

## §4 — the reading carried onto the positions

`carryTriple f := pureQ (f 0) (f 1) (f 2)` over the reals. It squares to minus the sum of the squares
of its entries (`carried_square`); its pairing with itself is that sum (`carried_self_pairing`); its
pairing with `axis := pureQ 1 1 1` is the sum of its entries (`carried_axis_pairing`), and
`pairing axis axis = 3`. The axis is the shift-fixed direction. For a pair reading with `s ≠ 0`:

  * `pairing v v / pairing v axis ² = (2 + (r/s)²)/6` (`the_ratio_of_the_carried_reading`);
  * `(pairing v v · pairing axis axis − pairing v axis ²) / pairing v axis ² = (r/s)²/2`
    (`the_squared_tangent_to_the_axis`).

The half-turn about the first position (conjugation by `pureQ 1 0 0`) negates the other two entries,
keeps the self-pairing, and changes the pairing with the axis (`the_half_turn_keeps_the_square`,
`the_half_turn_moves_the_axis_pairing`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.CommutativeReadoutKeepsOnlyTheAspect
import RET.Convergence.TheSymmetricPartIsThePairingAndTheAntisymmetricPartIsTheBridge
import RET.Foundations.GroundedRoutes.Correspondences.KoideZ3Rotation
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheThreePositionReadingIsASingletAndARotatingPair

open Real
open RET.Neuro.BinaryTetrahedralUnits (HQ mul units)
open RET.Foundations.GroundedRoutes.Correspondences.KoideZ3Rotation (z3_cos_sum z3_cos_sq_sum)
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Convergence.ThePositionsAreTheAnticommutingUnits (pureQ pureQ_congr conjR conj_CD conj_CDCD
  square_is_minus_the_norm)
open RET.Convergence.TheSymmetricPartIsThePairingAndTheAntisymmetricPartIsTheBridge
  (sc pairing pairing_pure rotBy normSq lifts_preserve_pairing)

/-! ## §1 — the readout lands on thirds of a turn -/

/-- **F — A COMMUTATIVE READOUT INTO `ℂˣ` LANDS ON A THIRD OF A TURN.** -/
theorem readout_lands_on_a_third_of_a_turn (φ : HQ → ℂˣ)
    (hφ : ∀ x ∈ units, ∀ y ∈ units, φ (mul x y) = φ x * φ y) :
    ∀ x ∈ units, ∃ a : ℕ, a < 3 ∧
      Complex.exp (2 * π * Complex.I * ((a : ℂ) / 3)) = ((φ x : ℂˣ) : ℂ) := by
  intro x hx
  have h3 := RET.Convergence.CommutativeReadoutKeepsOnlyTheAspect.readout_cubes_to_one φ hφ x hx
  have hmem : φ x ∈ rootsOfUnity 3 ℂ := (mem_rootsOfUnity 3 (φ x)).mpr h3
  obtain ⟨i, hi, he⟩ := (Complex.mem_rootsOfUnity 3 (φ x)).mp hmem
  refine ⟨i, hi, ?_⟩
  rw [← he]
  push_cast
  rfl

/-! ## §2 — every reading is a singlet plus a rotating pair -/

theorem cos_two_pi_div_three : Real.cos (2 * π / 3) = -(1 / 2) := by
  rw [show (2 : ℝ) * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

theorem sin_two_pi_div_three : Real.sin (2 * π / 3) = Real.sqrt 3 / 2 := by
  rw [show (2 : ℝ) * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

theorem cos_four_pi_div_three : Real.cos (4 * π / 3) = -(1 / 2) := by
  rw [show (4 : ℝ) * π / 3 = π + π / 3 by ring, Real.cos_add, Real.cos_pi, Real.sin_pi,
    Real.cos_pi_div_three, Real.sin_pi_div_three]; ring

theorem sin_four_pi_div_three : Real.sin (4 * π / 3) = -(Real.sqrt 3 / 2) := by
  rw [show (4 : ℝ) * π / 3 = π + π / 3 by ring, Real.sin_add, Real.cos_pi, Real.sin_pi,
    Real.cos_pi_div_three, Real.sin_pi_div_three]; ring

/-- The **pair reading**: a singlet `s` plus a pair of amplitude `r` at phase `δ`, turning by `2π/3`
per position. -/
noncomputable def pairReading (s r δ : ℝ) : Fin 3 → ℝ :=
  ![s + r * Real.cos δ, s + r * Real.cos (δ + 2 * π / 3), s + r * Real.cos (δ + 4 * π / 3)]

theorem pairReading_zero (s r δ : ℝ) : pairReading s r δ 0 = s + r * Real.cos δ := rfl
theorem pairReading_one (s r δ : ℝ) : pairReading s r δ 1 = s + r * Real.cos (δ + 2 * π / 3) := rfl
theorem pairReading_two (s r δ : ℝ) : pairReading s r δ 2 = s + r * Real.cos (δ + 4 * π / 3) := rfl

/-- **F — EVERY READING OF THE THREE POSITIONS IS A PAIR READING.** -/
theorem every_reading_is_a_pair_reading (f : Fin 3 → ℝ) :
    ∃ s r δ : ℝ, 0 ≤ r ∧ f = pairReading s r δ := by
  set s := (f 0 + f 1 + f 2) / 3
  set x := (2 * f 0 - f 1 - f 2) / 3
  set y := (f 1 - f 2) / Real.sqrt 3
  set z : ℂ := ⟨x, -y⟩
  refine ⟨s, ‖z‖, Complex.arg z, norm_nonneg _, ?_⟩
  have hc := Complex.norm_mul_cos_arg z
  have hs := Complex.norm_mul_sin_arg z
  have hcz : z.re = x := rfl
  have hsz : z.im = -y := rfl
  rw [hcz] at hc; rw [hsz] at hs
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3ne : Real.sqrt 3 ≠ 0 := by positivity
  have hy : Real.sqrt 3 * y = f 1 - f 2 := by
    simp only [y]; field_simp
  funext a
  fin_cases a
  · show f 0 = s + ‖z‖ * Real.cos (Complex.arg z)
    rw [hc]; simp only [s, x]; ring
  · show f 1 = s + ‖z‖ * Real.cos (Complex.arg z + 2 * π / 3)
    rw [Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three]
    have : ‖z‖ * (Real.cos (Complex.arg z) * -(1 / 2) - Real.sin (Complex.arg z) * (Real.sqrt 3 / 2))
        = -(1 / 2) * (‖z‖ * Real.cos (Complex.arg z))
          - (Real.sqrt 3 / 2) * (‖z‖ * Real.sin (Complex.arg z)) := by ring
    rw [this, hc, hs]
    simp only [s, x]
    linear_combination (-(1 / 2) : ℝ) * hy
  · show f 2 = s + ‖z‖ * Real.cos (Complex.arg z + 4 * π / 3)
    rw [Real.cos_add, cos_four_pi_div_three, sin_four_pi_div_three]
    have : ‖z‖ * (Real.cos (Complex.arg z) * -(1 / 2)
          - Real.sin (Complex.arg z) * -(Real.sqrt 3 / 2))
        = -(1 / 2) * (‖z‖ * Real.cos (Complex.arg z))
          + (Real.sqrt 3 / 2) * (‖z‖ * Real.sin (Complex.arg z)) := by ring
    rw [this, hc, hs]
    simp only [s, x]
    linear_combination ((1 / 2) : ℝ) * hy

/-- **F — THE SINGLET IS THE MEAN.** -/
theorem the_singlet_is_the_mean (s r δ : ℝ) :
    s = (pairReading s r δ 0 + pairReading s r δ 1 + pairReading s r δ 2) / 3 := by
  rw [pairReading_zero, pairReading_one, pairReading_two]
  have := z3_cos_sum δ
  linear_combination (-(r / 3)) * this

/-- **F — THE PAIR'S SQUARED AMPLITUDE IS TWO THIRDS OF THE SPREAD ABOUT THE MEAN.** -/
theorem the_pair_amplitude_is_the_spread (s r δ : ℝ) :
    r ^ 2 = 2 / 3 * ((pairReading s r δ 0 - s) ^ 2 + (pairReading s r δ 1 - s) ^ 2 +
      (pairReading s r δ 2 - s) ^ 2) := by
  rw [pairReading_zero, pairReading_one, pairReading_two]
  have := z3_cos_sq_sum δ
  linear_combination (-(2 / 3 * r ^ 2)) * this

/-- **F — so the singlet and the pair's amplitude are determined by the reading.** -/
theorem the_presentation_is_determined (s r δ s' r' δ' : ℝ) (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (h : pairReading s r δ = pairReading s' r' δ') : s = s' ∧ r = r' := by
  have hs : s = s' := by
    rw [the_singlet_is_the_mean s r δ, the_singlet_is_the_mean s' r' δ', h]
  refine ⟨hs, ?_⟩
  have h1 := the_pair_amplitude_is_the_spread s r δ
  have h2 := the_pair_amplitude_is_the_spread s' r' δ'
  rw [h, ← hs] at h1
  rw [← hs] at h2
  have : r ^ 2 = r' ^ 2 := by rw [h1, h2]
  nlinarith [sq_nonneg (r - r'), sq_nonneg (r + r')]

/-! ## §3 — the shift by one position -/

/-- **F — THE SHIFT BY ONE POSITION TURNS THE PAIR BY `2π/3`.** -/
theorem the_shift_turns_the_pair (s r δ : ℝ) (a : Fin 3) :
    pairReading s r δ (a + 1) = pairReading s r (δ + 2 * π / 3) a := by
  fin_cases a
  · rfl
  · show s + r * Real.cos (δ + 4 * π / 3) = s + r * Real.cos (δ + 2 * π / 3 + 2 * π / 3)
    congr 2; ring
  · show s + r * Real.cos δ = s + r * Real.cos (δ + 2 * π / 3 + 4 * π / 3)
    rw [show δ + 2 * π / 3 + 4 * π / 3 = δ + 2 * π by ring, Real.cos_add_two_pi]

/-- **F — a reading fixed by the shift is constant.** -/
theorem shift_fixed_iff_constant (f : Fin 3 → ℝ) :
    (∀ a : Fin 3, f (a + 1) = f a) ↔ f 1 = f 0 ∧ f 2 = f 0 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl] at h0 h1
    exact ⟨h0, h1.trans h0⟩
  · rintro ⟨h1, h2⟩ a
    fin_cases a
    · exact h1
    · show f 2 = f 1; rw [h1, h2]
    · show f 0 = f 2; rw [h2]

/-- **F — a pair reading fixed by the shift has no pair.** -/
theorem shift_fixed_pair_reading_has_no_pair (s r δ : ℝ)
    (h : ∀ a : Fin 3, pairReading s r δ (a + 1) = pairReading s r δ a) : r = 0 := by
  obtain ⟨h1, h2⟩ := (shift_fixed_iff_constant _).mp h
  have hm := the_singlet_is_the_mean s r δ
  rw [h1, h2] at hm
  have hsp := the_pair_amplitude_is_the_spread s r δ
  rw [h1, h2] at hsp
  have h0 : pairReading s r δ 0 = s := by linarith
  rw [h0] at hsp
  have : r ^ 2 = 0 := by rw [hsp]; ring
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this

/-! ## §4 — the reading carried onto the positions -/

/-- A reading carried onto the three positions. -/
def carryTriple (f : Fin 3 → ℝ) : CD (CD ℝ) := pureQ (f 0) (f 1) (f 2)

/-- The shift-fixed **axis**: `1` on every position. -/
def axis : CD (CD ℝ) := pureQ 1 1 1

/-- **F — the axis is the carried constant reading.** -/
theorem axis_is_the_carried_constant : axis = carryTriple (fun _ => 1) := rfl

/-- **F — THE CARRIED READING SQUARES TO MINUS THE SUM OF THE SQUARES OF ITS ENTRIES.** -/
theorem carried_square (f : Fin 3 → ℝ) :
    carryTriple f * carryTriple f = sc (-(f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2)) := by
  rw [carryTriple, square_is_minus_the_norm conjR]
  unfold sc; congr 2; ring

/-- **F — each entry carried alone squares to minus its square.** -/
theorem each_entry_squares (c : ℝ) :
    pureQ c 0 0 * pureQ c 0 0 = sc (-(c ^ 2)) ∧ pureQ 0 c 0 * pureQ 0 c 0 = sc (-(c ^ 2)) ∧
    pureQ 0 0 c * pureQ 0 0 c = sc (-(c ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [square_is_minus_the_norm conjR] <;> unfold sc <;> congr 2 <;> ring

/-- **F — the carried reading pairs with itself to the sum of the squares of its entries.** -/
theorem carried_self_pairing (f : Fin 3 → ℝ) :
    pairing (carryTriple f) (carryTriple f) = f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 := by
  rw [carryTriple, pairing_pure]; ring

/-- **F — and with the axis to the sum of its entries; the axis pairs with itself to `3`.** -/
theorem carried_axis_pairing (f : Fin 3 → ℝ) :
    pairing (carryTriple f) axis = f 0 + f 1 + f 2 ∧ pairing axis axis = 3 := by
  refine ⟨?_, ?_⟩ <;> rw [axis] <;> try rw [carryTriple]
  · rw [pairing_pure]; ring
  · rw [pairing_pure]; norm_num

/-- **F — the pair is perpendicular to the axis.** -/
theorem the_pair_is_perpendicular_to_the_axis (s r δ : ℝ) :
    pairing (carryTriple (fun a => pairReading s r δ a - s)) axis = 0 := by
  rw [(carried_axis_pairing _).1]
  simp only [pairReading_zero, pairReading_one, pairReading_two]
  have := z3_cos_sum δ
  linear_combination r * this

theorem pair_sums (s r δ : ℝ) :
    pairReading s r δ 0 + pairReading s r δ 1 + pairReading s r δ 2 = 3 * s ∧
    pairReading s r δ 0 ^ 2 + pairReading s r δ 1 ^ 2 + pairReading s r δ 2 ^ 2 =
      3 * s ^ 2 + 3 / 2 * r ^ 2 := by
  rw [pairReading_zero, pairReading_one, pairReading_two]
  have h1 := z3_cos_sum δ
  have h2 := z3_cos_sq_sum δ
  constructor
  · linear_combination r * h1
  · linear_combination (2 * s * r) * h1 + r ^ 2 * h2

/-- **F — THE CARRIED READING'S SELF-PAIRING OVER ITS AXIS-PAIRING SQUARED IS `(2 + (r/s)²)/6`.** -/
theorem the_ratio_of_the_carried_reading (s r δ : ℝ) (hs : s ≠ 0) :
    pairing (carryTriple (pairReading s r δ)) (carryTriple (pairReading s r δ)) /
        pairing (carryTriple (pairReading s r δ)) axis ^ 2 = (2 + (r / s) ^ 2) / 6 := by
  rw [carried_self_pairing, (carried_axis_pairing _).1, (pair_sums s r δ).1, (pair_sums s r δ).2]
  field_simp
  ring

/-- **F — THE SQUARED TANGENT OF THE CARRIED READING'S ANGLE TO THE AXIS IS `(r/s)²/2`.** -/
theorem the_squared_tangent_to_the_axis (s r δ : ℝ) (hs : s ≠ 0) :
    (pairing (carryTriple (pairReading s r δ)) (carryTriple (pairReading s r δ)) *
          pairing axis axis - pairing (carryTriple (pairReading s r δ)) axis ^ 2) /
        pairing (carryTriple (pairReading s r δ)) axis ^ 2 = (r / s) ^ 2 / 2 := by
  rw [carried_self_pairing, (carried_axis_pairing (pairReading s r δ)).1,
    (carried_axis_pairing (pairReading s r δ)).2, (pair_sums s r δ).1, (pair_sums s r δ).2]
  field_simp
  ring

/-- **F — conjugation by the first position negates the other two entries.** -/
theorem the_half_turn_on_a_carried_reading (a b c : ℝ) :
    rotBy (pureQ 1 0 0) (pureQ a b c) = pureQ a (-b) (-c) := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [rotBy, pureQ, re_mul, im_mul, conj_CDCD, conj_CD, conjR, sub_eq_add_neg, re_neg,
      im_neg, re_add, im_add] <;> ring

/-- **F — the half-turn keeps the self-pairing.** -/
theorem the_half_turn_keeps_the_square (a b c : ℝ) :
    pairing (rotBy (pureQ 1 0 0) (pureQ a b c)) (rotBy (pureQ 1 0 0) (pureQ a b c)) =
      pairing (pureQ a b c) (pureQ a b c) :=
  lifts_preserve_pairing (pureQ 1 0 0) (by simp [normSq, pureQ]) a b c a b c

/-- **F — and moves the pairing with the axis.** -/
theorem the_half_turn_moves_the_axis_pairing (a b c : ℝ) :
    pairing (rotBy (pureQ 1 0 0) (pureQ a b c)) axis = a - b - c := by
  rw [the_half_turn_on_a_carried_reading, axis, pairing_pure]; ring

/-! ## §5 — capstone -/

/-- **F (capstone) — the three-position reading is a singlet and a rotating pair.**

(i) A composition-respecting map from the units into `ℂˣ` takes each value `exp(2πi a/3)`, `a < 3`.
(ii) Every real reading of the three positions is `pairReading s r δ` with `r ≥ 0`; `s` is the mean
and `r² = (2/3) Σ (f a − s)²`, so `s, r` are determined by the reading.
(iii) The shift by one position turns `δ` by `2π/3`; a shift-fixed pair reading has `r = 0`.
(iv) Carried onto the positions, the reading squares to minus the sum of its entries' squares; for
`s ≠ 0` its self-pairing over its axis-pairing squared is `(2 + (r/s)²)/6`, and the squared tangent of
its angle to the axis is `(r/s)²/2`. -/
theorem the_three_position_reading_is_a_singlet_and_a_rotating_pair :
    (∀ φ : HQ → ℂˣ, (∀ x ∈ units, ∀ y ∈ units, φ (mul x y) = φ x * φ y) →
      ∀ x ∈ units, ∃ a : ℕ, a < 3 ∧
        Complex.exp (2 * π * Complex.I * ((a : ℂ) / 3)) = ((φ x : ℂˣ) : ℂ)) ∧
    (∀ f : Fin 3 → ℝ, ∃ s r δ : ℝ, 0 ≤ r ∧ f = pairReading s r δ) ∧
    (∀ s r δ : ℝ, s = (pairReading s r δ 0 + pairReading s r δ 1 + pairReading s r δ 2) / 3 ∧
      r ^ 2 = 2 / 3 * ((pairReading s r δ 0 - s) ^ 2 + (pairReading s r δ 1 - s) ^ 2 +
        (pairReading s r δ 2 - s) ^ 2)) ∧
    (∀ s r δ : ℝ, ∀ a : Fin 3, pairReading s r δ (a + 1) = pairReading s r (δ + 2 * π / 3) a) ∧
    (∀ s r δ : ℝ, (∀ a : Fin 3, pairReading s r δ (a + 1) = pairReading s r δ a) → r = 0) ∧
    (∀ f : Fin 3 → ℝ, carryTriple f * carryTriple f = sc (-(f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2))) ∧
    (∀ s r δ : ℝ, s ≠ 0 →
      pairing (carryTriple (pairReading s r δ)) (carryTriple (pairReading s r δ)) /
          pairing (carryTriple (pairReading s r δ)) axis ^ 2 = (2 + (r / s) ^ 2) / 6 ∧
      (pairing (carryTriple (pairReading s r δ)) (carryTriple (pairReading s r δ)) *
            pairing axis axis - pairing (carryTriple (pairReading s r δ)) axis ^ 2) /
          pairing (carryTriple (pairReading s r δ)) axis ^ 2 = (r / s) ^ 2 / 2) :=
  ⟨readout_lands_on_a_third_of_a_turn, every_reading_is_a_pair_reading,
   fun s r δ => ⟨the_singlet_is_the_mean s r δ, the_pair_amplitude_is_the_spread s r δ⟩,
   the_shift_turns_the_pair, shift_fixed_pair_reading_has_no_pair, carried_square,
   fun s r δ hs => ⟨the_ratio_of_the_carried_reading s r δ hs,
     the_squared_tangent_to_the_axis s r δ hs⟩⟩

/-! ## Axiom footprint -/

#print axioms readout_lands_on_a_third_of_a_turn
#print axioms every_reading_is_a_pair_reading
#print axioms the_singlet_is_the_mean
#print axioms the_pair_amplitude_is_the_spread
#print axioms the_presentation_is_determined
#print axioms the_shift_turns_the_pair
#print axioms shift_fixed_iff_constant
#print axioms shift_fixed_pair_reading_has_no_pair
#print axioms carried_square
#print axioms each_entry_squares
#print axioms carried_self_pairing
#print axioms carried_axis_pairing
#print axioms the_pair_is_perpendicular_to_the_axis
#print axioms pair_sums
#print axioms the_ratio_of_the_carried_reading
#print axioms the_squared_tangent_to_the_axis
#print axioms the_half_turn_on_a_carried_reading
#print axioms the_half_turn_keeps_the_square
#print axioms the_half_turn_moves_the_axis_pairing
#print axioms the_three_position_reading_is_a_singlet_and_a_rotating_pair

end RET.Convergence.TheThreePositionReadingIsASingletAndARotatingPair
