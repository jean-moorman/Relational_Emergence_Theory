/-
Copyright (c) 2026 RET program. GPL-3.0.

# ACrossedRationalDepthKeepsNoTwoPositionsAlike — crossed through the mediator, a positive scale reads
  the winding whose angle is its depth; a directed reading at coordinate `q` crosses to the angle
  `q · depth (R 1)`, which is `q` exactly when `R 1 = eNative`, while the radial ruler crosses `q` to
  `q · rungDepth ≠ q`; the reversal carries the crossing through `i` to the crossing through `−i`, the
  other root of the half-turn, and fixes a winding exactly when its sine vanishes; the exchange of two
  positions acts on the collective winding as the reversal; a nonzero rational collective angle keeps
  no two positions alike, while a third of a turn keeps two alike; the binary phase crossed as a depth
  is a winding of `2/9` radians, at which the three positions read three distinct values

## §1 — the crossing of a scale and of a reading

`coordOf x := depth x / rungDepth` is the radial coordinate of `x > 0`: `scaleAddress (coordOf x) = x`
(`scaleAddress_coordOf`). Crossed through the mediator it reads `exp (i · depth x)`
(`the_crossing_of_a_scale`, from
`TheClosuresRadialExtentCrossesThroughTheMediator.the_mediator_carries_the_radial_depth_to_a_winding`).
For a directed reading `R` (`BridgeCompositionIsProduct.Reading`), the scale `R q` crosses to the angle
`q · depth (R 1)` (`the_crossing_of_a_reading`, via
`TheDepthReadsAReadingAsCoordinateTimesRate.the_depth_of_a_reading`); for `q ≠ 0` this angle is `q`
exactly when `R 1 = eNative` (`the_crossing_keeps_the_coordinate_iff`, via
`EIsTheScaleOfUnitDepth.depth_eq_one_iff`). The power `eNative ^ q` crosses to `exp (i q)`
(`the_crossing_of_a_power_of_the_unit_depth_scale`). The radial ruler crosses the coordinate `q` to the
angle `q · rungDepth` (`the_ruler_crosses_a_coordinate_to_its_rescaling`), and `q · rungDepth ≠ q` for
`q ≠ 0` (`the_rescaling_moves_every_nonzero_coordinate`).

## §2 — the reversal

`i` and `−i` both square to `−1`, and conjugation exchanges them
(`the_reversal_exchanges_the_two_mediators`). Conjugation carries the crossing through `i` to the
crossing through `−i` (`the_reversal_crosses_through_the_other_mediator`) and fixes the winding
`exp (θ i)` exactly when `sin θ = 0` (`a_winding_fixed_by_the_reversal_iff`). If exchanging two positions
carries `pairReading s r δ` (`r > 0`) to `pairReading s' r' δ'`, then
`exp (3δ' i) = conj (exp (3δ i))` (`the_exchange_is_the_reversal_on_the_collective_winding`, from
`TheCollectivePhaseIsTheAngleOfTheEvenAndOddCubics.the_exchange_reverses_the_collective_phase`).

## §3 — rational angles and thirds of a turn

A nonzero rational number of radians has nonzero sine (`a_nonzero_rational_angle_has_nonzero_sine`, from
`irrational_pi`). So for `r ≠ 0`, if `3δ` is a nonzero rational, no two positions of
`pairReading s r δ` read alike (`a_rational_collective_angle_keeps_no_two_alike`); the same holds if `δ`
is a nonzero rational (`a_rational_phase_keeps_no_two_alike`). At `δ = 2π a / 3`, two positions read
alike (`a_third_of_a_turn_keeps_two_alike`).

## §4 — the binary phase crossed as a depth

`eNative ^ binaryPhase` crosses to `exp (i · binaryPhase)`, `binaryPhase = 2/9`, and for `r ≠ 0` the
three positions of `pairReading s r binaryPhase` read three distinct values
(`the_binary_phase_crossed_as_a_depth`). The radial ruler crosses the coordinate `binaryPhase` to
`binaryPhase · rungDepth ≠ binaryPhase` (`the_binary_phase_crossed_as_a_coordinate`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheClosuresRadialExtentCrossesThroughTheMediator
import RET.Convergence.TheCollectivePhaseIsTheAngleOfTheEvenAndOddCubics
import RET.Convergence.TheClosedPhaseIsTheBinaryOverTheTrinarySquared

namespace RET.Convergence.ACrossedRationalDepthKeepsNoTwoPositionsAlike

open Real
open RET.Convergence.EIsTheScaleOfUnitDepth
  (depth depth_injective depth_eNative eNative eNative_pos depth_eq_one_iff)
open RET.Convergence.TheDepthReadsAReadingAsCoordinateTimesRate
  (the_depth_of_a_reading the_depth_of_the_radial_ruler depth_rpow reading_pos)
open RET.Convergence.TheHalvingTowersReadTheHalfTurnAndTheRung
  (rungDepth rungDepth_pos rungDepth_eq_systole)
open RET.Convergence.TheClosuresRadialExtentCrossesThroughTheMediator
  (the_mediator_carries_the_radial_depth_to_a_winding systole_mem)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (systole scaleAddress scaleAddress_pos)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (Reading spiralRead)
open RET.Convergence.TheThreePositionReadingIsASingletAndARotatingPair (pairReading)
open RET.Convergence.TheCollectivePhaseIsTheAngleOfTheEvenAndOddCubics
  (two_alike_iff_sin_three_delta the_exchange_reverses_the_collective_phase)
open RET.Convergence.TheClosedPhaseIsTheBinaryOverTheTrinarySquared (binaryPhase binaryPhase_eq)

/-! ## §1 — the crossing of a scale and of a reading -/

/-- The **radial coordinate** of a positive scale. -/
noncomputable def coordOf (x : ℝ) : ℝ := depth x / rungDepth

/-- **F — the radial ruler reads the coordinate of `x` as `x`.** -/
theorem scaleAddress_coordOf {x : ℝ} (hx : 0 < x) : scaleAddress (coordOf x) = x := by
  apply depth_injective (scaleAddress_pos _) hx
  rw [the_depth_of_the_radial_ruler, coordOf, div_mul_cancel₀ _ rungDepth_pos.ne']

/-- **F — CROSSED THROUGH THE MEDIATOR, A POSITIVE SCALE READS THE WINDING OF ANGLE ITS DEPTH.** -/
theorem the_crossing_of_a_scale {x : ℝ} (hx : 0 < x) :
    scaleAddress (coordOf x) = x ∧
    spiralRead (Complex.I * (coordOf x : ℂ)) = Complex.exp (((depth x : ℝ) : ℂ) * Complex.I) := by
  refine ⟨scaleAddress_coordOf hx, ?_⟩
  rw [(the_mediator_carries_the_radial_depth_to_a_winding (coordOf x)).2.1, scaleAddress_coordOf hx,
    mul_comm]

/-- **F — A DIRECTED READING AT `q` CROSSES TO THE ANGLE `q · depth (R 1)`.** -/
theorem the_crossing_of_a_reading (R : Reading ℝ ℝ) (hdir : Monotone R.read ∨ Antitone R.read)
    (q : ℝ) :
    spiralRead (Complex.I * (coordOf (R.read q) : ℂ)) =
      Complex.exp (((q * depth (R.read 1) : ℝ) : ℂ) * Complex.I) := by
  rw [(the_crossing_of_a_scale (reading_pos R q)).2, the_depth_of_a_reading R hdir q]

/-- **F — THE CROSSED ANGLE OF A NONZERO COORDINATE IS THE COORDINATE EXACTLY WHEN THE READING TAKES
`1` TO `eNative`.** -/
theorem the_crossing_keeps_the_coordinate_iff (R : Reading ℝ ℝ) {q : ℝ} (hq : q ≠ 0) :
    q * depth (R.read 1) = q ↔ R.read 1 = eNative := by
  rw [← depth_eq_one_iff (reading_pos R 1)]
  constructor
  · intro h
    exact mul_left_cancel₀ hq (h.trans (mul_one q).symm)
  · intro h
    rw [h, mul_one]

/-- **F — the power `eNative ^ q` crosses to the winding `exp (i q)`.** -/
theorem the_crossing_of_a_power_of_the_unit_depth_scale (q : ℝ) :
    spiralRead (Complex.I * (coordOf (eNative ^ q) : ℂ)) = Complex.exp ((q : ℂ) * Complex.I) := by
  rw [(the_crossing_of_a_scale (Real.rpow_pos_of_pos eNative_pos q)).2, depth_rpow eNative_pos,
    depth_eNative, mul_one]

/-- **F — the radial ruler crosses the coordinate `q` to the angle `q · rungDepth`.** -/
theorem the_ruler_crosses_a_coordinate_to_its_rescaling (q : ℝ) :
    spiralRead (Complex.I * (q : ℂ)) = Complex.exp (((q * rungDepth : ℝ) : ℂ) * Complex.I) := by
  rw [(the_mediator_carries_the_radial_depth_to_a_winding q).2.1, the_depth_of_the_radial_ruler,
    mul_comm]

theorem rungDepth_lt_one : rungDepth < 1 := by
  rw [rungDepth_eq_systole]; exact systole_mem.2

/-- **F — the rescaling moves every nonzero coordinate.** -/
theorem the_rescaling_moves_every_nonzero_coordinate {q : ℝ} (hq : q ≠ 0) : q * rungDepth ≠ q := by
  intro h
  have : q * (1 - rungDepth) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp this with h1 | h1
  · exact hq h1
  · linarith [rungDepth_lt_one]

/-! ## §2 — the reversal -/

/-- **F — `i` and `−i` both square to `−1`, and conjugation exchanges them.** -/
theorem the_reversal_exchanges_the_two_mediators :
    Complex.I ^ 2 = -1 ∧ (-Complex.I) ^ 2 = -1 ∧ (starRingEnd ℂ) Complex.I = -Complex.I :=
  ⟨Complex.I_sq, by rw [neg_sq, Complex.I_sq], Complex.conj_I⟩

/-- **F — THE REVERSAL CARRIES THE CROSSING THROUGH `i` TO THE CROSSING THROUGH `−i`.** -/
theorem the_reversal_crosses_through_the_other_mediator (s : ℝ) :
    (starRingEnd ℂ) (spiralRead (Complex.I * s)) = spiralRead (-Complex.I * s) := by
  unfold spiralRead
  rw [← Complex.exp_conj, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]

/-- **F — THE REVERSAL FIXES A WINDING EXACTLY WHEN ITS SINE VANISHES.** -/
theorem a_winding_fixed_by_the_reversal_iff (θ : ℝ) :
    (starRingEnd ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp ((θ : ℂ) * Complex.I) ↔
      Real.sin θ = 0 := by
  rw [Complex.conj_eq_iff_im, Complex.exp_ofReal_mul_I_im]

/-- **F — THE EXCHANGE OF TWO POSITIONS ACTS ON THE COLLECTIVE WINDING AS THE REVERSAL.** -/
theorem the_exchange_is_the_reversal_on_the_collective_winding (s r δ s' r' δ' : ℝ) (hr : 0 < r)
    (hr' : 0 ≤ r') (i j : Fin 3) (hij : i ≠ j)
    (h : pairReading s r δ ∘ Equiv.swap i j = pairReading s' r' δ') :
    Complex.exp (((3 * δ' : ℝ) : ℂ) * Complex.I) =
      (starRingEnd ℂ) (Complex.exp (((3 * δ : ℝ) : ℂ) * Complex.I)) := by
  obtain ⟨hc, hs⟩ := the_exchange_reverses_the_collective_phase s r δ s' r' δ' hr hr' i j hij h
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Complex.conj_re, Complex.exp_ofReal_mul_I_re, hc]
  · rw [Complex.exp_ofReal_mul_I_im, Complex.conj_im, Complex.exp_ofReal_mul_I_im, hs]

/-! ## §3 — rational angles and thirds of a turn -/

/-- **F — A NONZERO RATIONAL NUMBER OF RADIANS HAS NONZERO SINE.** -/
theorem a_nonzero_rational_angle_has_nonzero_sine (q : ℚ) (hq : q ≠ 0) : Real.sin (q : ℝ) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
  have hn0 : (n : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hn
    exact hq (by exact_mod_cast hn.symm)
  apply irrational_pi
  refine ⟨q / n, ?_⟩
  push_cast
  rw [div_eq_iff hn0, ← hn]
  ring

/-- **F — A NONZERO RATIONAL COLLECTIVE ANGLE KEEPS NO TWO POSITIONS ALIKE.** -/
theorem a_rational_collective_angle_keeps_no_two_alike (s r δ : ℝ) (hr : r ≠ 0) (q : ℚ) (hq : q ≠ 0)
    (hδ : 3 * δ = q) :
    pairReading s r δ 0 ≠ pairReading s r δ 1 ∧ pairReading s r δ 1 ≠ pairReading s r δ 2 ∧
      pairReading s r δ 2 ≠ pairReading s r δ 0 := by
  have hs : Real.sin (3 * δ) ≠ 0 := by
    rw [hδ]; exact a_nonzero_rational_angle_has_nonzero_sine q hq
  have h := mt (two_alike_iff_sin_three_delta s r δ hr).mp hs
  push Not at h
  exact h

/-- **F — so does a nonzero rational phase.** -/
theorem a_rational_phase_keeps_no_two_alike (s r : ℝ) (hr : r ≠ 0) (q : ℚ) (hq : q ≠ 0) :
    pairReading s r q 0 ≠ pairReading s r q 1 ∧ pairReading s r q 1 ≠ pairReading s r q 2 ∧
      pairReading s r q 2 ≠ pairReading s r q 0 :=
  a_rational_collective_angle_keeps_no_two_alike s r q hr (3 * q) (by positivity)
    (by push_cast; ring)

/-- **F — A THIRD OF A TURN KEEPS TWO POSITIONS ALIKE.** -/
theorem a_third_of_a_turn_keeps_two_alike (s r : ℝ) (hr : r ≠ 0) (a : ℤ) :
    pairReading s r (2 * π * a / 3) 0 = pairReading s r (2 * π * a / 3) 1 ∨
      pairReading s r (2 * π * a / 3) 1 = pairReading s r (2 * π * a / 3) 2 ∨
      pairReading s r (2 * π * a / 3) 2 = pairReading s r (2 * π * a / 3) 0 := by
  apply (two_alike_iff_sin_three_delta s r _ hr).mpr
  rw [show 3 * (2 * π * a / 3) = ((2 * a : ℤ) : ℝ) * π by push_cast; ring]
  exact Real.sin_int_mul_pi _

/-! ## §4 — the binary phase crossed as a depth -/

/-- **F — THE BINARY PHASE CROSSED AS A DEPTH.** `eNative ^ binaryPhase` crosses to the winding of
`binaryPhase = 2/9` radians, and for `r ≠ 0` the three positions of `pairReading s r binaryPhase` read
three distinct values. -/
theorem the_binary_phase_crossed_as_a_depth :
    spiralRead (Complex.I * (coordOf (eNative ^ binaryPhase) : ℂ)) =
      Complex.exp ((binaryPhase : ℂ) * Complex.I) ∧
    binaryPhase = 2 / 9 ∧
    ∀ s r : ℝ, r ≠ 0 →
      pairReading s r binaryPhase 0 ≠ pairReading s r binaryPhase 1 ∧
      pairReading s r binaryPhase 1 ≠ pairReading s r binaryPhase 2 ∧
      pairReading s r binaryPhase 2 ≠ pairReading s r binaryPhase 0 := by
  refine ⟨the_crossing_of_a_power_of_the_unit_depth_scale binaryPhase, binaryPhase_eq,
    fun s r hr => ?_⟩
  exact a_rational_collective_angle_keeps_no_two_alike s r binaryPhase hr (2 / 3) (by norm_num)
    (by rw [binaryPhase_eq]; push_cast; ring)

/-- **F — the radial ruler crosses the coordinate `binaryPhase` to `binaryPhase · rungDepth`, which is
not `binaryPhase`.** -/
theorem the_binary_phase_crossed_as_a_coordinate :
    spiralRead (Complex.I * (binaryPhase : ℂ)) =
      Complex.exp (((binaryPhase * rungDepth : ℝ) : ℂ) * Complex.I) ∧
    binaryPhase * rungDepth ≠ binaryPhase :=
  ⟨the_ruler_crosses_a_coordinate_to_its_rescaling binaryPhase,
   the_rescaling_moves_every_nonzero_coordinate (by rw [binaryPhase_eq]; norm_num)⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — a crossed rational depth keeps no two positions alike.**

(i) Crossed through the mediator, a positive scale reads the winding whose angle is its depth; a
directed reading at `q` crosses to `q · depth (R 1)`, which for `q ≠ 0` is `q` exactly when
`R 1 = eNative`; the radial ruler crosses `q` to `q · rungDepth`, not `q` for `q ≠ 0`.
(ii) Conjugation exchanges the two roots `±i` of `−1`, carries the crossing through `i` to the crossing
through `−i`, and fixes the winding `exp (θ i)` exactly when `sin θ = 0`; the exchange of two positions
acts on the collective winding as conjugation.
(iii) For `r ≠ 0`, a nonzero rational collective angle keeps no two positions alike; a third of a turn
keeps two alike.
(iv) The binary phase crossed as a depth is the winding of `2/9` radians, where the three positions read
three distinct values. -/
theorem a_crossed_rational_depth_keeps_no_two_positions_alike :
    (∀ x : ℝ, 0 < x → scaleAddress (coordOf x) = x ∧
      spiralRead (Complex.I * (coordOf x : ℂ)) = Complex.exp (((depth x : ℝ) : ℂ) * Complex.I)) ∧
    (∀ R : Reading ℝ ℝ, (Monotone R.read ∨ Antitone R.read) → ∀ q : ℝ,
      spiralRead (Complex.I * (coordOf (R.read q) : ℂ)) =
        Complex.exp (((q * depth (R.read 1) : ℝ) : ℂ) * Complex.I) ∧
      (q ≠ 0 → (q * depth (R.read 1) = q ↔ R.read 1 = eNative))) ∧
    (∀ q : ℝ, spiralRead (Complex.I * (q : ℂ)) =
      Complex.exp (((q * rungDepth : ℝ) : ℂ) * Complex.I) ∧ (q ≠ 0 → q * rungDepth ≠ q)) ∧
    (Complex.I ^ 2 = -1 ∧ (-Complex.I) ^ 2 = -1 ∧ (starRingEnd ℂ) Complex.I = -Complex.I) ∧
    (∀ s : ℝ, (starRingEnd ℂ) (spiralRead (Complex.I * s)) = spiralRead (-Complex.I * s)) ∧
    (∀ θ : ℝ, (starRingEnd ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp ((θ : ℂ) * Complex.I) ↔ Real.sin θ = 0) ∧
    (∀ s r δ s' r' δ' : ℝ, 0 < r → 0 ≤ r' → ∀ i j : Fin 3, i ≠ j →
      pairReading s r δ ∘ Equiv.swap i j = pairReading s' r' δ' →
      Complex.exp (((3 * δ' : ℝ) : ℂ) * Complex.I) =
        (starRingEnd ℂ) (Complex.exp (((3 * δ : ℝ) : ℂ) * Complex.I))) ∧
    (∀ s r δ : ℝ, r ≠ 0 → ∀ q : ℚ, q ≠ 0 → 3 * δ = q →
      pairReading s r δ 0 ≠ pairReading s r δ 1 ∧ pairReading s r δ 1 ≠ pairReading s r δ 2 ∧
        pairReading s r δ 2 ≠ pairReading s r δ 0) ∧
    (∀ s r : ℝ, r ≠ 0 → ∀ a : ℤ,
      pairReading s r (2 * π * a / 3) 0 = pairReading s r (2 * π * a / 3) 1 ∨
        pairReading s r (2 * π * a / 3) 1 = pairReading s r (2 * π * a / 3) 2 ∨
        pairReading s r (2 * π * a / 3) 2 = pairReading s r (2 * π * a / 3) 0) ∧
    (spiralRead (Complex.I * (coordOf (eNative ^ binaryPhase) : ℂ)) =
        Complex.exp ((binaryPhase : ℂ) * Complex.I) ∧
      binaryPhase = 2 / 9 ∧
      ∀ s r : ℝ, r ≠ 0 →
        pairReading s r binaryPhase 0 ≠ pairReading s r binaryPhase 1 ∧
        pairReading s r binaryPhase 1 ≠ pairReading s r binaryPhase 2 ∧
        pairReading s r binaryPhase 2 ≠ pairReading s r binaryPhase 0) :=
  ⟨fun _ hx => the_crossing_of_a_scale hx,
   fun R hdir q => ⟨the_crossing_of_a_reading R hdir q,
     fun hq => the_crossing_keeps_the_coordinate_iff R hq⟩,
   fun q => ⟨the_ruler_crosses_a_coordinate_to_its_rescaling q,
     fun hq => the_rescaling_moves_every_nonzero_coordinate hq⟩,
   the_reversal_exchanges_the_two_mediators, the_reversal_crosses_through_the_other_mediator,
   a_winding_fixed_by_the_reversal_iff, the_exchange_is_the_reversal_on_the_collective_winding,
   fun s r δ hr q hq hδ => a_rational_collective_angle_keeps_no_two_alike s r δ hr q hq hδ,
   a_third_of_a_turn_keeps_two_alike, the_binary_phase_crossed_as_a_depth⟩

/-! ## Axiom footprint -/

#print axioms scaleAddress_coordOf
#print axioms the_crossing_of_a_scale
#print axioms the_crossing_of_a_reading
#print axioms the_crossing_keeps_the_coordinate_iff
#print axioms the_crossing_of_a_power_of_the_unit_depth_scale
#print axioms the_ruler_crosses_a_coordinate_to_its_rescaling
#print axioms rungDepth_lt_one
#print axioms the_rescaling_moves_every_nonzero_coordinate
#print axioms the_reversal_exchanges_the_two_mediators
#print axioms the_reversal_crosses_through_the_other_mediator
#print axioms a_winding_fixed_by_the_reversal_iff
#print axioms the_exchange_is_the_reversal_on_the_collective_winding
#print axioms a_nonzero_rational_angle_has_nonzero_sine
#print axioms a_rational_collective_angle_keeps_no_two_alike
#print axioms a_rational_phase_keeps_no_two_alike
#print axioms a_third_of_a_turn_keeps_two_alike
#print axioms the_binary_phase_crossed_as_a_depth
#print axioms the_binary_phase_crossed_as_a_coordinate
#print axioms a_crossed_rational_depth_keeps_no_two_positions_alike

end RET.Convergence.ACrossedRationalDepthKeepsNoTwoPositionsAlike
