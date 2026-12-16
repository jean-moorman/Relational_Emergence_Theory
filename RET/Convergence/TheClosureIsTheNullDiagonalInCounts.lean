/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheClosureIsTheNullDiagonalInCounts — the depth-2 square is null exactly when the central part
  squared equals the pairing of the pure part, with relative coefficient forced to be `1`; unit-norm
  conjugation and real scaling keep that cone; on the plane of the real unit and `iH` it is the depth-1
  square, in whose integral form the closure step `1 + i` is null and the two half-turn steps are not;
  the spiral reading advances log-modulus and phase at the same rate, so a common scaling of the two
  coordinates keeps the cone; and the closure, read through its per-count extents `½` and `pitch`, is
  off the cone, its phase per log-modulus being `2 · pitch`

## §1 — the depth-2 null cone

`x · x = (a² − pairing v v) + 2a · v` for `x = a + v` (`square_eq`), so `x · x` has zero central part
exactly when `a² = pairing v v` (`null_iff`), and then `x · x = 2a · v` is pure
(`null_square_is_pure`). The relative coefficient is forced: if the zero set of the square's central
part is `a² = λ · pairing v v` for every `x`, then `λ = 1` (`the_null_coefficient_is_one`).
Unit-norm conjugation keeps the square's central part (`rotBy_keeps_the_central_square`), and real
scaling multiplies it by `r²` (`scale_central_square`), so both keep the cone
(`the_null_cone_is_kept`).

## §2 — the plane of the real unit and `iH`

`plane s θ := s + θ · iH`. Its square's central part is `s² − θ²`, the depth-1 square
(`plane_square_is_the_depth_one_square`), and `plane 1 1` is
`TheTransversePlaneCarriesTwoTraceFreePairings.lift`, squaring to `2 · iH` (`lift_square`).

On the integral depth-1 level `CC`, the rung pair `x` is `rungElt x = x.1 + x.2 · i`. The radial
half-turn adds `1`, the isometric half-turn adds `i`, and the closure `twistRung` adds `1 + i`
(`rungElt_steps`). A step `d` squares to zero real part exactly when `d.1 = ± d.2`
(`null_step_iff`): the closure step is null, `(1 + i)² = 2i`, while the two half-turn steps square to
`1` and `−1` (`the_closure_step_is_null`).

## §3 — the reading advances both registers at one rate

`spiralRead (s + θ i) = e^{systole · s} · e^{i · systole · θ}` (`spiralRead_split`): its log-modulus is
`systole · s` and on the imaginary axis its phase is `systole · θ` (`the_rates_are_equal`); the phase
at isometric coordinate `s` is the log of the scale address at `s`
(`phase_at_s_is_the_log_scale_at_s`). On the cone's line `θ = s` the log-modulus equals the phase
(`on_the_null_line_log_modulus_is_phase`).

## §4 — the closure through its extents

Per closure the cover's scale coordinate advances `systole / 2` and its isometric coordinate one
`pitch`, which the reading turns into phase `2π` (`closure_reads`); per two closures, `systole` and
`4π` (`cycle_reads`). The closure's count step `(1, 1)` is null; its extent step `(½, pitch)` and its
read step `(systole/2, 2π)` are not (`the_closure_is_null_in_counts_only`); the phase per log-modulus
per closure is `2 · pitch` (`closure_phase_per_log_modulus`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.ThePitchIsTheLeastIsometricPeriod
import RET.Convergence.TheTraceReversalIsTheInvolutionOfTheTraceSplit
import RET.Neuro.TheConversionIsThePitch
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheClosureIsTheNullDiagonalInCounts

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Convergence.ThePositionsAreTheAnticommutingUnits
  (pureQ pureQ_congr conj_CD conj_CDCD conjR conjZ scaleQ)
open RET.Convergence.TheSymmetricPartIsThePairingAndTheAntisymmetricPartIsTheBridge
  (pairing pairing_pure sc purePart square_splits rotBy normSq)
open RET.Convergence.TheTransversePlaneCarriesTwoTraceFreePairings (lift)
open RET.Convergence.TheTraceReversalIsTheInvolutionOfTheTraceSplit
  (pairing_self_is_minus_the_central_square rotBy_preserves_the_pairing)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole systole_pos scaleAddress one_lt_phi)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (spiralRead pitch pitch_pos pitch_weld)
open RET.Neuro.TheCycleInstantiatedAtTheInnerLevels (Rung flexRung dualRung rungToCover)
open RET.Neuro.TheConversionIsThePitch (twistRung)

/-! ## §1 — the depth-2 null cone -/

/-- **F — THE SQUARE IS ITS CENTRAL PART PLUS TWICE THE CENTRAL COORDINATE TIMES THE PURE PART.** -/
theorem square_eq (x : CD (CD ℝ)) :
    x * x = sc ((x * x).re.re) + scaleQ (2 * x.re.re) (purePart x) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [sc, scaleQ, purePart, pureQ, re_mul, im_mul, conj_CD, conjR, sub_eq_add_neg, re_neg,
      im_neg, re_add, im_add, re_zero, im_zero] <;> ring

/-- **F — THE SQUARE HAS ZERO CENTRAL PART EXACTLY WHEN `a² = pairing v v`.** -/
theorem null_iff (x : CD (CD ℝ)) :
    (x * x).re.re = 0 ↔ x.re.re ^ 2 = pairing (purePart x) (purePart x) := by
  rw [square_splits, sub_eq_zero]

/-- **F — A NULL ELEMENT SQUARES TO TWICE ITS CENTRAL COORDINATE TIMES ITS PURE PART.** -/
theorem null_square_is_pure (x : CD (CD ℝ)) (h : (x * x).re.re = 0) :
    x * x = scaleQ (2 * x.re.re) (purePart x) := by
  rw [square_eq, h]
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;> simp [sc]

/-- **F — THE RELATIVE COEFFICIENT IS FORCED TO BE `1`.** -/
theorem the_null_coefficient_is_one (c : ℝ)
    (h : ∀ x : CD (CD ℝ), (x * x).re.re = 0 ↔
      x.re.re ^ 2 = c * pairing (purePart x) (purePart x)) : c = 1 := by
  have h1 := (h lift).mp (by
    simp [lift, re_mul, conj_CD, conjR, sub_eq_add_neg, re_add, re_neg])
  have hp : pairing (purePart lift) (purePart lift) = 1 := by
    simp only [purePart, lift, re_zero, im_zero]; rw [pairing_pure]; ring
  rw [hp] at h1
  simp [lift] at h1
  linarith

/-- **F — UNIT-NORM CONJUGATION KEEPS THE SQUARE'S CENTRAL PART.** -/
theorem rotBy_keeps_the_central_square (q : CD (CD ℝ)) (hq : normSq q = 1) (x : CD (CD ℝ)) :
    (rotBy q x * rotBy q x).re.re = (x * x).re.re := by
  have h1 := pairing_self_is_minus_the_central_square (rotBy q x)
  have h2 := pairing_self_is_minus_the_central_square x
  rw [rotBy_preserves_the_pairing q hq] at h1
  linarith

/-- **F — REAL SCALING MULTIPLIES THE SQUARE'S CENTRAL PART BY `r²`.** -/
theorem scale_central_square (r : ℝ) (x : CD (CD ℝ)) :
    (scaleQ r x * scaleQ r x).re.re = r ^ 2 * (x * x).re.re := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  simp only [scaleQ, re_mul, im_mul, conj_CD, conjR, sub_eq_add_neg, re_neg, im_neg, re_add, im_add]
  ring

/-- **F — UNIT-NORM CONJUGATION AND REAL SCALING KEEP THE NULL CONE.** -/
theorem the_null_cone_is_kept (x : CD (CD ℝ)) (h : (x * x).re.re = 0) :
    (∀ q : CD (CD ℝ), normSq q = 1 → (rotBy q x * rotBy q x).re.re = 0) ∧
    (∀ r : ℝ, (scaleQ r x * scaleQ r x).re.re = 0) :=
  ⟨fun q hq => by rw [rotBy_keeps_the_central_square q hq, h],
   fun r => by rw [scale_central_square, h, mul_zero]⟩

/-! ## §2 — the plane of the real unit and `iH` -/

/-- The element `s + θ · iH`. -/
def plane (s θ : ℝ) : CD (CD ℝ) := ⟨⟨s, θ⟩, 0⟩

/-- **F — ON THE PLANE THE SQUARE'S CENTRAL PART IS `s² − θ²`, THE DEPTH-1 SQUARE.** -/
theorem plane_square_is_the_depth_one_square (s θ : ℝ) :
    (plane s θ * plane s θ).re.re = s ^ 2 - θ ^ 2 ∧
    (plane s θ * plane s θ).re.re = ((⟨s, θ⟩ : CD ℝ) * ⟨s, θ⟩).re := by
  constructor <;>
    simp [plane, re_mul, conj_CD, conjR, sub_eq_add_neg, re_add, re_neg] <;> ring

/-- **F — `plane 1 1` IS `lift = 1 + iH`, AND IT SQUARES TO `2 · iH`.** -/
theorem lift_square : plane 1 1 = lift ∧ lift * lift = pureQ 2 0 0 := by
  refine ⟨rfl, ?_⟩
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp [lift, pureQ, re_mul, im_mul, conj_CD, conjR, sub_eq_add_neg, re_add, im_add, re_neg,
      im_neg] <;> norm_num

/-- The rung pair as an integral depth-1 element: radial count on the real unit, isometric count on
`i`. -/
def rungElt (x : Rung) : CC := ⟨x.1, x.2⟩

/-- **F — THE RADIAL HALF-TURN ADDS `1`, THE ISOMETRIC HALF-TURN ADDS `i`, THE CLOSURE ADDS `1 + i`.** -/
theorem rungElt_steps (x : Rung) :
    rungElt (flexRung x) = rungElt x + ⟨1, 0⟩ ∧
    rungElt (dualRung x) = rungElt x + iC ∧
    rungElt (twistRung x) = rungElt x + ⟨1, 1⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> refine CD.ext ?_ ?_ <;>
    simp [rungElt, flexRung, dualRung, twistRung, iC]

/-- **F — A STEP SQUARES TO ZERO REAL PART EXACTLY WHEN ITS TWO COUNTS ARE EQUAL OR OPPOSITE.** -/
theorem null_step_iff (d : ℤ × ℤ) :
    (rungElt d * rungElt d).re = 0 ↔ d.1 = d.2 ∨ d.1 = -d.2 := by
  simp only [rungElt, re_mul, conjZ]
  constructor
  · intro h
    have : (d.1 - d.2) * (d.1 + d.2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · left; linarith
    · right; linarith
  · rintro (h | h) <;> rw [h] <;> ring

/-- **F — THE CLOSURE STEP IS NULL AND SQUARES TO `2i`; THE HALF-TURN STEPS SQUARE TO `1` AND `−1`.** -/
theorem the_closure_step_is_null :
    (⟨1, 1⟩ : CC) * ⟨1, 1⟩ = ⟨0, 2⟩ ∧ (⟨1, 0⟩ : CC) * ⟨1, 0⟩ = ⟨1, 0⟩ ∧ iC * iC = ⟨-1, 0⟩ ∧
    (∀ x : Rung, ((rungElt (twistRung x) - rungElt x) * (rungElt (twistRung x) - rungElt x)).re = 0) := by
  refine ⟨by decide, by decide, by decide, fun x => ?_⟩
  have h : rungElt (twistRung x) - rungElt x = ⟨1, 1⟩ := by
    rw [(rungElt_steps x).2.2]; abel
  rw [h]; decide

/-! ## §3 — the reading advances both registers at one rate -/

/-- **F — `spiralRead (s + θ i) = e^{systole · s} · e^{i · systole · θ}`.** -/
theorem spiralRead_split (s θ : ℝ) :
    spiralRead ((s : ℂ) + (θ : ℂ) * Complex.I) =
      ((Real.exp (systole * s) : ℝ) : ℂ) * Complex.exp (((systole * θ : ℝ) : ℂ) * Complex.I) := by
  unfold spiralRead
  rw [mul_add, Complex.exp_add, Complex.ofReal_exp]
  push_cast
  ring_nf

/-- **F — THE LOG-MODULUS ADVANCES AT RATE `systole` ON THE REAL AXIS, AND THE PHASE AT RATE `systole`
ON THE IMAGINARY AXIS.** -/
theorem the_rates_are_equal (s θ : ℝ) :
    ‖spiralRead ((s : ℂ) + (θ : ℂ) * Complex.I)‖ = Real.exp (systole * s) ∧
    spiralRead ((θ : ℂ) * Complex.I) = Complex.exp (((systole * θ : ℝ) : ℂ) * Complex.I) := by
  constructor
  · rw [spiralRead_split, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  · unfold spiralRead; push_cast; ring_nf

/-- **F — THE PHASE AT ISOMETRIC COORDINATE `s` IS THE LOG OF THE SCALE ADDRESS AT `s`.** -/
theorem phase_at_s_is_the_log_scale_at_s (s : ℝ) :
    spiralRead ((s : ℂ) * Complex.I) =
      Complex.exp (((Real.log (scaleAddress s) : ℝ) : ℂ) * Complex.I) := by
  rw [(the_rates_are_equal 0 s).2]
  unfold scaleAddress
  rw [Real.log_exp]

/-- **F — ON THE LINE `θ = s` THE LOG-MODULUS EQUALS THE PHASE.** -/
theorem on_the_null_line_log_modulus_is_phase (s : ℝ) :
    spiralRead ((s : ℂ) + (s : ℂ) * Complex.I) =
      ((Real.exp (systole * s) : ℝ) : ℂ) * Complex.exp (((systole * s : ℝ) : ℂ) * Complex.I) :=
  spiralRead_split s s

/-! ## §4 — the closure through its extents -/

/-- **F — PER CLOSURE THE SCALE COORDINATE ADVANCES `systole / 2` AND THE PHASE `2π`.** -/
theorem closure_reads (x : Rung) :
    (rungToCover (twistRung x)).re - (rungToCover x).re = systole / 2 ∧
    systole * ((rungToCover (twistRung x)).im - (rungToCover x).im) = 2 * Real.pi := by
  constructor
  · simp only [rungToCover, twistRung, flexRung, dualRung]; push_cast; ring
  · rw [RET.Neuro.TheConversionIsThePitch.closure_isometric_step_is_one_pitch]
    rw [show (rungToCover x).im + pitch - (rungToCover x).im = pitch by ring, mul_comm, pitch_weld]

/-- **F — PER TWO CLOSURES, `systole` AND `4π`.** -/
theorem cycle_reads (x : Rung) :
    (rungToCover (twistRung (twistRung x))).re - (rungToCover x).re = systole ∧
    systole * ((rungToCover (twistRung (twistRung x))).im - (rungToCover x).im) =
      2 * (2 * Real.pi) := by
  have h1 := closure_reads x
  have h2 := closure_reads (twistRung x)
  constructor
  · linarith [h1.1, h2.1]
  · have : systole * ((rungToCover (twistRung (twistRung x))).im - (rungToCover x).im) =
        systole * ((rungToCover (twistRung (twistRung x))).im - (rungToCover (twistRung x)).im) +
        systole * ((rungToCover (twistRung x)).im - (rungToCover x).im) := by ring
    rw [this, h1.2, h2.2]; ring

theorem log_phi_lt_one : Real.log phi < 1 := by
  have hφ : 0 < phi := lt_trans zero_lt_one one_lt_phi
  have h5 : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2 : phi < 2 := by
    unfold phi; linarith
  linarith [Real.log_le_sub_one_of_pos hφ]

theorem pi_lt_pitch : Real.pi < pitch := by
  have hl : 0 < Real.log phi := Real.log_pos one_lt_phi
  unfold pitch
  rw [lt_div_iff₀ hl]
  nlinarith [log_phi_lt_one, Real.pi_pos]

/-- **F — THE CLOSURE IS NULL IN COUNTS AND NOT IN EXTENTS OR IN THE READING.** The count step `(1, 1)`
is null; the extent step `(½, pitch)` and the read step `(systole / 2, 2π)` are not. -/
theorem the_closure_is_null_in_counts_only :
    (plane 1 1 * plane 1 1).re.re = 0 ∧
    (plane (1 / 2) pitch * plane (1 / 2) pitch).re.re ≠ 0 ∧
    (plane (systole / 2) (2 * Real.pi) * plane (systole / 2) (2 * Real.pi)).re.re ≠ 0 := by
  have hp := pi_lt_pitch
  have hπ := Real.pi_gt_three
  have hs : systole / 2 < 1 := by
    have := log_phi_lt_one; unfold systole; linarith
  have hs0 : 0 < systole := systole_pos
  refine ⟨?_, ?_, ?_⟩ <;> rw [(plane_square_is_the_depth_one_square _ _).1]
  · ring
  · nlinarith
  · nlinarith

/-- **F — PER CLOSURE THE PHASE PER LOG-MODULUS IS `2 · pitch`.** -/
theorem closure_phase_per_log_modulus : 2 * Real.pi / (systole / 2) = 2 * pitch := by
  have hs : systole ≠ 0 := systole_pos.ne'
  rw [← pitch_weld]; field_simp

/-! ## §5 — capstone -/

/-- **F (capstone) — the closure is the null diagonal in counts.**

(i) `x · x = (a² − pairing v v) + 2a · v`; the square has zero central part exactly when
`a² = pairing v v`, and the relative coefficient `1` is forced.
(ii) Unit-norm conjugation keeps the square's central part; conjugation and real scaling keep the
cone.
(iii) On the plane of the real unit and `iH` the square is the depth-1 square, and `1 + iH` squares to
`2 iH`.
(iv) On the rung pair as `CC`, the closure adds `1 + i`; a step is null exactly when its counts are
equal or opposite; the closure step is null, the half-turn steps square to `±1`.
(v) The reading's log-modulus and phase advance at the same rate `systole`.
(vi) Per closure the scale coordinate advances `systole / 2` and the phase `2π`; per two closures,
`systole` and `4π`; the closure is null in counts and not in extents or in the reading; the phase per
log-modulus per closure is `2 · pitch`. -/
theorem the_closure_is_the_null_diagonal_in_counts :
    (∀ x : CD (CD ℝ), x * x = sc ((x * x).re.re) + scaleQ (2 * x.re.re) (purePart x)) ∧
    (∀ x : CD (CD ℝ), (x * x).re.re = 0 ↔ x.re.re ^ 2 = pairing (purePart x) (purePart x)) ∧
    (∀ c : ℝ, (∀ x : CD (CD ℝ), (x * x).re.re = 0 ↔
      x.re.re ^ 2 = c * pairing (purePart x) (purePart x)) → c = 1) ∧
    (∀ q : CD (CD ℝ), normSq q = 1 → ∀ x : CD (CD ℝ),
      (rotBy q x * rotBy q x).re.re = (x * x).re.re) ∧
    (∀ (r : ℝ) (x : CD (CD ℝ)), (scaleQ r x * scaleQ r x).re.re = r ^ 2 * (x * x).re.re) ∧
    (∀ s θ : ℝ, (plane s θ * plane s θ).re.re = ((⟨s, θ⟩ : CD ℝ) * ⟨s, θ⟩).re) ∧
    lift * lift = pureQ 2 0 0 ∧
    (∀ x : Rung, rungElt (twistRung x) = rungElt x + ⟨1, 1⟩) ∧
    (∀ d : ℤ × ℤ, (rungElt d * rungElt d).re = 0 ↔ d.1 = d.2 ∨ d.1 = -d.2) ∧
    ((⟨1, 1⟩ : CC) * ⟨1, 1⟩ = ⟨0, 2⟩ ∧ (⟨1, 0⟩ : CC) * ⟨1, 0⟩ = ⟨1, 0⟩ ∧ iC * iC = ⟨-1, 0⟩) ∧
    (∀ s θ : ℝ, ‖spiralRead ((s : ℂ) + (θ : ℂ) * Complex.I)‖ = Real.exp (systole * s) ∧
      spiralRead ((θ : ℂ) * Complex.I) = Complex.exp (((systole * θ : ℝ) : ℂ) * Complex.I)) ∧
    (∀ x : Rung, (rungToCover (twistRung x)).re - (rungToCover x).re = systole / 2 ∧
      systole * ((rungToCover (twistRung x)).im - (rungToCover x).im) = 2 * Real.pi) ∧
    (∀ x : Rung, (rungToCover (twistRung (twistRung x))).re - (rungToCover x).re = systole ∧
      systole * ((rungToCover (twistRung (twistRung x))).im - (rungToCover x).im) =
        2 * (2 * Real.pi)) ∧
    ((plane 1 1 * plane 1 1).re.re = 0 ∧
      (plane (1 / 2) pitch * plane (1 / 2) pitch).re.re ≠ 0 ∧
      (plane (systole / 2) (2 * Real.pi) * plane (systole / 2) (2 * Real.pi)).re.re ≠ 0) ∧
    2 * Real.pi / (systole / 2) = 2 * pitch :=
  ⟨square_eq, null_iff, the_null_coefficient_is_one, rotBy_keeps_the_central_square,
   scale_central_square, fun s θ => (plane_square_is_the_depth_one_square s θ).2,
   lift_square.2, fun x => (rungElt_steps x).2.2, null_step_iff,
   ⟨the_closure_step_is_null.1, the_closure_step_is_null.2.1, the_closure_step_is_null.2.2.1⟩,
   the_rates_are_equal, closure_reads, cycle_reads, the_closure_is_null_in_counts_only,
   closure_phase_per_log_modulus⟩

/-! ## Axiom footprint -/

#print axioms square_eq
#print axioms null_iff
#print axioms null_square_is_pure
#print axioms the_null_coefficient_is_one
#print axioms rotBy_keeps_the_central_square
#print axioms scale_central_square
#print axioms the_null_cone_is_kept
#print axioms plane_square_is_the_depth_one_square
#print axioms lift_square
#print axioms rungElt_steps
#print axioms null_step_iff
#print axioms the_closure_step_is_null
#print axioms spiralRead_split
#print axioms the_rates_are_equal
#print axioms phase_at_s_is_the_log_scale_at_s
#print axioms on_the_null_line_log_modulus_is_phase
#print axioms closure_reads
#print axioms cycle_reads
#print axioms log_phi_lt_one
#print axioms pi_lt_pitch
#print axioms the_closure_is_null_in_counts_only
#print axioms closure_phase_per_log_modulus
#print axioms the_closure_is_the_null_diagonal_in_counts

end RET.Convergence.TheClosureIsTheNullDiagonalInCounts
