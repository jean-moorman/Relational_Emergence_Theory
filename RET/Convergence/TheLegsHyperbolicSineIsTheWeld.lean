/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheLegsHyperbolicSineIsTheWeld — one leg reads `φ` and its reversal `φ⁻¹`; half their difference is
  `½`, so the hyperbolic sine of the leg's radial length `log φ` is the weld; turned onto the isometric
  register by the spiral the leg is the winding `exp(i log φ)`, whose sine `sin (log φ)` is less than
  `log φ`; in the spiral's exponent the leg is `log φ + πi`, whose radial share of its length is less
  than `log φ`; none of the three is `log φ`

## §1 — the radial register

One leg spans half the rung, so its radial length is `systole / 2 = log φ` (`the_legs_length`). On the
scale ruler it reads `φ` (`the_leg_reads_phi`) and reversed it reads `φ⁻¹`
(`the_reversed_leg_reads_phi_inv`). Their difference is `1` (`phi_sub_phi_inv`), so their half-difference
— the hyperbolic sine of the leg's length — is `½` (`the_legs_radial_sine`), and their half-sum — its
hyperbolic cosine — is `√5 / 2` (`the_legs_radial_cosine`).

## §2 — the leg turned onto the isometric register

The spiral reads the leg's depth `½` placed on the imaginary axis as the pure winding
`exp ((log φ) i)` (`the_turned_leg`). Its imaginary part is `sin (log φ)` (`the_turned_legs_sine`), and
`sin (log φ) < log φ` (`the_turned_sine_is_short`).

## §3 — the leg in the spiral's exponent

The leg advance `½ + ½ · pitch · i` has exponent `systole · (½ + ½ · pitch · i) = log φ + π i`
(`the_legs_exponent`). Its radial part over its modulus is
`log φ / √((log φ)² + π²)`, which is less than `log φ` (`the_direction_sine_is_short`).

## §4 — none is the leg's length

`log φ < ½` (`log_phi_lt_half`), so the hyperbolic sine `½` exceeds the leg's length; the turned sine
and the direction sine fall below it (`no_sine_is_the_legs_length`).

0-sorry, no `native_decide`.
-/

import RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace RET.Convergence.TheLegsHyperbolicSineIsTheWeld

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole scaleAddress one_lt_phi systole_pos)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (spiralRead pitch pitch_weld)

theorem phi_pos : 0 < phi := lt_trans one_pos one_lt_phi

theorem log_phi_pos : 0 < Real.log phi := Real.log_pos one_lt_phi

/-- `φ² = φ + 1`. -/
theorem phi_sq : phi ^ 2 = phi + 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold phi; linear_combination (1 / 4 : ℝ) * h5

/-! ## §1 — the radial register -/

/-- **F — one leg's radial length is half the rung: `systole / 2 = log φ`.** -/
theorem the_legs_length : systole * (1 / 2) = Real.log phi := by unfold systole; ring

/-- **F — the leg reads `φ` on the scale ruler.** -/
theorem the_leg_reads_phi : scaleAddress (1 / 2) = phi := by
  unfold scaleAddress; rw [the_legs_length, Real.exp_log phi_pos]

/-- **F — reversed, it reads `φ⁻¹`.** -/
theorem the_reversed_leg_reads_phi_inv : scaleAddress (-(1 / 2)) = phi⁻¹ := by
  unfold scaleAddress
  rw [mul_neg, the_legs_length, Real.exp_neg, Real.exp_log phi_pos]

/-- **F — `φ − φ⁻¹ = 1`.** -/
theorem phi_sub_phi_inv : phi - phi⁻¹ = 1 := by
  have hne : phi ≠ 0 := phi_pos.ne'
  have h := phi_sq
  field_simp
  nlinarith [h]

/-- **F — `φ + φ⁻¹ = √5`.** -/
theorem phi_add_phi_inv : phi + phi⁻¹ = Real.sqrt 5 := by
  have h1 := phi_sub_phi_inv
  have : phi⁻¹ = phi - 1 := by linarith
  rw [this]; unfold phi; ring

/-- **F — THE LEG'S RADIAL SINE IS THE WELD**: the half-difference of the leg's reading and its
reversal is `½`, and it is the hyperbolic sine of the leg's length. -/
theorem the_legs_radial_sine :
    (scaleAddress (1 / 2) - scaleAddress (-(1 / 2))) / 2 = 1 / 2 ∧
    Real.sinh (Real.log phi) = 1 / 2 := by
  have h : (scaleAddress (1 / 2) - scaleAddress (-(1 / 2))) / 2 = 1 / 2 := by
    rw [the_leg_reads_phi, the_reversed_leg_reads_phi_inv, phi_sub_phi_inv]
  refine ⟨h, ?_⟩
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log phi_pos, phi_sub_phi_inv]

/-- **F — its half-sum, the hyperbolic cosine, is `√5 / 2`.** -/
theorem the_legs_radial_cosine :
    (scaleAddress (1 / 2) + scaleAddress (-(1 / 2))) / 2 = Real.sqrt 5 / 2 ∧
    Real.cosh (Real.log phi) = Real.sqrt 5 / 2 := by
  refine ⟨?_, ?_⟩
  · rw [the_leg_reads_phi, the_reversed_leg_reads_phi_inv, phi_add_phi_inv]
  · rw [Real.cosh_eq, Real.exp_neg, Real.exp_log phi_pos, phi_add_phi_inv]

/-! ## §2 — the leg turned onto the isometric register -/

/-- **F — the leg's depth placed on the imaginary axis reads the winding `exp ((log φ) i)`.** -/
theorem the_turned_leg :
    spiralRead ((1 / 2 : ℂ) * Complex.I) = Complex.exp ((Real.log phi : ℂ) * Complex.I) := by
  unfold spiralRead
  congr 1
  have : (systole : ℂ) = 2 * (Real.log phi : ℂ) := by unfold systole; push_cast; ring
  rw [this]; ring

/-- **F — its imaginary part is `sin (log φ)`.** -/
theorem the_turned_legs_sine :
    (spiralRead ((1 / 2 : ℂ) * Complex.I)).im = Real.sin (Real.log phi) := by
  rw [the_turned_leg, Complex.exp_ofReal_mul_I_im]

/-- **F — and `sin (log φ) < log φ`.** -/
theorem the_turned_sine_is_short : Real.sin (Real.log phi) < Real.log phi :=
  Real.sin_lt log_phi_pos

/-! ## §3 — the leg in the spiral's exponent -/

/-- **F — the leg advance `½ + ½ · pitch · i` has exponent `log φ + π i`.** -/
theorem the_legs_exponent :
    (systole : ℂ) * ((1 / 2 : ℂ) + (1 / 2 : ℂ) * (pitch : ℂ) * Complex.I)
      = (Real.log phi : ℂ) + (Real.pi : ℂ) * Complex.I := by
  have hw : (pitch : ℂ) * (systole : ℂ) = 2 * (Real.pi : ℂ) := by exact_mod_cast pitch_weld
  have hs : (systole : ℂ) = 2 * (Real.log phi : ℂ) := by unfold systole; push_cast; ring
  have : (systole : ℂ) * ((1 / 2 : ℂ) + (1 / 2 : ℂ) * (pitch : ℂ) * Complex.I)
      = (systole : ℂ) / 2 + ((pitch : ℂ) * (systole : ℂ)) / 2 * Complex.I := by ring
  rw [this, hw, hs]; ring

/-- **F — the exponent's radial part over its modulus is less than `log φ`.** -/
theorem the_direction_sine_is_short :
    Real.log phi / Real.sqrt (Real.log phi ^ 2 + Real.pi ^ 2) < Real.log phi := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have h1 : 1 < Real.log phi ^ 2 + Real.pi ^ 2 := by nlinarith [sq_nonneg (Real.log phi)]
  have hs : 1 < Real.sqrt (Real.log phi ^ 2 + Real.pi ^ 2) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) h1
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [log_phi_pos]

/-! ## §4 — none is the leg's length -/

/-- **F — `log φ < ½`** (`φ² = (3 + √5)/2 < e`). -/
theorem log_phi_lt_half : Real.log phi < 1 / 2 := by
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 < 2.2361 := by nlinarith [h5sq, Real.sqrt_nonneg (5 : ℝ)]
  have hpe : phi ^ 2 = (3 + Real.sqrt 5) / 2 := by
    unfold phi; linear_combination (1 / 4 : ℝ) * h5sq
  have hsq : phi ^ 2 < Real.exp 1 := by rw [hpe]; nlinarith [Real.exp_one_gt_d9, h5]
  have hlt1 : Real.log (phi ^ 2) < 1 :=
    (Real.log_lt_iff_lt_exp (pow_pos phi_pos 2)).mpr hsq
  rw [Real.log_pow] at hlt1
  push_cast at hlt1
  linarith

/-- **F — NO SINE OF THE LEG IS ITS LENGTH**: the radial sine `½` exceeds `log φ`; the turned sine and
the direction sine fall below it. -/
theorem no_sine_is_the_legs_length :
    Real.log phi < Real.sinh (Real.log phi) ∧
    Real.sin (Real.log phi) < Real.log phi ∧
    Real.log phi / Real.sqrt (Real.log phi ^ 2 + Real.pi ^ 2) < Real.log phi := by
  refine ⟨?_, the_turned_sine_is_short, the_direction_sine_is_short⟩
  rw [the_legs_radial_sine.2]; exact log_phi_lt_half

/-! ## §5 — capstone -/

/-- **F (capstone) — the leg's hyperbolic sine is the weld.**
(i) One leg's radial length is `log φ`; it reads `φ`, reversed `φ⁻¹`; their half-difference is `½`,
the hyperbolic sine of `log φ`, and their half-sum is `√5 / 2`, its hyperbolic cosine.
(ii) The leg's depth turned onto the isometric register reads `exp ((log φ) i)`, with imaginary part
`sin (log φ) < log φ`.
(iii) The leg advance has exponent `log φ + π i`, whose radial part over its modulus is less than
`log φ`.
(iv) `log φ < ½ = sinh (log φ)`: none of the three sines is the leg's length. -/
theorem the_legs_hyperbolic_sine_is_the_weld :
    systole * (1 / 2) = Real.log phi ∧
    scaleAddress (1 / 2) = phi ∧ scaleAddress (-(1 / 2)) = phi⁻¹ ∧
    Real.sinh (Real.log phi) = 1 / 2 ∧ Real.cosh (Real.log phi) = Real.sqrt 5 / 2 ∧
    spiralRead ((1 / 2 : ℂ) * Complex.I) = Complex.exp ((Real.log phi : ℂ) * Complex.I) ∧
    (spiralRead ((1 / 2 : ℂ) * Complex.I)).im = Real.sin (Real.log phi) ∧
    (systole : ℂ) * ((1 / 2 : ℂ) + (1 / 2 : ℂ) * (pitch : ℂ) * Complex.I)
      = (Real.log phi : ℂ) + (Real.pi : ℂ) * Complex.I ∧
    (Real.log phi < Real.sinh (Real.log phi) ∧
      Real.sin (Real.log phi) < Real.log phi ∧
      Real.log phi / Real.sqrt (Real.log phi ^ 2 + Real.pi ^ 2) < Real.log phi) :=
  ⟨the_legs_length, the_leg_reads_phi, the_reversed_leg_reads_phi_inv, the_legs_radial_sine.2,
   the_legs_radial_cosine.2, the_turned_leg, the_turned_legs_sine, the_legs_exponent,
   no_sine_is_the_legs_length⟩

/-! ## Axiom footprint -/

#print axioms phi_sq
#print axioms the_legs_length
#print axioms the_leg_reads_phi
#print axioms the_reversed_leg_reads_phi_inv
#print axioms phi_sub_phi_inv
#print axioms phi_add_phi_inv
#print axioms the_legs_radial_sine
#print axioms the_legs_radial_cosine
#print axioms the_turned_leg
#print axioms the_turned_legs_sine
#print axioms the_turned_sine_is_short
#print axioms the_legs_exponent
#print axioms the_direction_sine_is_short
#print axioms log_phi_lt_half
#print axioms no_sine_is_the_legs_length
#print axioms the_legs_hyperbolic_sine_is_the_weld

end RET.Convergence.TheLegsHyperbolicSineIsTheWeld
