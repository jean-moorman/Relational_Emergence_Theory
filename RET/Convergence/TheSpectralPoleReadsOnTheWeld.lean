/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheSpectralPoleReadsOnTheWeld — with the spectral pole's reading landing in the phase circle, its
  characters are pure windings `x^{i t}`; with the exchange neutral on the radial register, the reading's
  exponents are exactly the weld

## Unitary characters

The spectral pole's content is isometric: the winding carries no radial part
(`TheRealizationIsTheSpiral`), the rotation flow's eigenvalues have unit modulus
(`RotationFlowEigenvalue.fourier_eigenvalue_norm`), and the pole defers rather than scales (`limitOnly`).
A reading of scale that composes along the ruler, is continuous, and lands in the phase circle
(`‖χ x‖ = 1`) is a pure winding of the ruler (`the_unitary_scale_characters_are_windings`):

  > `χ x = x^{i t}` for a real `t`

(from `TheSpectralPoleReadingIsForced.the_scale_characters_are_powers`: `χ x = x^w`, and `‖x^w‖ = x^{Re w} = 1`
forces `Re w = 0`).

## The radial register is carried only by the exchange's weight

The fold reads the sink half by the source end at `w` and by the sink end at the exchanged exponent
`½ − w` (`TheFoldAtTheJointNode.mellin_endsRemoved_folds`). The exchange leaves the radial register
neutral — the source end's and the sink end's readings have one modulus at every scale — exactly when
`Re w = ¼` (`the_exchange_is_radially_neutral_iff`); the weight `x^{¼}` is the geometric mean of the
exchange's weight `x^{½}` at the half exponent.

## The reading's exponents are the weld

A reading exponent that is a unitary character times the exchange-neutral weight, `w = ¼ + i t`, is
`w = s/2` with `Re s = ½` (`the_native_readings_are_the_weld`); and every `s` on the weld arises this way.
So the spectral pole's native readings — isometric content, radially neutral under the exchange — are
indexed exactly by the weld.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheSpectralPoleReadingIsForced
import Mathlib

namespace RET.Convergence.TheSpectralPoleReadsOnTheWeld

open Complex
open RET.Convergence.TheSpectralPoleReadingIsForced (the_scale_characters_are_powers)

/-! ## §1 — unitary characters are pure windings -/

/-- **F — THE UNITARY SCALE CHARACTERS ARE WINDINGS.** A reading of scale that composes, is continuous,
and lands in the phase circle is `x ↦ x^{i t}` for a real `t`. -/
theorem the_unitary_scale_characters_are_windings (χ : ℝ → ℂ) (hc : ContinuousOn χ (Set.Ioi 0))
    (hmul : ∀ x y : ℝ, 0 < x → 0 < y → χ (x * y) = χ x * χ y)
    (hunit : ∀ x : ℝ, 0 < x → ‖χ x‖ = 1) :
    ∃ t : ℝ, ∀ x : ℝ, 0 < x → χ x = (x : ℂ) ^ ((t : ℂ) * I) := by
  have h1 : χ 1 ≠ 0 := by
    intro h; have := hunit 1 one_pos; rw [h, norm_zero] at this; exact zero_ne_one this
  obtain ⟨w, hw⟩ := the_scale_characters_are_powers χ hc hmul h1
  have hre : w.re = 0 := by
    have he := hunit (Real.exp 1) (Real.exp_pos 1)
    rw [hw _ (Real.exp_pos 1), Complex.norm_cpow_eq_rpow_re_of_pos (Real.exp_pos 1),
      ← Real.exp_mul, one_mul, Real.exp_eq_one_iff] at he
    exact he
  refine ⟨w.im, fun x hx => ?_⟩
  rw [hw x hx]
  congr 1
  apply Complex.ext <;> simp [hre]

/-! ## §2 — the exchange is radially neutral exactly at `Re w = ¼` -/

/-- **F — THE EXCHANGE IS RADIALLY NEUTRAL** — the source end's reading at `w` and the sink end's at `½ − w`
have one modulus at every scale — **exactly when `Re w = ¼`.** -/
theorem the_exchange_is_radially_neutral_iff (w : ℂ) :
    (∀ x : ℝ, 0 < x → ‖(x : ℂ) ^ w‖ = ‖(x : ℂ) ^ (1 / 2 - w)‖) ↔ w.re = 1 / 4 := by
  constructor
  · intro h
    have he := h (Real.exp 1) (Real.exp_pos 1)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (Real.exp_pos 1),
      Complex.norm_cpow_eq_rpow_re_of_pos (Real.exp_pos 1), ← Real.exp_mul, ← Real.exp_mul,
      Real.exp_eq_exp] at he
    simp at he
    linarith
  · intro hw x hx
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    congr 1
    simp [hw]
    norm_num

/-! ## §3 — the native readings are the weld -/

/-- **F — THE NATIVE READINGS ARE THE WELD.** A reading exponent that is a pure winding `i t` times the
exchange-neutral weight `¼` is `s/2` with `Re s = ½`; and every point of the weld is such an exponent. -/
theorem the_native_readings_are_the_weld (s : ℂ) :
    (∃ t : ℝ, s / 2 = 1 / 4 + (t : ℂ) * I) ↔ s.re = 1 / 2 := by
  constructor
  · rintro ⟨t, ht⟩
    have := congrArg Complex.re ht
    simp at this
    linarith
  · intro hs
    refine ⟨s.im / 2, ?_⟩
    apply Complex.ext <;> simp [hs]
    ring

/-- **F (capstone) — THE SPECTRAL POLE READS ON THE WELD.**

(i) Its characters, landing in the phase circle, are pure windings `x^{i t}`.
(ii) The exchange is radially neutral exactly at `Re w = ¼`.
(iii) Pure winding times the neutral weight is exactly the weld, `s/2 = ¼ + i t ⟺ Re s = ½`. -/
theorem the_spectral_pole_reads_on_the_weld :
    (∀ χ : ℝ → ℂ, ContinuousOn χ (Set.Ioi 0) →
      (∀ x y : ℝ, 0 < x → 0 < y → χ (x * y) = χ x * χ y) →
      (∀ x : ℝ, 0 < x → ‖χ x‖ = 1) →
      ∃ t : ℝ, ∀ x : ℝ, 0 < x → χ x = (x : ℂ) ^ ((t : ℂ) * I)) ∧
    (∀ w : ℂ, (∀ x : ℝ, 0 < x → ‖(x : ℂ) ^ w‖ = ‖(x : ℂ) ^ (1 / 2 - w)‖) ↔ w.re = 1 / 4) ∧
    (∀ s : ℂ, (∃ t : ℝ, s / 2 = 1 / 4 + (t : ℂ) * I) ↔ s.re = 1 / 2) :=
  ⟨the_unitary_scale_characters_are_windings, the_exchange_is_radially_neutral_iff,
   the_native_readings_are_the_weld⟩

/-! ## Axiom footprint -/

#print axioms the_unitary_scale_characters_are_windings
#print axioms the_exchange_is_radially_neutral_iff
#print axioms the_native_readings_are_the_weld
#print axioms the_spectral_pole_reads_on_the_weld

end RET.Convergence.TheSpectralPoleReadsOnTheWeld
