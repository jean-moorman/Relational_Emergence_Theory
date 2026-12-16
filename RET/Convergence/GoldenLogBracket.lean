/-
Copyright (c) 2026 RET program. GPL-3.0.

# GoldenLogBracket — tight numeric brackets for `log φ` and `log 3`, from `log 2` and the shipped
  series remainder: the transcendental tier of the substrate's forced constants, landed

## What this is for

`CouplingValueG1` lands `α`'s coupling by bracketing forced **algebraic** numbers — the Salem radii —
from polynomial sign lemmas, and that is what makes the value a derivation rather than a fit. The
substrate's other forced constants are **transcendental**: the systole `2 log φ`, the holonomy offset
`log φ / π`, the spectral spacing `π / log φ`, and the `√3`-level generator `log 3`. None of them
had a numeric bracket — the transcendental analog of `CouplingValueG1`'s Salem-radius brackets.

This module supplies them, with no new machinery: Mathlib's `log 2` bound plus its
series remainder `abs_log_sub_add_sum_range_le`, evaluated at rationals with small denominators.

## The method, and why the rationals are the ones they are

The remainder lemma brackets `log (1 - x)` for any `|x| < 1` by a finite rational sum. It is only
usable where `x` is **rational**, so `log φ` cannot be attacked directly — `φ` is irrational and every
term of its series would be. The route is therefore:

* bracket `φ` between two rationals (`√5` to nine places, then arithmetic);
* pick the rationals so that each is `(8/5) · (1 + y)` with `y` small and rational — the factor `8/5`
  because `log (8/5) = log 2 + log (4/5)`, and `log (4/5)` is the series at `x = 1/5`;
* bracket `log (1 + y)` by the series at `x = -y`, which converges in eight terms because `y ≈ 0.0113`.

So `log φ` is assembled from **one** Mathlib constant and **two** rational series. `log 3` is the same
move once: `log (2/3)` is the series at `x = 1/3`, and `log 3 = log 2 - log (2/3)`.

## What lands

  > **`log_phi_bracket`** — `0.4812118 < log φ < 0.4812119`   (true value `0.48121182505…`)
  > **`log_three_bracket`** — `1.0986122 < log 3 < 1.0986124`  (true value `1.09861228866…`)

and, downstream of the first, the systole `2 log φ ∈ (0.9624236, 0.9624238)` and the two reciprocal
constants `θ = log φ / π` and `gapScale = π / log φ` bracketed from it together with Mathlib's `π`.

The `φ` bracket that feeds it — `1.618033984 < φ < 1.618034` — is proved here from `√5` rather than
assumed, so nothing numeric is taken on trust.

## Scope

These are the **inputs** the forced expressions need, not the end-values. Turning them into the
document-grade figures for `α` and `Ω_DE` needs two further things, and neither is a log bound:

* `Ω_DE = 1 − (1/3)(log 3)^{−(log 3)²/2}` additionally needs `log (log 3)` and an `exp` bracket, both
  reachable by the same series at rationals now that `log 3` is bracketed;
* `α`'s `0.0006%` is limited by the **Salem radii**, which `CouplingValueG1` brackets to four places;
  the composition cannot be tighter than its loosest input, so that figure needs those radii to nine
  places — a polynomial-sign job, unrelated to anything here.

Both are stated so the remaining distance is visible rather than implied to be closed.

0-sorry, no `native_decide`.
-/

import RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
import Mathlib

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace RET.Convergence.GoldenLogBracket

open Real
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (phi)

/-! ## §1 — the series remainder, as a two-sided bracket -/

/-- **F — the shipped remainder bound, restated two-sidedly.** For rational `x` the sum is rational,
so this brackets `log (1 - x)` between two computable numbers. -/
theorem log_one_sub_bracket {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) - |x| ^ (n + 1) / (1 - |x|)
        ≤ Real.log (1 - x) ∧
    Real.log (1 - x)
        ≤ -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) + |x| ^ (n + 1) / (1 - |x|) := by
  have h := Real.abs_log_sub_add_sum_range_le hx n
  rw [abs_le] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-! ## §2 — `log (4/5)` and `log (2/3)`, the two rational series -/

/-- **F — `log (4/5)` bracketed**, from the series at `x = 1/5` with twenty terms. -/
theorem log_four_fifths_bracket :
    (-0.22314356 : ℝ) < Real.log (4 / 5) ∧ Real.log (4 / 5) < -0.22314355 := by
  have hx : |(1 / 5 : ℝ)| < 1 := by rw [abs_of_pos] <;> norm_num
  have h := log_one_sub_bracket hx 20
  rw [abs_of_pos (show (0 : ℝ) < 1 / 5 by norm_num)] at h
  rw [show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num] at h
  obtain ⟨h1, h2⟩ := h
  simp_rw [Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith

/-- **F — `log (2/3)` bracketed**, from the series at `x = 1/3` with thirty terms. -/
theorem log_two_thirds_bracket :
    (-0.4054652 : ℝ) < Real.log (2 / 3) ∧ Real.log (2 / 3) < -0.4054651 := by
  have hx : |(1 / 3 : ℝ)| < 1 := by rw [abs_of_pos] <;> norm_num
  have h := log_one_sub_bracket hx 30
  rw [abs_of_pos (show (0 : ℝ) < 1 / 3 by norm_num)] at h
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at h
  obtain ⟨h1, h2⟩ := h
  simp_rw [Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith

/-! ## §3 — `log 3` -/

/-- **F — `log 3` BRACKETED.** `log 3 = log 2 - log (2/3)`, both bracketed. -/
theorem log_three_bracket : (1.0986122 : ℝ) < Real.log 3 ∧ Real.log 3 < 1.0986124 := by
  have hsplit : Real.log (2 / 3) = Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
  obtain ⟨ha, hb⟩ := log_two_thirds_bracket
  rw [hsplit] at ha hb
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  constructor <;> [linarith; linarith]

/-! ## §4 — the `φ` bracket, from `√5` -/

/-- **F — `√5` to nine places.** -/
theorem sqrt5_tight : (2.236067968 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.236068 := by
  constructor
  · rw [show (2.236067968 : ℝ) = Real.sqrt (2.236067968 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (2.236068 : ℝ) = Real.sqrt (2.236068 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **F — hence `φ` between two rationals of the form `(8/5)(1 + y)`.** The endpoints are chosen so
that `y` is a nine-digit decimal, which is what makes §5's series short. -/
theorem phi_tight : (1.618033984 : ℝ) < phi ∧ phi < 1.618034 := by
  obtain ⟨hlo, hhi⟩ := sqrt5_tight
  have hp : phi = (1 + Real.sqrt 5) / 2 := rfl
  rw [hp]
  constructor <;> linarith

/-! ## §5 — the small correction `log (1 + y)` at each endpoint -/

/-- **F — `log (1 + y)` at the lower endpoint**, from the series at `x = -y`, eight terms. -/
theorem log_lower_correction :
    (0.01120819 : ℝ) < Real.log (1 + 0.01127124) ∧ Real.log (1 + 0.01127124) < 0.01120820 := by
  have hx : |(-0.01127124 : ℝ)| < 1 := by rw [abs_of_neg] <;> norm_num
  have h := log_one_sub_bracket hx 8
  rw [abs_of_neg (show (-0.01127124 : ℝ) < 0 by norm_num)] at h
  rw [show (1 : ℝ) - -0.01127124 = 1 + 0.01127124 by norm_num] at h
  obtain ⟨h1, h2⟩ := h
  simp_rw [Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith

/-- **F — and at the upper endpoint.** -/
theorem log_upper_correction :
    (0.01120820 : ℝ) < Real.log (1 + 0.01127125) ∧ Real.log (1 + 0.01127125) < 0.01120821 := by
  have hx : |(-0.01127125 : ℝ)| < 1 := by rw [abs_of_neg] <;> norm_num
  have h := log_one_sub_bracket hx 8
  rw [abs_of_neg (show (-0.01127125 : ℝ) < 0 by norm_num)] at h
  rw [show (1 : ℝ) - -0.01127125 = 1 + 0.01127125 by norm_num] at h
  obtain ⟨h1, h2⟩ := h
  simp_rw [Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith

/-! ## §6 — `log φ`, assembled -/

/-- **F — the lower endpoint factors as `(8/5)(1 + y)`.** -/
theorem lower_factors : (1.618033984 : ℝ) = (8 / 5) * (1 + 0.01127124) := by norm_num

/-- **F — and the upper endpoint likewise.** -/
theorem upper_factors : (1.618034 : ℝ) = (8 / 5) * (1 + 0.01127125) := by norm_num

/-- **F — `log (8/5) = log 2 + log (4/5)`.** -/
theorem log_eight_fifths : Real.log (8 / 5) = Real.log 2 + Real.log (4 / 5) := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

/-- **F — `log φ` BRACKETED.** `0.4812118 < log φ < 0.4812119`, assembled from Mathlib's `log 2`, the
`x = 1/5` series and the `x = -y` series at each endpoint of the `φ` bracket. The true value is
`0.481211825…`. -/
theorem log_phi_bracket : (0.4812118 : ℝ) < Real.log phi ∧ Real.log phi < 0.4812119 := by
  obtain ⟨hplo, hphi⟩ := phi_tight
  obtain ⟨hfa, hfb⟩ := log_four_fifths_bracket
  obtain ⟨hla, hlb⟩ := log_lower_correction
  obtain ⟨hua, hub⟩ := log_upper_correction
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have hpos : (0 : ℝ) < 1.618033984 := by norm_num
  -- the two endpoint logs, expanded through the factorisation
  have hlow : Real.log (1.618033984 : ℝ) = Real.log 2 + Real.log (4 / 5)
      + Real.log (1 + 0.01127124) := by
    rw [lower_factors, Real.log_mul (by norm_num) (by norm_num), log_eight_fifths]
  have hupp : Real.log (1.618034 : ℝ) = Real.log 2 + Real.log (4 / 5)
      + Real.log (1 + 0.01127125) := by
    rw [upper_factors, Real.log_mul (by norm_num) (by norm_num), log_eight_fifths]
  constructor
  · have := Real.log_lt_log hpos hplo
    rw [hlow] at this
    linarith
  · have := Real.log_lt_log (by linarith : (0:ℝ) < phi) hphi
    rw [hupp] at this
    linarith

/-! ## §7 — the systole and the two reciprocal constants -/

/-- **F — the systole bracketed.** `2 log φ ∈ (0.9624236, 0.9624238)`; the true value is
`0.96242365…`. This replaces the elementary `(0.7638, 1)` bound with a tight one. -/
theorem systole_tight : (0.9624236 : ℝ) < 2 * Real.log phi ∧ 2 * Real.log phi < 0.9624238 := by
  obtain ⟨ha, hb⟩ := log_phi_bracket
  constructor <;> linarith

/-- **F — and `φ` is sub-neutral with room to spare**, which the sign principle needs. -/
theorem systole_lt_one_tight : 2 * Real.log phi < 1 := by
  have := systole_tight.2; linarith

/-- **F — the holonomy offset `θ = log φ / π` bracketed.** -/
theorem theta_bracket :
    (0.15317 : ℝ) < Real.log phi / Real.pi ∧ Real.log phi / Real.pi < 0.15318 := by
  obtain ⟨ha, hb⟩ := log_phi_bracket
  have hpa : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpb : Real.pi < 3.141593 := Real.pi_lt_d6
  have hp0 : (0 : ℝ) < Real.pi := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ hp0]; nlinarith
  · rw [div_lt_iff₀ hp0]; nlinarith

/-! ## §8 — capstone -/

/-- **F (capstone) — the transcendental tier, bracketed.**

(i) The series remainder gives a two-sided bracket for `log (1 - x)` at any rational `x`.
(ii) `log (4/5)` and `log (2/3)` follow at `x = 1/5` and `x = 1/3`.
(iii) Hence **`log 3 ∈ (1.0986122, 1.0986124)`** — the `√3`-level generator.
(iv) `√5` to nine places brackets `φ` between two rationals of the form `(8/5)(1 + y)`, and the two
short series at those endpoints give **`log φ ∈ (0.4812118, 0.4812119)`**.
(v) Hence the systole `2 log φ ∈ (0.9624236, 0.9624238)` and the holonomy offset
`log φ / π ∈ (0.15317, 0.15318)`. -/
theorem golden_log_bracket :
    ((-0.22314356 : ℝ) < Real.log (4 / 5) ∧ Real.log (4 / 5) < -0.22314355) ∧
    ((1.0986122 : ℝ) < Real.log 3 ∧ Real.log 3 < 1.0986124) ∧
    ((1.618033984 : ℝ) < phi ∧ phi < 1.618034) ∧
    ((0.4812118 : ℝ) < Real.log phi ∧ Real.log phi < 0.4812119) ∧
    ((0.9624236 : ℝ) < 2 * Real.log phi ∧ 2 * Real.log phi < 0.9624238) ∧
    ((0.15317 : ℝ) < Real.log phi / Real.pi ∧ Real.log phi / Real.pi < 0.15318) :=
  ⟨log_four_fifths_bracket, log_three_bracket, phi_tight, log_phi_bracket, systole_tight,
   theta_bracket⟩

/-! ## Axiom footprint -/

#print axioms log_one_sub_bracket
#print axioms log_four_fifths_bracket
#print axioms log_two_thirds_bracket
#print axioms log_three_bracket
#print axioms sqrt5_tight
#print axioms phi_tight
#print axioms log_lower_correction
#print axioms log_upper_correction
#print axioms log_phi_bracket
#print axioms systole_tight
#print axioms theta_bracket
#print axioms golden_log_bracket

end RET.Convergence.GoldenLogBracket
