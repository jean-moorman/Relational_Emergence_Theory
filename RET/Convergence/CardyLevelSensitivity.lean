/-
Copyright (c) 2026 RET program. GPL-3.0.

# CardyLevelSensitivity — why Λ is OOM-only while e² is ~2%: the exponential amplification

The cosmological constant, via the η²⁴→N Cardy bridge (`NFactorCardyEInvariant`, `N = exp(4π√n)`) and the
forced dissolution `Λ = K/N`, `K = 12π` (`CosmologicalConstantCategoryDissolution`), is a function of the
single cascade level `n`:

  `Λ(n) = 12π · exp(−4π√n)`   (`lambdaOfLevel`).

This module formalizes the SENSITIVITY of `Λ` to `n` — §5 of
`drafts/2026-06-16_ret-empirical-confrontation/PUSH_01_cardy_level_and_the_running.md`. The point: the SAME
~1% running that is a clean ~2%-level agreement for a LINEAR observable (the gauge coupling `e² = 4πα`, the
`g↔e²` running, `CouplingValueG1` / `UnisonScaleFlow`) is a factor-~4 spread for `Λ`, which is EXPONENTIAL in
`√n`. So the "OOM-only" grade of Λ and the "~2%" grade of `e²` are NOT two different maturities — they are one
running viewed through an exponential vs a linear observable. Both deviations are the unison scale-flow's
running from its frozen (`s=1`, σ-trivial cardinality) fixed point to the self-resonance value.

## The content (exact, then the instance)

  * **closed form / positivity** — `lambdaOfLevel_pos`, `log_lambdaOfLevel : log Λ(n) = log(12π) − 4π√n`;
  * **the running, EXACT** — `running_exact : log Λ(n₂) − log Λ(n₁) = 4π(√n₁ − √n₂)` (the relative change in
    Λ is exactly `4π` times the difference of `√n` — no approximation);
  * **the derivative (the literal `dΛ/Λ = −2π/√n`)** — `sensitivity_deriv`;
  * **the amplification magnitude** — `amplification_at_509 : 2π√509 > 140`: the relative-Λ response to a
    relative-`n` change is `|d log Λ / d log n| = 2π√n`, which at the calibrated `n ≈ 509` exceeds 140, so a
    1% change in `n` is a >140% change in `log Λ` ≈ a factor ~4 in Λ;
  * **the instance** — `gap_504_509 : 4π(√509 − √504) ∈ (1.2, 1.6)`: the clean σ-trivial cascade fixed point
    `n = 504 = |Im J₁₁|` and the measured-pinned `n ≈ 509` differ by ~1% in `n` but `≈ 1.40` in `log Λ`, i.e.
    `Λ(504)/Λ(509) = exp(≈1.40) ≈ 4`. This is the running, exponentially amplified — NOT a refutation of 504.

## GRADE — REAL (0-sorry, standard trio, NO `native_decide`); NO VALUE of Λ / n / s* claimed

`lambdaOfLevel_pos`, `log_lambdaOfLevel`, `running_exact` (the exact running); `sensitivity_deriv`
(`dΛ/Λ = −2π/√n`); `amplification_at_509` (`2π√509 > 140`); `gap_504_509` (the 504↔509 instance, factor ~4).
This formalizes the OOM-vs-~2% grade split as the exponential-vs-linear amplification of one running; it does
NOT compute `n`, `Λ`, or the point at which the flow is read
(`TheCouplingIsTheClosureCoherentAcrossTheBoundary`). Authored in `Convergence` as a proposed extension; 0-new-axiom.
-/

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.CardyLevelSensitivity

open Real

/-! ## §1 — Λ as a function of the cascade level `n` -/

/-- The cosmological constant as a function of the cascade level `n`, via the Cardy bridge
`N = exp(4π√n)` (`NFactorCardyEInvariant`) and `Λ = 12π/N` (`K = 12π` forced): `Λ(n) = 12π·exp(−4π√n)`. -/
noncomputable def lambdaOfLevel (n : ℝ) : ℝ := 12 * π * Real.exp (-(4 * π * Real.sqrt n))

theorem lambdaOfLevel_pos (n : ℝ) : 0 < lambdaOfLevel n := by
  have h12 : (0 : ℝ) < 12 * π := by have := Real.pi_pos; linarith
  exact mul_pos h12 (Real.exp_pos _)

/-- The log: `log Λ(n) = log(12π) − 4π√n`. -/
theorem log_lambdaOfLevel (n : ℝ) :
    Real.log (lambdaOfLevel n) = Real.log (12 * π) - 4 * π * Real.sqrt n := by
  have h12 : (12 * π : ℝ) ≠ 0 := by have := Real.pi_pos; positivity
  unfold lambdaOfLevel
  rw [Real.log_mul h12 (Real.exp_ne_zero _), Real.log_exp]
  ring

/-! ## §2 — the running, EXACT -/

/-- **REAL — the running is exact.** `log Λ(n₂) − log Λ(n₁) = 4π(√n₁ − √n₂)`: the relative change in `Λ`
between two cascade levels is exactly `4π` times the difference of `√n`. No approximation. -/
theorem running_exact (n₁ n₂ : ℝ) :
    Real.log (lambdaOfLevel n₂) - Real.log (lambdaOfLevel n₁)
      = 4 * π * (Real.sqrt n₁ - Real.sqrt n₂) := by
  rw [log_lambdaOfLevel, log_lambdaOfLevel]; ring

/-! ## §3 — the derivative: the literal `dΛ/Λ = −2π/√n` -/

/-- **REAL — `dΛ/Λ = −2π/√n`.** The logarithmic derivative of `Λ(n)` is `−2π/√n` (for `n > 0`): the
per-unit-`n` sensitivity. This is the literal §5 statement. -/
theorem sensitivity_deriv (n₀ : ℝ) (hn₀ : 0 < n₀) :
    deriv (fun n => Real.log (lambdaOfLevel n)) n₀ = -(2 * π) / Real.sqrt n₀ := by
  have hsqne : Real.sqrt n₀ ≠ 0 := (Real.sqrt_pos.mpr hn₀).ne'
  rw [show (fun n => Real.log (lambdaOfLevel n))
        = (fun n => Real.log (12 * π) - 4 * π * Real.sqrt n) from funext log_lambdaOfLevel]
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt n₀)) n₀ := Real.hasDerivAt_sqrt hn₀.ne'
  have h1 : HasDerivAt (fun n => 4 * π * Real.sqrt n) (4 * π * (1 / (2 * Real.sqrt n₀))) n₀ :=
    hsqrt.const_mul (4 * π)
  have h2 : HasDerivAt (fun n => Real.log (12 * π) - 4 * π * Real.sqrt n)
      (0 - 4 * π * (1 / (2 * Real.sqrt n₀))) n₀ :=
    (hasDerivAt_const n₀ (Real.log (12 * π))).sub h1
  rw [h2.deriv]
  field_simp
  ring

/-! ## §4 — the amplification magnitude and the 504↔509 instance -/

/-- **REAL — the amplification at the calibrated level.** `2π√509 > 140`. Since
`|d log Λ / d log n| = (2π/√n)·n = 2π√n`, at the calibrated `n ≈ 509` the relative-Λ response to a relative-`n`
change exceeds 140 — a 1% change in `n` is a >140% change in `log Λ` (≈ factor 4 in `Λ`). -/
theorem amplification_at_509 : (140 : ℝ) < 2 * π * Real.sqrt 509 := by
  have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hs : (22.56 : ℝ) < Real.sqrt 509 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 509 by norm_num), Real.sqrt_nonneg (509:ℝ)]
  nlinarith [hpi, hs, mul_pos (sub_pos.mpr hpi) (sub_pos.mpr hs)]

/-- **REAL — the 504↔509 instance.** `4π(√509 − √504) ∈ (1.2, 1.6)`. The clean σ-trivial cascade fixed point
`n = 504 = |Im J₁₁|` and the measured-pinned `n ≈ 509` differ by ~1% in `n` but `log Λ` differs by `≈ 1.40`,
i.e. `Λ(504)/Λ(509) = exp(4π(√509−√504)) ≈ exp(1.40) ≈ 4`. The factor-4 in `Λ` IS the ~1% running,
exponentially amplified — not a refutation of the 504 fixed point. -/
theorem gap_504_509 :
    1.2 < 4 * π * (Real.sqrt 509 - Real.sqrt 504) ∧
    4 * π * (Real.sqrt 509 - Real.sqrt 504) < 1.6 := by
  have h509lo : (22.560 : ℝ) < Real.sqrt 509 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 509 by norm_num), Real.sqrt_nonneg (509:ℝ)]
  have h509hi : Real.sqrt 509 < 22.562 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 509 by norm_num), Real.sqrt_nonneg (509:ℝ)]
  have h504lo : (22.449 : ℝ) < Real.sqrt 504 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 504 by norm_num), Real.sqrt_nonneg (504:ℝ)]
  have h504hi : Real.sqrt 504 < 22.451 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 504 by norm_num), Real.sqrt_nonneg (504:ℝ)]
  have hpilo : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hpihi : π < 3.15 := Real.pi_lt_d2
  have hdlo : (0.109 : ℝ) < Real.sqrt 509 - Real.sqrt 504 := by linarith
  have hdhi : Real.sqrt 509 - Real.sqrt 504 < 0.113 := by linarith
  have h4pilo : (12.56 : ℝ) < 4 * π := by linarith
  have h4pihi : 4 * π < 12.6 := by linarith
  refine ⟨?_, ?_⟩
  · nlinarith [h4pilo, hdlo, mul_pos (sub_pos.mpr h4pilo) (sub_pos.mpr hdlo)]
  · nlinarith [h4pihi, hdhi, mul_pos (sub_pos.mpr h4pihi)
        (by linarith : (0:ℝ) < Real.sqrt 509 - Real.sqrt 504)]

/-! ## §5 — capstone -/

/-- **REAL (assembled).** `Λ(n) = 12π·exp(−4π√n)`; the running is exact (`= 4π·Δ√n`); the log-derivative is
`−2π/√n`; the amplification at the calibrated level exceeds 140 (1% in `n` → ~factor-4 in `Λ`); the 504↔509
instance lands in `(1.2,1.6)`. This is why Λ is OOM-only while `e²` is ~2%: one running, exponential vs
linear observable. -/
theorem cardy_level_sensitivity (n₀ : ℝ) (hn₀ : 0 < n₀) :
    deriv (fun n => Real.log (lambdaOfLevel n)) n₀ = -(2 * π) / Real.sqrt n₀
    ∧ (140 : ℝ) < 2 * π * Real.sqrt 509
    ∧ (1.2 < 4 * π * (Real.sqrt 509 - Real.sqrt 504) ∧
       4 * π * (Real.sqrt 509 - Real.sqrt 504) < 1.6) :=
  ⟨sensitivity_deriv n₀ hn₀, amplification_at_509, gap_504_509⟩

#print axioms running_exact
#print axioms sensitivity_deriv
#print axioms amplification_at_509
#print axioms gap_504_509
#print axioms cardy_level_sensitivity

end RET.Convergence.CardyLevelSensitivity
