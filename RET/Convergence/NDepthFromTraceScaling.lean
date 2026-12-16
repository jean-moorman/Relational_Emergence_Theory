/-
Copyright (c) 2026 RET program. GPL-3.0.

# NDepthFromTraceScaling — the trace-scaling `exp (λ₀ s)` equals the level count `exp (4π √n)` exactly when
  `√n = depthRate λ₀ · s`, `depthRate λ₀ = λ₀ / (4π)`; at `λ₀ = 2 log φ` the slope is `(log φ)/(2π)`

`traceScale λ₀ s = exp (λ₀ s)` (`TypeIII1FromCascadeScaling`) and `levelCount n = exp (4π √n)`
(`NFactorCardyEInvariant.cardyEntropy 24`, `cardyExponentCoeff_24`). By injectivity of `exp` the two are equal exactly when
`√n = depthRate λ₀ · s` (`trace_eq_levelCount_iff_sqrt_level`); at the cascade rate `λ₀ = 2 log φ`
(`lam0Cascade`), `depthRate = (log φ)/(2π)` (`rate_eq_log_phi_div_two_pi`, `trace_eq_levelCount_iff_at_the_systole`).

At every depth with `depthRate λ₀ · s ≥ 0` exactly one level `n ≥ 0` has count equal to the trace,
`n = (depthRate λ₀ · s)²` (`exists_unique_level`); reading that solution as the level at `s` is a definition. `lam0Cascade` is the systole of `UniversalScaleAddressOneParameter` (`lam0Cascade_eq_systole`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TypeIII1FromCascadeScaling
import RET.Convergence.NFactorCardyEInvariant
import RET.Convergence.GL2ZMobiusOrbits
import RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.NDepthFromTraceScaling

open RET.Convergence.TypeIII1FromCascadeScaling (traceScale)
open RET.Convergence.NFactorCardyEInvariant (cardyEntropy cardyExponentCoeff cardyExponentCoeff_24)

/-- The level count at `n`: `exp (4π √n)` (`NFactorCardyEInvariant.cardyEntropy 24`). -/
noncomputable def levelCount (n : ℝ) : ℝ := cardyEntropy 24 n

/-- The rate `depthRate λ₀ = λ₀/(4π)`: the trace-scaling exponent over the level count's exponent. -/
noncomputable def depthRate (lam0 : ℝ) : ℝ := lam0 / (4 * Real.pi)

/-! ## §1 — the two exponentials agree exactly on the line `√n = depthRate λ₀ · s` -/

/-- **F — the trace at `s` equals the level count at `n` exactly when `√n = depthRate λ₀ · s`.** -/
theorem trace_eq_levelCount_iff_sqrt_level (lam0 s n : ℝ) :
    traceScale lam0 s = levelCount n ↔ Real.sqrt n = depthRate lam0 * s := by
  simp only [levelCount, traceScale, cardyEntropy, cardyExponentCoeff_24, Real.exp_eq_exp]
  have hpi : (4 : ℝ) * Real.pi ≠ 0 := by positivity
  unfold depthRate
  constructor
  · intro h
    rw [div_mul_eq_mul_div, eq_div_iff hpi]
    linear_combination -h
  · intro h
    rw [div_mul_eq_mul_div, eq_div_iff hpi] at h
    linear_combination -h

/-- **F — at every depth with `depthRate λ₀ · s ≥ 0` there is exactly one level whose count equals the
trace, `n = (depthRate λ₀ · s)²`.** -/
theorem exists_unique_level (lam0 s : ℝ) (h : 0 ≤ depthRate lam0 * s) :
    ∃! n : ℝ, 0 ≤ n ∧ traceScale lam0 s = levelCount n := by
  refine ⟨(depthRate lam0 * s) ^ 2, ⟨sq_nonneg _, ?_⟩, ?_⟩
  · rw [trace_eq_levelCount_iff_sqrt_level, Real.sqrt_sq h]
  · rintro n ⟨hn, hT⟩
    rw [trace_eq_levelCount_iff_sqrt_level] at hT
    rw [← hT, Real.sq_sqrt hn]

#print axioms exists_unique_level

/-! ## §2 — at the cascade rate `λ₀ = 2 log φ` -/

/-- The cascade rate `2 log φ`. -/
noncomputable def lam0Cascade : ℝ := 2 * Real.log RET.Convergence.GL2ZMobiusOrbits.phi

/-- **F — the cascade rate is the systole.** -/
theorem lam0Cascade_eq_systole :
    lam0Cascade = RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.systole := by
  unfold lam0Cascade RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.systole
    RET.Convergence.GL2ZMobiusOrbits.phi
    RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi
  rfl

/-- **F — at `λ₀ = 2 log φ` the rate is `(log φ)/(2π)`.** -/
theorem rate_eq_log_phi_div_two_pi :
    depthRate lam0Cascade = Real.log RET.Convergence.GL2ZMobiusOrbits.phi / (2 * Real.pi) := by
  unfold depthRate lam0Cascade
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **F (capstone) — at the cascade rate, which is the systole (`lam0Cascade_eq_systole`), the two
exponentials agree exactly when `√n = (log φ)/(2π) · s`.** -/
theorem trace_eq_levelCount_iff_at_the_systole (s n : ℝ) :
    traceScale lam0Cascade s = levelCount n ↔
      Real.sqrt n = Real.log RET.Convergence.GL2ZMobiusOrbits.phi / (2 * Real.pi) * s := by
  rw [trace_eq_levelCount_iff_sqrt_level, rate_eq_log_phi_div_two_pi]

#print axioms trace_eq_levelCount_iff_sqrt_level
#print axioms lam0Cascade_eq_systole
#print axioms rate_eq_log_phi_div_two_pi
#print axioms trace_eq_levelCount_iff_at_the_systole

end RET.Convergence.NDepthFromTraceScaling
