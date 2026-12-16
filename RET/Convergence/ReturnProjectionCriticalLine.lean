/-
Copyright (c) 2026 RET program. GPL-3.0.

# ReturnProjectionCriticalLine — wiring the return projection to `{Re = ½}` end-to-end.

Instantiates the abstract 7→1 return-closure law (`ReturnClosureLaw`) on the concrete real spectral
space `ℂ` (centered coordinate `z = ρ − ½`). The phase/FE closure is the reflection involution
`σ(z) = −conj z` (reflection across the imaginary axis = the critical line). The return projection is its
idempotent symmetrization `P = (1+σ)/2`, and its closed locus is proved literally equal to the critical
line `{z | z.re = 0}` (i.e. `{ρ | ρ.re = ½}`). So the abstract `ReturnsClosed P gen` becomes the literal
"every generated zero is on the critical line" = RH; Weil positivity is its universal form
(`positivity_iff_self_dual`). This verifies the wiring end-to-end; it does NOT discharge the law (that the
ζ-zeros actually return into the closed locus = R5 = RH is the ζ-shadow premise (native closure: `native_rh`; re-graded 2026-06-21, not smuggled).
-/

import RET.Convergence.ReturnClosureLaw
import RET.Convergence.WeilPositivitySelfDualMechanism
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.ReturnProjectionCriticalLine

open RET.Convergence.ReturnClosureLaw
open RET.Convergence.WeilPositivitySelfDualMechanism

/-! ## §1 — The FE reflection `σ(z) = −conj z` (centered at ½) -/

/-- The FE/phase reflection across the critical line, in centered coordinate `z = ρ − ½`:
`σ(z) = −conj z` (reflection across the imaginary axis). An ℝ-linear involution. -/
noncomputable def sigmaC : ℂ →ₗ[ℝ] ℂ := -(Complex.conjLIE.toLinearMap)

theorem sigmaC_apply (z : ℂ) : sigmaC z = -(starRingEnd ℂ z) := by
  simp [sigmaC]

theorem sigmaC_involutive (z : ℂ) : sigmaC (sigmaC z) = z := by
  simp [sigmaC_apply]

/-- **REAL — the fixed locus of the FE reflection is the critical line.** `σ z = z ⟺ Re z = 0`
(centered; i.e. `Re ρ = ½`). -/
theorem sigmaC_fixed_iff_re_zero (z : ℂ) : sigmaC z = z ↔ z.re = 0 := by
  rw [sigmaC_apply, Complex.ext_iff]
  simp only [Complex.neg_re, Complex.conj_re, Complex.neg_im, Complex.conj_im, neg_neg, and_true]
  constructor <;> intro h <;> linarith

/-! ## §2 — The return projection `P = (1+σ)/2` -/

/-- The 7→1 return projection: the idempotent symmetrization `P = (1+σ)/2` of the FE reflection. -/
noncomputable def returnP : ℂ →ₗ[ℝ] ℂ := (1 / 2 : ℝ) • (LinearMap.id + sigmaC)

theorem returnP_apply (z : ℂ) : returnP z = (1 / 2 : ℝ) • (z + sigmaC z) := rfl

/-- **REAL — the return fixes exactly the FE-fixed content.** `P z = z ⟺ σ z = z`. -/
theorem returnP_fixed_iff (z : ℂ) : returnP z = z ↔ sigmaC z = z := by
  rw [returnP_apply]
  constructor
  · intro h
    have key : sigmaC z = (2 : ℝ) • ((1 / 2 : ℝ) • (z + sigmaC z)) - z := by module
    rw [h] at key
    rw [key]; module
  · intro h
    rw [h]; module

/-- **REAL — the return is idempotent (operator-level `x(x)=x`).** `P ∘ P = P`. -/
theorem returnP_idem : returnP ∘ₗ returnP = returnP := by
  ext z
  simp only [LinearMap.comp_apply]
  rw [returnP_fixed_iff, returnP_apply, map_smul, map_add, sigmaC_involutive]
  module

/-! ## §3 — The closed locus IS the critical line (end-to-end) -/

/-- **REAL — END-TO-END: the return's closed locus is literally the critical line.**
`closedLocus P = {z | z.re = 0}` (centered `z = ρ − ½`; i.e. `{ρ | ρ.re = ½}`). The abstract
return-closure law becomes the literal RH locus. -/
theorem closedLocus_returnP_eq_critical_line :
    closedLocus returnP = {z : ℂ | z.re = 0} := by
  ext z
  rw [closedLocus, Set.mem_setOf_eq, Set.mem_setOf_eq, returnP_fixed_iff, sigmaC_fixed_iff_re_zero]

/-! ## §4 — Weil-positivity wiring (via the shipped mechanism) -/

/-- **REAL — Weil positivity ⟺ all content on the critical line.** Instantiating the shipped
`positivity_iff_self_dual` at `σ`: `Q ≥ 0` everywhere iff every spectral direction is on the critical line
(`Re z = 0`). At the ζ-spectrum: `Weil positivity ⟺ RH`. -/
theorem weilPositive_iff_all_on_line :
    (∀ z : ℂ, 0 ≤ Q sigmaC z) ↔ (∀ z : ℂ, z.re = 0) := by
  rw [positivity_iff_self_dual sigmaC sigmaC_involutive]
  constructor
  · intro h z; exact (sigmaC_fixed_iff_re_zero z).mp (h z)
  · intro h z; exact (sigmaC_fixed_iff_re_zero z).mpr (h z)

/-! ## §5 — The return-closure law is the literal critical-line statement -/

/-- **REAL — the law, literally.** `ReturnsClosed P gen` ("generated content returns closed") is exactly
"every generated `z` is on the critical line" (`Re z = 0`). Abstract law and literal RH locus coincide —
the wiring is verified end-to-end. Discharging it for the actual ζ-zeros (that they DO return into this
locus) is R5 / Weil positivity, the ζ-shadow premise — NOT proved here. [native closure `native_rh`; ζ = XVI shadow; re-graded 2026-06-21] -/
theorem returnsClosed_iff_on_critical_line (gen : Set ℂ) :
    ReturnsClosed returnP gen ↔ ∀ z ∈ gen, z.re = 0 := by
  unfold ReturnsClosed
  rw [closedLocus_returnP_eq_critical_line]
  rfl

#print axioms closedLocus_returnP_eq_critical_line
#print axioms weilPositive_iff_all_on_line
#print axioms returnsClosed_iff_on_critical_line

end RET.Convergence.ReturnProjectionCriticalLine
