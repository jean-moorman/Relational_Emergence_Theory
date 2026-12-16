/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheHeatExchangeIsTheLegReversalReadOnTheRadialScale — a reading carries the leg reversal to
  inversion; on the radial reading the heat exchange `x ↦ 1/x` is the leg reversal `s ↦ −s`, with
  fixed point the weld; the symmetrization over the leg reversal is a return face on readings; it
  carries the radial reading to `cosh (systole · s)`, which is `cosh (2v)` in the kernel coordinate
  `v = ½ log x`; and `k` such steps are bounded by the heat weight at heat time `k · systole² / 2`

## §1 — a reading carries the leg reversal to inversion

For a reading `R` (`BridgeCompositionIsProduct.Reading`: identity and composition roles) with positive
values, `R (−s) = (R s)⁻¹` (`reading_reverses_to_inverse`): the composition role gives
`R (−s) · R s = R 0`, and the identity role gives `R 0 = 1`. The leg reversal on the ruler is
`projectionDual s = −s` (`TheScaleDualIsTheLegReversal.the_leg_swap_on_the_ruler_is_projectionDual`).

## §2 — the heat scale on the radial register

`heatScale s := scaleAddress s` is the radial reading of the coordinate `s` (a definition). The heat
exchange `x ↦ 1/x` (`TheLoopsHeatTraceIsTheCompletedZeta.the_exchange_law`) pulled back along it is
the leg reversal: `heatScale (projectionDual s) = 1 / heatScale s`
(`the_heat_exchange_is_the_leg_reversal`). Its fixed point is the leg reversal's:
`heatScale s = 1 / heatScale s ↔ s = 0`, and `heatScale 0 = 1` (`the_heat_exchanges_weld`).
The kernel coordinate `kernelCoord s := log (heatScale s) / 2` satisfies
`exp (2 · kernelCoord s) = heatScale s` — the substitution `x = e^{2w}` of
`TheEndsClearedWeldKernel.gFull_eq` — and equals `(systole / 2) · s` (`kernelCoord_eq`).

## §3 — the return face on readings

`symmetrize f s := (f s + f (−s)) / 2` is a return face of `f ↦ f ∘ projectionDual`
(`symmetrize_isReturnFace`): invariant, idempotent, and fixing exactly the readings the leg reversal
fixes.

## §4 — the symmetrized radial reading is one cosh step

`symmetrize heatScale s = cosh (systole · s)` (`symmetrized_radial_reading`), which is
`cosh (2 · kernelCoord s)` (`in_the_kernel_coordinate`). By
`TheHeatFlowIsTheIteratedBridge.cosh_pow_le`, `cosh (systole · s)ᵏ ≤ exp (k · systole² / 2 · s²)`
(`the_steps_carry_heat_time`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
import RET.Foundations.GroundedRoutes.Correspondences.MacroMicroProjectionOffset
import RET.Convergence.ReturnFaceIsTheSymmetrization
import RET.Convergence.TheHeatFlowIsTheIteratedBridge
import Mathlib

namespace RET.Convergence.TheHeatExchangeIsTheLegReversalReadOnTheRadialScale

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (systole scaleAddress scaleAddress_pos scaleAddress_injective)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (Reading scaleAddress_zero)
open RET.Foundations.GroundedRoutes.Correspondences.MacroMicroProjectionOffset (projectionDual)
open RET.Convergence.ReturnFaceIsTheSymmetrization (IsReturnFace)

@[simp] theorem projectionDual_apply (s : ℝ) : projectionDual s = -s := rfl

/-! ## §1 — a reading carries the leg reversal to inversion -/

/-- **F — A READING CARRIES THE LEG REVERSAL TO INVERSION.** -/
theorem reading_reverses_to_inverse (R : Reading ℝ ℝ) (hpos : ∀ s, 0 < R.read s) (s : ℝ) :
    R.read (projectionDual s) = (R.read s)⁻¹ := by
  have h : R.read (projectionDual s) * R.read s = 1 := by
    rw [← R.compose, projectionDual_apply, neg_add_cancel, R.identity]
  exact eq_inv_of_mul_eq_one_left h

/-! ## §2 — the heat scale on the radial register -/

/-- The **heat scale** at radial coordinate `s`: the radial reading of `s`. -/
noncomputable def heatScale (s : ℝ) : ℝ := scaleAddress s

/-- **F — THE HEAT EXCHANGE IS THE LEG REVERSAL**, read on the radial scale. -/
theorem the_heat_exchange_is_the_leg_reversal (s : ℝ) :
    heatScale (projectionDual s) = 1 / heatScale s := by
  unfold heatScale
  rw [one_div]
  exact reading_reverses_to_inverse
    RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.scaleReading
    scaleAddress_pos s

/-- **F — the heat exchange's fixed point is the leg reversal's**: `s = 0`, where the heat scale is
`1`. -/
theorem the_heat_exchanges_weld (s : ℝ) :
    (heatScale s = 1 / heatScale s ↔ s = 0) ∧ heatScale 0 = 1 := by
  refine ⟨?_, scaleAddress_zero⟩
  have hp : 0 < heatScale s := scaleAddress_pos s
  constructor
  · intro h
    have hsq : heatScale s * heatScale s = 1 := by
      have h2 := congrArg (· * heatScale s) h
      simp only at h2
      rwa [div_mul_cancel₀ 1 hp.ne'] at h2
    have h1 : heatScale s = 1 := by nlinarith
    exact scaleAddress_injective (h1.trans scaleAddress_zero.symm)
  · rintro rfl
    unfold heatScale
    rw [scaleAddress_zero]; norm_num

/-- The **kernel coordinate** of the radial coordinate `s`: half the log of its heat scale. -/
noncomputable def kernelCoord (s : ℝ) : ℝ := Real.log (heatScale s) / 2

/-- **F — the kernel coordinate is `(systole / 2) · s`, and `e^{2 · kernelCoord s}` is the heat
scale.** -/
theorem kernelCoord_eq (s : ℝ) :
    kernelCoord s = systole / 2 * s ∧ Real.exp (2 * kernelCoord s) = heatScale s := by
  have h : kernelCoord s = systole / 2 * s := by
    unfold kernelCoord heatScale scaleAddress
    rw [Real.log_exp]; ring
  refine ⟨h, ?_⟩
  rw [h]
  unfold heatScale scaleAddress
  congr 1; ring

/-! ## §3 — the return face on readings -/

/-- The **symmetrization** of a reading over the leg reversal. -/
noncomputable def symmetrize (f : ℝ → ℝ) (s : ℝ) : ℝ := (f s + f (projectionDual s)) / 2

/-- **F — THE SYMMETRIZATION IS A RETURN FACE OF THE LEG REVERSAL ON READINGS.** -/
theorem symmetrize_isReturnFace :
    IsReturnFace (fun f : ℝ → ℝ => f ∘ projectionDual) symmetrize where
  invariant f := by
    funext s
    simp only [symmetrize, Function.comp_apply, projectionDual_apply, neg_neg]
    ring
  idempotent f := by
    funext s
    simp only [symmetrize, projectionDual_apply, neg_neg]
    ring
  weld f := by
    constructor
    · intro h
      funext s
      have h1 := congrFun h s
      have h2 := congrFun h (-s)
      simp only [symmetrize, projectionDual_apply, neg_neg] at h1 h2
      simp only [Function.comp_apply, projectionDual_apply]
      linarith
    · intro h
      funext s
      have h1 := congrFun h s
      simp only [Function.comp_apply, projectionDual_apply] at h1
      simp only [symmetrize, projectionDual_apply, h1]
      ring

/-! ## §4 — the symmetrized radial reading is one cosh step -/

/-- **F — THE SYMMETRIZED RADIAL READING IS `cosh (systole · s)`.** -/
theorem symmetrized_radial_reading (s : ℝ) :
    symmetrize heatScale s = Real.cosh (systole * s) := by
  simp only [symmetrize, heatScale, scaleAddress, projectionDual_apply, Real.cosh_eq]
  ring_nf

/-- **F — in the kernel coordinate it is `cosh (2v)`.** -/
theorem in_the_kernel_coordinate (s : ℝ) :
    symmetrize heatScale s = Real.cosh (2 * kernelCoord s) := by
  rw [symmetrized_radial_reading, (kernelCoord_eq s).1]
  congr 1; ring

/-- **F — `k` steps are bounded by the heat weight at heat time `k · systole² / 2`.** -/
theorem the_steps_carry_heat_time (k : ℕ) (s : ℝ) :
    Real.cosh (systole * s) ^ k ≤ Real.exp (k * systole ^ 2 / 2 * s ^ 2) :=
  RET.Convergence.TheHeatFlowIsTheIteratedBridge.cosh_pow_le systole k s

/-! ## §5 — capstone -/

/-- **F (capstone) — the heat exchange is the leg reversal read on the radial scale.**
(i) A positive reading carries the leg reversal to inversion.
(ii) On the radial reading the heat exchange is the leg reversal; its fixed point is `s = 0`, where the
heat scale is `1`; the kernel coordinate is `(systole / 2) · s`, with `e^{2v}` the heat scale.
(iii) The symmetrization over the leg reversal is a return face on readings.
(iv) It carries the radial reading to `cosh (systole · s) = cosh (2v)`, and `k` such steps are bounded
by the heat weight at heat time `k · systole² / 2`. -/
theorem the_heat_exchange_is_the_leg_reversal_read_on_the_radial_scale :
    (∀ (R : Reading ℝ ℝ), (∀ s, 0 < R.read s) → ∀ s, R.read (projectionDual s) = (R.read s)⁻¹) ∧
    (∀ s, heatScale (projectionDual s) = 1 / heatScale s) ∧
    (∀ s, heatScale s = 1 / heatScale s ↔ s = 0) ∧ heatScale 0 = 1 ∧
    (∀ s, kernelCoord s = systole / 2 * s ∧ Real.exp (2 * kernelCoord s) = heatScale s) ∧
    IsReturnFace (fun f : ℝ → ℝ => f ∘ projectionDual) symmetrize ∧
    (∀ s, symmetrize heatScale s = Real.cosh (systole * s) ∧
      symmetrize heatScale s = Real.cosh (2 * kernelCoord s)) ∧
    (∀ (k : ℕ) (s : ℝ), Real.cosh (systole * s) ^ k ≤ Real.exp (k * systole ^ 2 / 2 * s ^ 2)) :=
  ⟨reading_reverses_to_inverse, the_heat_exchange_is_the_leg_reversal,
   fun s => (the_heat_exchanges_weld s).1, (the_heat_exchanges_weld 0).2, kernelCoord_eq,
   symmetrize_isReturnFace,
   fun s => ⟨symmetrized_radial_reading s, in_the_kernel_coordinate s⟩,
   the_steps_carry_heat_time⟩

/-! ## Axiom footprint -/

#print axioms reading_reverses_to_inverse
#print axioms the_heat_exchange_is_the_leg_reversal
#print axioms the_heat_exchanges_weld
#print axioms kernelCoord_eq
#print axioms symmetrize_isReturnFace
#print axioms symmetrized_radial_reading
#print axioms in_the_kernel_coordinate
#print axioms the_steps_carry_heat_time
#print axioms the_heat_exchange_is_the_leg_reversal_read_on_the_radial_scale

end RET.Convergence.TheHeatExchangeIsTheLegReversalReadOnTheRadialScale
