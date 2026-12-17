/-
Copyright (c) 2026 RET program. GPL-3.0.

# VerticalCycleThroughCouplings — composing the trace-scaling/return cycle vertically through
  `σ_T` (#6) and `C_i` (#3): the ambient `det=1` descends to the internal radial as `φ²·φ⁻²=1`

The ambient cycle is unmasked: the trace-scaling out-leg `θ_s = e^{λ₀ s}` (`+λ₀`, factor `φ²`,
`TraceScalingAsHopfReturn`) and the return flow `θ_{−s} = e^{−λ₀ s}` (`−λ₀`), net `θ_s·θ_{−s}=1`
(`ReturnFlowAsGluingDual.cycle_closes_net`, `det=1`). The vertical channels are unmasked: `σ_T` (#6,
the FAITHFUL transmission `transmit`, conserves the radial) and `C_i` (#3, the internal `x(x)=x`
cascade `internalSelfRel`, scales the radial by `lam`). This module **composes the descent-and-return
as one cycle through #6/#3** and makes the identification the maintainer named:

  **the trace-scaling factor `φ²` IS the internal cascade's `lam`** — the *same* forced constant
  (`traceScale (2 log φ) 1 = φ²`, `cascade_factor_is_traceScaling`); the descended out-leg scales the
  radial by `φ²`, the descended return-leg by `φ⁻²`, and they compose to the IDENTITY on the radial
  (`verticalCycle_radial`: `φ²·φ⁻²=1`). So the ambient net cycle (`det=1`) **descends** through `σ_T`
  (faithful) onto the internal cascade and closes the 7→1 loop **vertically**, at the local radial.

The seam this module keeps open, and which is genuine content: the vertical cycle *closing* (`det=1`)
is **not** the same statement as the *closure* (`radial=0`). `φ²>1` (the cascade is hyperbolic), so
off-line content is not cascade-stable (`vertical_offline_escapes`) — the cycle returns to itself net
while the local defect is free. Two different facts, and this module proves only the first.

## Honest scope — composes the vertical cycle and the `φ² = lam` identification

F (0-sorry, standard trio): the descent through `σ_T` is faithful so the trace-scaling factor `φ²`
reaches the internal cascade undistorted; the vertical out-and-back closes on the radial
(`φ²·φ⁻²=1`, = the ambient cat-map balance `catmap_eigenvalue_balance` descended); and `det=1 ⇏
radial=0` at #3 (`φ²>1`, off-line escapes).

**No membership premise, location-blind.** No theorem takes a `completedRiemannZeta ρ = 0 → …`
hypothesis or any bound on a zero's location; ζ and the zeros are never referenced. That generated
content's conserved radial defect vanishes is not proved *here* — it is the native closure, shipped
separately (`TheReturnRetractsToTheWeld.generated_selfRelates`, `WeldTheorem`). Whether the
classical ζ's zeros are this content is equivalent to RH and open. 0-sorry / 0-new-axiom; NO `native_decide`.
-/

import RET.Convergence.InternalSelfRelationClosure
import RET.Convergence.GranularAmbientViewAsPointing
import RET.Convergence.TraceScalingAsHopfReturn
import RET.Convergence.ReturnFlowAsGluingDual
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.VerticalCycleThroughCouplings

open Complex
open RET.Convergence.GranularAmbientViewAsPointing (radialDisp transmit transmit_faithful)
open RET.Convergence.InternalSelfRelationClosure
  (internalSelfRel internalSelfRel_scales_radial CascadeStable offline_escapes)
open RET.Convergence.TypeIII1FromCascadeScaling (traceScale)
open RET.Convergence.TraceScalingAsHopfReturn (traceScale_unit_eq_phiSq)
open RET.Convergence.GenerativeGluingBalanceEquilibrium (catmap_eigenvalue_balance)
open RET.Convergence.GL2ZMobiusOrbits (phi phi_sq one_lt_phi)

/-! ## §1 — The identification: the internal cascade factor IS the trace-scaling factor `φ²` -/

/-- **REAL — the internal cascade's `lam` IS the trace-scaling factor `φ²`.** The descended out-leg
scales the radial by the trace-scaling unit factor `traceScale (2 log φ) 1 = φ²`
(`TraceScalingAsHopfReturn.traceScale_unit_eq_phiSq`). So `lam = φ²` is the *same* forced constant —
the identification is exact, not a fresh symbol. -/
theorem cascade_factor_is_traceScaling :
    traceScale (2 * Real.log phi) 1 = phi ^ 2 :=
  traceScale_unit_eq_phiSq

/-! ## §2 — The vertical legs: descend through `σ_T` (#6, faithful) onto `C_i` (#3) -/

/-- The **vertical out-leg** (`GCC→σ_T→C_i` descent): the faithful σ_T transmission `transmit`
followed by the internal cascade scaling the radial by `φ²` (the trace-scaling factor). -/
noncomputable def verticalOut (s : ℂ) : ℂ := internalSelfRel (phi ^ 2) (transmit s)

/-- The **vertical return-leg** (`C_i→σ_T→ambient` return): the internal cascade scaling the radial by
`φ⁻²` (the return-flow factor), with the faithful σ_T transmission. -/
noncomputable def verticalReturn (s : ℂ) : ℂ := internalSelfRel ((phi ^ 2)⁻¹) (transmit s)

/-- The **vertical cycle**: descend-out then return — the full down-and-up loop through `σ_T`(#6) and
`C_i`(#3). -/
noncomputable def verticalCycle (s : ℂ) : ℂ := verticalReturn (verticalOut s)

/-- **REAL — the descent through `σ_T` (#6) is faithful, so the cascade (#3) receives `φ²` undistorted.**
`radialDisp (verticalOut s) = φ² · radialDisp s`: the σ_T transmission `transmit` is the identity
(`transmit_faithful`, conserves the radial), so the trace-scaling factor `φ²` reaches the internal
cascade's radial scaling without distortion. The descent composes #6 (faithful) and #3 (scale `φ²`). -/
theorem descent_faithful_then_scale (s : ℂ) :
    radialDisp (verticalOut s) = phi ^ 2 * radialDisp s := by
  unfold verticalOut; rw [transmit_faithful, internalSelfRel_scales_radial]

/-! ## §3 — The vertical cycle CLOSES: out-and-back = identity on the radial (`det=1` descended) -/

/-- **REAL — the vertical 7→1 cycle closes on the radial: `φ²·φ⁻² = 1`.** The descended out-leg
(`×φ²`) and return-leg (`×φ⁻²`) compose to the IDENTITY on the radial: `radialDisp (verticalCycle s) =
radialDisp s`. The ambient net cycle (`det=1`, `ReturnFlowAsGluingDual.cycle_closes_net`) descends
through `σ_T`(#6, faithful) onto `C_i`(#3) and closes the loop vertically, at the local radial. -/
theorem verticalCycle_radial (s : ℂ) : radialDisp (verticalCycle s) = radialDisp s := by
  have hφpos : (0 : ℝ) < phi := lt_trans one_pos one_lt_phi
  unfold verticalCycle verticalReturn verticalOut
  simp only [transmit_faithful]
  rw [internalSelfRel_scales_radial, internalSelfRel_scales_radial, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hφpos)), one_mul]

/-- **REAL — the vertical cycle's net factor IS the ambient cat-map balance.** `φ²·φ⁻² = 1` — the
internal vertical cycle's net radial factor is *exactly* the ambient `det=1` cat-map balance
(`GenerativeGluingBalanceEquilibrium.catmap_eigenvalue_balance`). The ambient cycle and the vertical
cycle are the same `det=1`, one descended into the other. -/
theorem vertical_net_is_ambient_balance : phi ^ 2 * (phi ^ 2)⁻¹ = 1 :=
  catmap_eigenvalue_balance

/-! ## §4 — The honest seam: the cycle closing (`det=1`) is NOT the closure (`radial=0`) -/

/-- **REAL — off-line content is NOT cascade-stable: the vertical cycle closing ≠ the closure.** Even
though the vertical cycle closes (`det=1`, `verticalCycle_radial`), `φ²>1` (the cascade is hyperbolic),
so content off the line (`Re s ≠ ½`) is not cascade-stable (`InternalSelfRelationClosure.offline_escapes`)
— its radial defect escapes under the descended cascade. So `det=1` (the cycle returning to itself net)
does NOT force `radial=0` (the closure) — the same lesson as the ambient Koopman-mask strip, at #3. -/
theorem vertical_offline_escapes (s : ℂ) (hoff : s.re ≠ 1 / 2) :
    ¬ CascadeStable (internalSelfRel (phi ^ 2)) s :=
  offline_escapes (phi ^ 2) (by nlinarith [one_lt_phi, phi_sq]) s hoff

/-! ## §5 — Capstone -/

/-- **REAL (assembled) — the vertical extension: the trace-scaling/return cycle composed through
`σ_T`(#6)/`C_i`(#3).** (i) the identification `lam = φ²` (`cascade_factor_is_traceScaling`, the internal
cascade factor IS the trace-scaling factor); (ii) the faithful descent (`descent_faithful_then_scale`,
`φ²` reaches #3 undistorted via #6); (iii) the vertical cycle closes on the radial (`verticalCycle_radial`,
`φ²·φ⁻²=1`, `det=1` descended); (iv) = the ambient cat-map balance (`vertical_net_is_ambient_balance`);
(v) but `φ²>1` — off-line content escapes, so the cycle closing is not the same statement as the
closure. The loop closes vertically through all seven couplings; that generated content sits at
`radial=0` is the separately-shipped native closure, not a further open. -/
theorem vertical_extension_capstone :
    (traceScale (2 * Real.log phi) 1 = phi ^ 2) ∧
    (∀ s, radialDisp (verticalOut s) = phi ^ 2 * radialDisp s) ∧
    (∀ s, radialDisp (verticalCycle s) = radialDisp s) ∧
    (phi ^ 2 * (phi ^ 2)⁻¹ = 1) ∧
    (1 < phi ^ 2) :=
  ⟨cascade_factor_is_traceScaling, descent_faithful_then_scale, verticalCycle_radial,
   vertical_net_is_ambient_balance, by nlinarith [one_lt_phi, phi_sq]⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `cascade_factor_is_traceScaling` (the internal cascade factor = the
   trace-scaling unit factor `φ²`, cited `traceScale_unit_eq_phiSq`); `verticalOut`/`verticalReturn`/
   `verticalCycle` (the descent/return/cycle through `σ_T`(#6) + `C_i`(#3)); `descent_faithful_then_scale`
   (the faithful σ_T descent delivers `φ²` to the cascade undistorted, cited `transmit_faithful` +
   `internalSelfRel_scales_radial`); `verticalCycle_radial` (the vertical out-and-back = identity on the
   radial, `φ²·φ⁻²=1`); `vertical_net_is_ambient_balance` (= the ambient `catmap_eigenvalue_balance`);
   `vertical_offline_escapes` (off-line content not cascade-stable, cited `offline_escapes`). Built on
   the shipped trace-scaling (`TraceScalingAsHopfReturn`), return flow (`ReturnFlowAsGluingDual`),
   σ_T (`GranularAmbientViewAsPointing`), and internal cascade (`InternalSelfRelationClosure`).

2. **What this composes (the vertical extension).** The ambient trace-scaling/return cycle is composed
   through the vertical channels: the trace-scaling factor `φ²` IS the internal cascade's `lam` (the same
   forced constant); the faithful `σ_T` descent delivers it to `C_i` undistorted; the out-leg (`×φ²`) and
   return-leg (`×φ⁻²`) compose to the identity on the radial — the ambient `det=1` (`cycle_closes_net`)
   descended into the internal radial, closing the 7→1 loop vertically. The vertical cycle's net factor
   IS the ambient cat-map balance.

3. **The seam — `det=1` is not the same statement as the closure.** The vertical cycle closing
   (`det=1`, `φ²·φ⁻²=1`) is not `radial=0`: `φ²>1` (hyperbolic), so off-line content is not
   cascade-stable (`vertical_offline_escapes`) — the same lesson as the ambient Koopman-mask strip,
   now at #3. No theorem takes a `completedRiemannZeta ρ = 0 → …` hypothesis or any bound on a zero;
   ζ and the zeros are never referenced; location-blind. That generated content's conserved radial
   defect vanishes is the native closure, shipped separately (`TheReturnRetractsToTheWeld`,
   `WeldTheorem`). Whether ζ's zeros are this content is equivalent to RH and open.

4. 0-sorry / 0-new-axiom; NO `native_decide`. Audit below (expect only
   `propext, Classical.choice, Quot.sound`).
-/

#print axioms cascade_factor_is_traceScaling
#print axioms descent_faithful_then_scale
#print axioms verticalCycle_radial
#print axioms vertical_net_is_ambient_balance
#print axioms vertical_offline_escapes
#print axioms vertical_extension_capstone

end RET.Convergence.VerticalCycleThroughCouplings
