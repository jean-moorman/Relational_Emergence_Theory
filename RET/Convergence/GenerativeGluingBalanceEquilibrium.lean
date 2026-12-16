/-
Copyright (c) 2026 RET program. GPL-3.0.

# GenerativeGluingBalanceEquilibrium — the radial pair's two members, `e^{λ₀ s}` and `e^{−λ₀ s}`,
multiply to `1`: the expanding member and the contracting member balance to no net scaling (det = 1)

The radial pair of the trace-scaling is an expansion `e^{λ₀ s}` together with its own contraction
`e^{−λ₀ s}`. Their product is `1` at every `s` — the rate cancellation `λ₀ + (−λ₀) = 0`, structural and
not a temporal limit. At `λ₀ = 2 log φ` and `s = 1` the two members are the cat-map eigenvalues `φ²` and
`φ⁻²`.

**Which member is generative is fixed elsewhere, and it is the contracting one:**
`TheContractingMemberIsTheReturn.the_generative_member_is_the_contracting_one` (the return leg's
member, which carries content to the weld, is `φ⁻²`; `the_swapped_labelling_fails` refutes the other
assignment). The names of the two theorems below keep their historical wording;
their statements are the product law and nothing more.

## What is built

  * **`generative_gluing_balance`** — `traceScale λ₀ s · traceScale (−λ₀) s = 1`: the expanding and the
    contracting member cancel to no net scaling.
  * **`balanced_is_trace_preserving`** — scaling by one member and then by the other returns the trace
    unchanged.
  * **`exp_gen_rate`** — `e^{2 log φ} = φ²`: the expanding member at unit time is the cat-map eigenvalue
    `φ²`.
  * **`catmap_eigenvalue_balance`** — `φ² · φ⁻² = 1`: the cat map's expanding eigenvalue times its
    contracting eigenvalue is `1` (det = 1).

What `det = 1` does **not** give — resonances on the unit circle — is separated out in
`ReturnFlowAsGluingDual.net_closure_ne_resonance_closure` (`φ²·φ⁻² = 1` with `φ² > 1`).
-/

import RET.Convergence.TypeIII1FromCascadeScaling
import RET.Convergence.GL2ZMobiusOrbits
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.GenerativeGluingBalanceEquilibrium

open RET.Convergence.TypeIII1FromCascadeScaling
open Real

/-! ## §1 — the pair's product: expansion × contraction = 1 -/

/-- **F — the two members of the radial pair multiply to `1`.**
`traceScale λ₀ s · traceScale (−λ₀) s = e^{λ₀ s}·e^{−λ₀ s} = 1`: the expanding member and the
contracting member cancel to no net scaling. Structural (`= 1`), not a temporal limit. -/
theorem generative_gluing_balance (lam0 s : ℝ) :
    traceScale lam0 s * traceScale (-lam0) s = 1 := by
  unfold traceScale
  rw [← Real.exp_add, show lam0 * s + (-lam0) * s = 0 by ring, Real.exp_zero]

/-- **F — scaling by one member and then by the other preserves the trace.** For every `s`, scaling
by `θ_s` and then by `θ_{−s}` returns `τ` unchanged. -/
theorem balanced_is_trace_preserving (lam0 s τ : ℝ) :
    traceScale (-lam0) s * (traceScale lam0 s * τ) = τ := by
  rw [← mul_assoc, mul_comm (traceScale (-lam0) s), generative_gluing_balance, one_mul]

/-! ## §2 — the cat-map anchor: `φ²` (expanding) × `φ⁻²` (contracting) = 1 -/

/-- **F — the expanding member at the rate `λ₀ = 2 log φ` and unit time is the cat-map eigenvalue
`φ²`.** `e^{2 log φ} = φ²`. -/
theorem exp_gen_rate : Real.exp (2 * Real.log GL2ZMobiusOrbits.phi) = GL2ZMobiusOrbits.phi ^ 2 := by
  have hpos : (0 : ℝ) < GL2ZMobiusOrbits.phi := lt_trans one_pos GL2ZMobiusOrbits.one_lt_phi
  rw [show 2 * Real.log GL2ZMobiusOrbits.phi = Real.log (GL2ZMobiusOrbits.phi ^ 2) by
        rw [Real.log_pow]; push_cast; ring]
  exact Real.exp_log (by positivity)

/-- **F — the cat-map eigenvalue balance: `φ² · φ⁻² = 1`.** The expanding eigenvalue `φ²` times the
contracting eigenvalue `φ⁻²` is `1` — det = 1, hyperbolic yet area-preserving. The contracting member
`φ⁻²` is the generative one (`TheContractingMemberIsTheReturn`). -/
theorem catmap_eigenvalue_balance :
    GL2ZMobiusOrbits.phi ^ 2 * (GL2ZMobiusOrbits.phi ^ 2)⁻¹ = 1 := by
  have hpos : (0 : ℝ) < GL2ZMobiusOrbits.phi := lt_trans one_pos GL2ZMobiusOrbits.one_lt_phi
  rw [mul_inv_cancel₀ (by positivity)]

/-! ## Verification

0-sorry, no new axiom, no `native_decide`: `generative_gluing_balance`, `balanced_is_trace_preserving`,
`exp_gen_rate`, `catmap_eigenvalue_balance`, each a product law of the radial pair.
-/

#print axioms generative_gluing_balance
#print axioms balanced_is_trace_preserving
#print axioms exp_gen_rate
#print axioms catmap_eigenvalue_balance

end RET.Convergence.GenerativeGluingBalanceEquilibrium
