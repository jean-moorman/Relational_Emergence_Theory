/-
Copyright (c) 2026 RET program. GPL-3.0.

# ReturnFlowAsGluingDual — unmasking the RETURN FLOW: the gluing contraction `−λ₀` as the L2-closing
  dual of the L3 scaling `+λ₀`, with the Koopman `det=1 ⟹ real spectrum` mask stripped.

The trace-scaling's *outward* leg — the L3 octonionic-break scaling `θ_s = e^{λ₀ s}` (`+λ₀`) — is
unmasked (aspects #1–#7). Its dual is the **return flow**: the gluing contraction `θ_{−s} = e^{−λ₀ s}`
(`−λ₀`), the L2-direction that closes the cascade back onto the discrete-spectral flow (the 7→1
return). The two balance: `θ_s · θ_{−s} = 1` — the net cycle closes (`det=1`, the out-and-back cancel).

But `GenerativeGluingBalanceEquilibrium` reads that balance as "measure-preserving ⟹ **unitary
Koopman ⟹ real spectrum** ⟹ full-closure mechanism." **That is the `det=1 ≠ unitary` mask.** This
module strips it: `det=1` (the net cycle) does NOT put the resonances on the circle. The cat-map is the
witness — `φ² · φ⁻² = 1` (`det=1`) yet `φ² > 1` (off the unit circle). The "unitary Koopman" of a
measure-preserving map is the *induced* spectrum (on-circle for any such map, trivially); the
*resonances* (`φ², φ⁻²`) are off-circle for a hyperbolic one. So the return flow's net balance is the
cycle closing — **not** the closure (the resonances on `Re=½`). Those are different, and the latter is
not claimed here.

## HONEST SCOPE — unmasks the return flow + corrects the Koopman mask; closure NOT assessed

REAL (0-sorry): the return flow as the gluing dual `−λ₀`; the net cycle `θ_s·θ_{−s}=1`; and the
explicit correction `det=1 ⇏ on-circle` (the cat-map balance with `φ² > 1` off-circle), stripping
`GenerativeGluingBalanceEquilibrium`'s "unitary Koopman ⟹ real spectrum" overclaim.

Does NOT assess the **closure** — whether the resonances actually sit on `Re=½` (the discrete–spectral
coherence = RH-equivalent). That is the SEPARATE open object, deliberately untouched: the net cycle
(`det=1`) is the gluing closing the scaling, not the resonances being unimodular. No ζ-zero, no
membership, no positivity here.

**Status (2026-12):** this module is RET-native and does not mention ζ. RH is open: the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved. Nothing here supplies that step.
-/

import RET.Convergence.TypeIII1FromCascadeScaling
import RET.Convergence.GenerativeGluingBalanceEquilibrium
import RET.Convergence.GL2ZMobiusOrbits
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.ReturnFlowAsGluingDual

open RET.Convergence.TypeIII1FromCascadeScaling (traceScale)
open RET.Convergence.GenerativeGluingBalanceEquilibrium (generative_gluing_balance catmap_eigenvalue_balance)
open RET.Convergence.GL2ZMobiusOrbits (phi phi_sq one_lt_phi)

/-! ## §1 — The return flow: the gluing contraction `−λ₀`, dual to the L3 scaling `+λ₀` -/

/-- The **return flow**: the gluing contraction `θ_{−s} = e^{−λ₀ s}`, dual to the L3 outward scaling
`θ_s = e^{λ₀ s}`. The L2-direction — closing the cascade back onto the discrete-spectral flow (the 7→1
return), undoing the net scaling. -/
noncomputable def returnFlow (lam0 s : ℝ) : ℝ := traceScale (-lam0) s

/-! ## §2 — The net cycle closes: scaling × return = 1 (the out-and-back cancel) -/

/-- **REAL — the 7→1 cycle closes at the net level.** The L3 scaling `θ_s` and the return flow
`θ_{−s}` cancel: `θ_s · θ_{−s} = 1` (`generative_gluing_balance`). The out (L3 break, `+λ₀`) and back
(L2 gluing, `−λ₀`) compose to no-net-scaling — the cascade returns to itself at the level of the net
flow (`det = 1`). -/
theorem cycle_closes_net (lam0 s : ℝ) : traceScale lam0 s * returnFlow lam0 s = 1 := by
  unfold returnFlow; exact generative_gluing_balance lam0 s

/-! ## §3 — Stripping the Koopman mask: `det = 1` does NOT put the resonances on the circle -/

/-- **REAL — `det = 1` (the net cycle) does NOT imply the resonance is on-circle.** The cat-map balance
`φ² · φ⁻² = 1` holds (`det = 1`) *while* the eigenvalue `φ² > 1` is OFF the unit circle. So a
measure-preserving (`det = 1`) balance is consistent with hyperbolic, off-circle resonances. The
inference "`det=1` ⟹ unitary Koopman ⟹ real spectrum" (`GenerativeGluingBalanceEquilibrium`'s
overclaim) conflates the induced/Koopman spectrum (on-circle for ANY measure-preserving map, trivially)
with the resonance spectrum (`φ², φ⁻²`, off-circle here). The net cycle is NOT the closure. -/
theorem net_balance_but_resonance_offcircle :
    phi ^ 2 * (phi ^ 2)⁻¹ = 1 ∧ 1 < phi ^ 2 :=
  ⟨catmap_eigenvalue_balance, by nlinarith [one_lt_phi, phi_sq]⟩

/-- **REAL — the explicit gap: net-cycle closure ≠ resonance closure.** There is a `det = 1` balance
(`φ²·φ⁻²=1`) whose resonance `φ²` is *not* on the unit circle (`φ² ≠ 1`). So "the cycle closes
(`det=1`)" and "the resonances are on the circle" are genuinely different statements — the return
flow's balance gives the former, never the latter. -/
theorem net_closure_ne_resonance_closure : phi ^ 2 * (phi ^ 2)⁻¹ = 1 ∧ phi ^ 2 ≠ 1 :=
  ⟨catmap_eigenvalue_balance, ne_of_gt (by nlinarith [one_lt_phi, phi_sq])⟩

/-! ## §4 — Capstone: the return flow unmasked, the false closure-claim corrected -/

/-- **REAL (assembled) — the return flow as the gluing dual, with the Koopman mask off.** The return
flow `θ_{−s}` (the L2 gluing, `−λ₀`) is dual to the L3 scaling `θ_s` (`+λ₀`); they balance to the net
cycle `θ_s·θ_{−s}=1` (`cycle_closes_net`, `det=1`, the 7→1 return at the net-flow level). But `det=1`
does NOT make the resonances unimodular (`net_balance_but_resonance_offcircle`: `φ²·φ⁻²=1` with `φ²>1`
off-circle) — `GenerativeGluingBalanceEquilibrium`'s "unitary Koopman ⟹ real spectrum" is the Koopman
conflation, here corrected. The return flow is unmasked; the resonance CLOSURE (on `Re=½`) is the
separate, untouched open. -/
theorem return_flow_unmasked (lam0 s : ℝ) :
    (traceScale lam0 s * returnFlow lam0 s = 1) ∧
    (phi ^ 2 * (phi ^ 2)⁻¹ = 1 ∧ 1 < phi ^ 2) :=
  ⟨cycle_closes_net lam0 s, net_balance_but_resonance_offcircle⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `returnFlow` (the gluing contraction `−λ₀`, the L2-closing dual of the L3
   scaling `+λ₀`); `cycle_closes_net` (the net cycle `θ_s·θ_{−s}=1`, cited `generative_gluing_balance`);
   `net_balance_but_resonance_offcircle` + `net_closure_ne_resonance_closure` (the cat-map balance
   `det=1` with the eigenvalue `φ²>1` OFF the circle — `det=1 ⇏ on-circle`); capstone
   `return_flow_unmasked`.

2. **What this unmasks (the return flow) + corrects (the Koopman mask).** The return flow is the gluing
   dual `−λ₀` (the L2-direction closing the L3 scaling `+λ₀`); the 7→1 cycle closes at the net level
   (`det=1`). And it strips `GenerativeGluingBalanceEquilibrium`'s false closure-claim: `det=1` is the
   net cycle, NOT the resonances on-circle — the cat-map witnesses `det=1` with off-circle resonances,
   so "unitary Koopman ⟹ real spectrum" conflates the induced spectrum (trivially on-circle) with the
   resonance spectrum (off-circle for a hyperbolic map).

3. **HONEST SCOPE — closure NOT assessed.** Deliberately does not touch whether the resonances sit on
   `Re=½` (the discrete–spectral coherence = RH-equivalent) — that is the separate open object. The net
   cycle is the gluing closing the scaling; the closure is the resonance location. No ζ-zero, no
   membership, no positivity.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** Via the cited `generative_gluing_balance`,
   `catmap_eigenvalue_balance` + `nlinarith`. `#print axioms` guard below.
-/

#print axioms cycle_closes_net
#print axioms net_balance_but_resonance_offcircle
#print axioms net_closure_ne_resonance_closure
#print axioms return_flow_unmasked

end RET.Convergence.ReturnFlowAsGluingDual
