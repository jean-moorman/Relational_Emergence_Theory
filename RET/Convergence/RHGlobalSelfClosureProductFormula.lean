/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHGlobalSelfClosureProductFormula — the product formula as the GLOBAL `x(x)=x` self-closure.

The spectral-identification residual has been hit, over and over, at ONE place at a time — and a
single place is an open/dissipative subsystem, so locally it can only ever *permit*, never *pin*.
The dyad is the proof: a single hyperbolic place is `det = 1` (measure-preserving) yet has its
resonance OFF the unit circle (`|λ| > 1`, `DyadResonanceBridgeCheck.dyad_det_one_but_resonance_off_circle`).
So "closed locally" does NOT give "resonance real" — and every local route inherits that.

The native global object is the **product formula** `∏_v |x|_v = 1`: the self-relation `x(x)=x`
closing across ALL places at once (the archimedean place × the finite Frobenius places `frob p`,
`RHAdelicFrobeniusIndexing`). At a single place the modulus dissipates (`|λ|_v ≠ 1`); the GLOBAL
modulus is `1` — the net scaling is the IDENTITY, the global mode returns. The local dissipation
CANCELS in the product. So the zeros, as GLOBAL (adelic) resonances, sit on a flow whose modulus
self-closes by the product formula — and a self-closing mode has a real frequency
(`SelfClosureForcesRealFrequency.closure_forces_real_frequency`, shipped).

## What this dissolves, and what it honestly does NOT

DISSOLVES (the false local wall): the dyad / single-place off-circle resonance is NOT an obstruction
to RH. `local_dissipation_cancels` exhibits a place with modulus `> 1` (the dyad) whose product with
the complementary place is `1`; `global_scaling_returns` shows the product formula makes the global
scaling the identity regardless. So treating the local dyad (or any single-place positivity premise)
as "the wall" or "= RH" is the framing error this module corrects.

Does NOT prove RH. The honest residual, now correctly located at the GLOBAL level: that the ζ-zero
modes genuinely *globally self-close* (the phase part returns, not just the modulus) — i.e. the
spectral realization on the norm-1 idele/`PhaseL2` space — whose reality is global Weil positivity.
The closure route does NOT sidestep positivity; it RELOCATES it from the (false) local wall to the
(genuine) global resonance positivity, and feeds the shipped closure engine once the global return
holds. The gain is the reframe: the residual is GLOBAL, not a local dyad; local dissipation is a
non-obstruction, by construction.

## REAL vs RESIDUAL

REAL (0-sorry): `local_dissipation_cancels` (a single place off-circle, `> 1`, with global product
`1` — the dyad cancels); `global_scaling_returns` (product formula ⟹ the global modulus scaling is
the identity, the mode returns at the modulus level, regardless of local dissipation);
`global_self_closure_forces_real` (a global mode that also phase-closes has real frequency, via the
shipped closure engine); capstone `product_formula_global_self_closure`. RESIDUAL: that the ζ-zero
modes globally phase-close (the global spectral realization / Weil positivity at the norm-1 idele
level). Does NOT prove RH.

**Status (2026-12):** this module is RET-native and does not mention ζ. RH is open: the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved. Nothing here supplies that step.
-/

import RET.Convergence.SelfClosureForcesRealFrequency
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHGlobalSelfClosureProductFormula

open Complex

/-! ## §1 — Local dissipation cancels in the product formula -/

/-- **REAL — a single place can be off-circle (dissipative) while the global product is `1`.** The
two-place model (archimedean × one finite place): the archimedean modulus is `2 > 1` (the dyad's
off-circle `|λ| > 1`), the finite modulus is `1/2 < 1`, and the product formula holds: `2 · (1/2) = 1`.
So local dissipation (the dyad) is consistent with — and CANCELLED by — the global product formula.
A single dissipative place is NOT an obstruction to the global closure. -/
theorem local_dissipation_cancels :
    ∃ r : Bool → ℝ, 1 < r true ∧ r false < 1 ∧ (∏ v, r v) = 1 := by
  refine ⟨fun b => bif b then 2 else 1 / 2, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · rw [Fintype.prod_bool]; norm_num

/-! ## §2 — The product formula makes the global modulus scaling the identity -/

/-- **REAL — the product formula ⟹ the global scaling returns the mode (modulus self-closure).** If
the local moduli satisfy `∏_v r_v = 1` (the product formula), then the global scaling `(∏_v r_v) • ψ`
is exactly `ψ` — the net scaling is the IDENTITY, regardless of any individual `r_v ≠ 1` (the local
dissipation). This is `x(x)=x` at the modulus/global level: the self-relation closes across all
places even though no single place does. -/
theorem global_scaling_returns {ι : Type*} [Fintype ι] (r : ι → ℝ) (hpf : (∏ v, r v) = 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ψ : H) :
    (∏ v, (r v : ℂ)) • ψ = ψ := by
  have h1 : (∏ v, (r v : ℂ)) = 1 := by
    rw [← Complex.ofReal_prod, hpf]; norm_num
  rw [h1, one_smul]

/-! ## §3 — A global self-closing mode has a real frequency (the shipped engine) -/

/-- **REAL — global self-closure forces a real frequency.** A GLOBAL mode `ψ ≠ 0` whose flow returns
at a real period `T ≠ 0` (`e^{iTΛ} • ψ = ψ`) has a real global frequency (`Im Λ = 0`). This is the
shipped closure engine (`SelfClosureForcesRealFrequency.closure_forces_real_frequency`) applied at the
GLOBAL level — where the product formula (§2) makes the return possible despite local dissipation. -/
theorem global_self_closure_forces_real
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Λ : ℂ) (T : ℝ) (hT : T ≠ 0) (ψ : H) (hψ : ψ ≠ 0)
    (hclose : Complex.exp ((T : ℂ) * Complex.I * Λ) • ψ = ψ) :
    Λ.im = 0 :=
  SelfClosureForcesRealFrequency.closure_forces_real_frequency Λ T hT ψ hψ hclose

/-! ## §4 — Capstone: the local dyad is dissolved; the residual is global -/

/-- **REAL (assembled) — the product formula as the global self-closure that dissolves the local
dyad.** Three faces of one statement: (a) a single place can be off-circle (the dyad, `> 1`) with the
global product `1` — local dissipation cancels; (b) the product formula makes the global scaling the
identity (the modulus self-closes), regardless of local dissipation; (c) a global mode that also
phase-closes has a real frequency (the shipped engine). So no SINGLE place is asked to pin anything:
the zeros are global resonances of a flow that self-closes by the product formula. Does NOT prove RH —
the residual (the global phase-return of the zero modes = Weil positivity at the norm-1 idele level)
is correctly relocated from the false local wall to the global level. -/
theorem product_formula_global_self_closure
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    (∃ r : Bool → ℝ, 1 < r true ∧ r false < 1 ∧ (∏ v, r v) = 1) ∧
    (∀ (r : Bool → ℝ), (∏ v, r v) = 1 → ∀ ψ : H, (∏ v, (r v : ℂ)) • ψ = ψ) ∧
    (∀ (Λ : ℂ) (T : ℝ), T ≠ 0 → ∀ ψ : H, ψ ≠ 0 →
      Complex.exp ((T : ℂ) * Complex.I * Λ) • ψ = ψ → Λ.im = 0) := by
  refine ⟨local_dissipation_cancels, ?_, ?_⟩
  · intro r hpf ψ; exact global_scaling_returns r hpf ψ
  · intro Λ T hT ψ hψ hclose
    exact global_self_closure_forces_real Λ T hT ψ hψ hclose

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `local_dissipation_cancels` (a place off-circle `> 1` with global product
   `1` — the dyad cancels); `global_scaling_returns` (product formula `∏ r_v = 1` ⟹ the global scaling
   `(∏ r_v) • ψ = ψ`, the modulus self-closes regardless of local dissipation, via `Complex.ofReal_prod`
   + `one_smul`); `global_self_closure_forces_real` (the shipped `closure_forces_real_frequency` at the
   global level); capstone `product_formula_global_self_closure`.

2. **The reframe (the point).** Every local route hits the SAME residual because a single place is
   open/dissipative — the dyad (`det = 1` but `|λ| > 1` off-circle) is the proof that "closed locally"
   ⇏ "resonance real." The product formula `∏_v |x|_v = 1` is the GLOBAL `x(x)=x` self-closure across
   all places; the global modulus is the identity (§2) even though each place dissipates (§1). So the
   local dyad / single-place positivity is NOT the wall and is NOT RH — it is a non-obstruction that
   cancels in the product. The residual is GLOBAL.

3. **RESIDUAL (honest — does NOT prove RH).** That the ζ-zero modes genuinely globally
   PHASE-close (the return `e^{iTΛ} • ψ = ψ` for the zero modes on the norm-1 idele / `PhaseL2` space)
   — the global spectral realization, whose reality is global Weil positivity. The closure route does
   NOT sidestep positivity; it relocates it from the false local wall to the genuine global level and
   feeds the shipped engine once the global return holds.

4. **Scope.** 0-sorry; RH is not closed; no closure claim is made.

5. **0-sorry / 0-new-axiom; NO `native_decide`.** Via `Fintype.prod_bool`, `Complex.ofReal_prod`,
   `one_smul`, and the shipped `closure_forces_real_frequency`. `#print axioms` guard below.
-/

#print axioms local_dissipation_cancels

#print axioms global_scaling_returns

#print axioms product_formula_global_self_closure

end RET.Convergence.RHGlobalSelfClosureProductFormula
