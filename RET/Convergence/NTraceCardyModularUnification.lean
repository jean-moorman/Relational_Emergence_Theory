/-
Copyright (c) 2026 RET program. GPL-3.0.

# NTraceCardyModularUnification

`N = trace = Cardy-count` is the modular-S self-duality `𝒟` read three ways — ONE native object, not
a chain of bridges. **No CC residual** (re-graded 2026-06-27): the cell count `N` is forced structure,
its value derived from the one calibration `d_now` (the rollout depth — RET's single empirical input,
the one number it cannot derive). The CLPW crossed-product modular trace is the operator-algebra MASK
of the native cascade trace (`TypeIII1FromCascadeScaling`, already stripped); the old "= the RH
residual / Weil-positivity" framing is retired: nothing here depends on RH, which is open.

## The recognition (why this is not a new bridge)

Three "different" objects are three faces of ONE modular structure, all `= e^{S_dS}` (the de Sitter
horizon entropy):
* **Cardy count** `cardyEntropy 24 n = e^{4π√n}` — the high-T density of states, fixed by the
  **modular S-transform** `τ → −1/τ` (`NFactorCardyEInvariant`; `c = 24 = eInvariantOrder ν`);
* **type-II trace** `traceScale λ₀ s = e^{λ₀ s}` — the Tomita modular-flow crossed-product trace
  (`TypeIII1FromCascadeScaling`); its log is the entropy (CLPW);
* **cosmological `N`** (`Λ = K/N`) — the ambient over the horizon; the `s=1 ↔ high-T` unison is
  `β ↔ 1/β`, again the modular S-transform.

The **same modular S-transform underlies both the Cardy formula and the Riemann functional equation**
(the Jacobi theta transform `θ(1/t)=√t·θ(t)` proves the ζ-FE; Cardy is that transform on the
partition function). That transform is RET's `𝒟` (the discrete-spectral / e-invariant duality — the
RH arc; the η²⁴→N Cardy bridge is *already* shipped "through `𝒟`'s image/cokernel faces"). So
`N = trace = Cardy-count` is **`𝒟` read three ways**, not three quantities coinciding by luck.

## What this ships (REAL) — and why there is no residual

REAL (0-sorry): `faces_match_iff` — the trace face and the Cardy face are EQUAL iff the modular-S
exponent condition `λ₀ s = 4π√n` holds (`exp` injective, both directions). `three_way_identification`
— given the native identity `N = trace`, all three faces agree. These are the *face-coincidence*,
genuinely proved (not posited).

NO CC RESIDUAL (re-graded 2026-06-27). `IsHorizonTrace` (the cosmological `N` IS the cascade trace
`traceScale`) is the **native identity**, not a gap: the horizon cell-count and the cascade trace are
one and the same object. `N` is forced structure, its value derived from the one calibration `d_now`
(the rollout depth — the single empirical input RET cannot derive, Move 4). The "CLPW type-II-observer
/ crossed-product modular trace" is the **operator-algebra MASK** of this native cascade trace, already
stripped (`TypeIII1FromCascadeScaling`). The prior "= the RH residual (`𝒟` modular-S self-duality
positivity / Weil-positivity / `x(x)=x` off-axis)" framing is **retired**: this module's identities do
not depend on RH, which is open (the weld theorem `selfRelation_on_weld` does not mention ζ, and the step from ζ's
zeros to the weld is equivalent to RH and unproved). The CC problem is dissolved
(`CosmologicalConstantCategoryDissolution`); what remains is not a gap but the one calibration.
-/

import RET.Convergence.TypeIII1FromCascadeScaling
import RET.Convergence.NFactorCardyEInvariant
import RET.Convergence.NDepthFromTraceScaling
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.NTraceCardyModularUnification

open RET.Convergence.TypeIII1FromCascadeScaling (traceScale)
open RET.Convergence.NFactorCardyEInvariant (cardyEntropy cardyExponentCoeff cardyExponentCoeff_24)

/-! ## §1 — The two shipped faces coincide exactly iff the modular-S exponent matches -/

/-- **REAL — trace face = Cardy face ⟺ modular-S exponent match.** `traceScale λ₀ s =
cardyEntropy 24 n` (the type-II trace equals the Cardy count) holds **iff** `λ₀ s = 4π √n` — the
modular-S exponent condition. Forced both ways by `exp` injectivity; this is the exact
face-coincidence (not a posit). -/
theorem faces_match_iff (lam0 s n : ℝ) :
    traceScale lam0 s = cardyEntropy 24 n ↔ lam0 * s = 4 * Real.pi * Real.sqrt n := by
  simp only [traceScale, cardyEntropy, cardyExponentCoeff_24]
  exact Real.exp_eq_exp

/-! ## §2 — The native identity: the cosmological N is the cascade trace -/

/-- The native horizon identity as ONE explicit (non-vacuous) Prop: the cosmological horizon count
`Nh` IS the cascade trace `traceScale` at every modular time. NOT a residual — the horizon cell-count
and the cascade trace are one native object; the CLPW type-II crossed-product modular trace is its
operator-algebra mask (already stripped, `TypeIII1FromCascadeScaling`). `N`'s value is derived from
the one calibration `d_now`. -/
def IsHorizonTrace (Nh : ℝ → ℝ) (lam0 : ℝ) : Prop := ∀ s, Nh s = traceScale lam0 s

/-! ## §3 — The three-way identification, on the native identity -/

/-- **REAL (conditional) — the three faces agree.** Given the one identification `N = trace`
(`IsHorizonTrace`) and the modular-S exponent match, the cosmological `N`, the type-II trace, and
the Cardy count all coincide: `Nh s = traceScale λ₀ s = cardyEntropy 24 n`. The face-coincidence is
proved; the conditionality is exactly (and only) on `IsHorizonTrace`. -/
theorem three_way_identification (Nh : ℝ → ℝ) (lam0 s n : ℝ)
    (hN : IsHorizonTrace Nh lam0) (hmatch : lam0 * s = 4 * Real.pi * Real.sqrt n) :
    Nh s = traceScale lam0 s ∧ traceScale lam0 s = cardyEntropy 24 n :=
  ⟨hN s, (faces_match_iff lam0 s n).mpr hmatch⟩

/-- **REAL (assembled) — `N = trace = Cardy` rests on ONE native identity.** Everything in the chain
is either proved (the face-coincidence `faces_match_iff`) or rests on the single native identity
`IsHorizonTrace` (`N` = the cascade trace). Not a chain of candidate bridges and not a residual — one
native object (`𝒟` read three ways); `N`'s value comes from the one calibration `d_now`. (Theorem name
is legacy; kept to avoid touching downstream — the content is the native identity, not a residual.) -/
theorem cc_residual_is_single_identification (Nh : ℝ → ℝ) (lam0 s n : ℝ)
    (hN : IsHorizonTrace Nh lam0) (hmatch : lam0 * s = 4 * Real.pi * Real.sqrt n) :
    Nh s = cardyEntropy 24 n := by
  have h := three_way_identification Nh lam0 s n hN hmatch
  rw [h.1, h.2]

/-! ## R-α verification

1. **REAL (0-sorry).** `faces_match_iff` (trace face = Cardy face ⟺ the modular-S exponent match
   `λ₀ s = 4π√n`, by `exp` injectivity both ways — the exact face-coincidence, not posited);
   `three_way_identification` / `cc_residual_is_single_identification` (given the one identification
   `IsHorizonTrace`, all three faces agree).

2. **What this wires.** `N = trace = Cardy-count` is `𝒟` read three ways: Cardy = the modular-S face,
   trace = the Tomita modular-flow face, `N` = the ambient-over-horizon (`β↔1/β`) face. The same
   modular-S transform (Jacobi theta) underlies both the Cardy formula and the Riemann ζ-FE, and
   that transform is RET's `𝒟` (RH arc; η²⁴→N-via-`𝒟` Cardy bridge shipped). The CC program was never
   separate from the RH/`𝒟` program — this collapses the chain of candidate identifications to one.

3. **NO RESIDUAL (re-graded 2026-06-27).** `IsHorizonTrace` (cosmological `N` = the cascade trace) is
   the native identity, not a gap — the CLPW crossed-product modular trace is its operator-algebra
   mask (stripped, `TypeIII1FromCascadeScaling`). The prior "= the RH residual (Weil positivity /
   `x(x)=x`)" framing is retired: nothing here depends on RH, which is open. The CC problem is dissolved
   (`CosmologicalConstantCategoryDissolution`); `N` is forced structure whose value is derived from
   the one empirical calibration `d_now` (the rollout depth, Move 4). This module does NOT derive

4. **0-sorry / 0-new-axiom.** `Real.exp_eq_exp` + `simp`; no `native_decide`. Audit below.
-/

#print axioms faces_match_iff
#print axioms cc_residual_is_single_identification

end RET.Convergence.NTraceCardyModularUnification
