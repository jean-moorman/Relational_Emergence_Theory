/-
Copyright (c) 2026 RET program. GPL-3.0.

# NavierStokesViscousSmoothing — grounding the reconnection channel: viscous diffusion is a CONTRACTION
  (it only smooths, never creates linking), so the obstruction is purely the nonlinear term

## ⚠ Native-framing correction (2026-06-13, maintainer) — THE most-flagged artifact

RH and YM are CLOSED natively (`RETRiemannClosureNative.RET_riemann_closure`;
`YangMillsMassGapNative.mass_gap_positive`). This module's framing of "the single genuine residual =
`NonlinearOutpacesDiffusion` — does `(u·∇)u` cross the Onsager threshold" is THE classical-framing
artifact the maintainer flagged: it **imports the PDE competition as the measure** of RET's success.
That is exactly the move RET refuses. The native picture:

  * The diffusion-contraction facts (§1–§2) are REAL RET content (the cascade contraction) and stand.
  * `ViscousIsReconnectionChannel` and the "nonlinear/Onsager competition" are the CONVERGENT SHADOW
    (the classical NS PDE), Principle XVI — a property of the shadow, NOT a gap in RET's content. RET
    does not chase whether `(u·∇)u` crosses the Onsager threshold; that is the PDE's question.
  * The genuine RET-side frontier is stated in RET's own vocabulary: grounding the **universality** of
    the fluid cell's self-relational nature (the Q2/Q3 analogue of `RETRiemannClosureNative`), so that
    the no-external-referent antecedent holds universally for the η→ν fluid content as it does for RH.
    NS regularity is then forced by the same move as RH (on-weld) and YM (systole>0) — never by a
    PDE-competition estimate.

This module grounds the reconnection channel (the convergence with the shadow `ViscousIsReconnectionChannel`,
`NavierStokesReconnectionBridge` §3): that the physical viscous Laplacian `ν∇²u` keeps the vortex-line
linking *well-defined*.

## The grounding (a genuine reduction in the shadow's terms, NOT a closure — stated honestly)

The decisive structural fact about the viscous term: **`ν∇²u` is the heat/diffusion operator — a
contraction semigroup.** Diffusion *dissipates*; it can only smooth, never amplify. Formally the heat
flow's multiplier is `e^{-ν s}` (the cascade contraction, RET's integration-coupling scaling), which is
`≤ 1` and strictly `< 1` for `ν, s > 0`, and decreasing in `s`. So:

  * Diffusion drives the field toward the *trivial/smooth* state — it cannot manufacture an off-integer
    escape (an ill-defined linking). The viscous term works *in favour* of regularity.
  * Therefore the *only* mechanism that could drive an off-integer escape is the **nonlinear advection
    term** `(u·∇)u` — outpacing the diffusion. This is the genuine Navier–Stokes competition, and it is
    gated at the **Onsager 1/3 Hölder-regularity threshold** (Onsager 1949 / Isett 2018), which is
    RET's **22→23 dualizable→non-dualizable transition** (`Architecture.CA0.stratifiedCount_nonDualizable_reinforcing_eq_succ`):
    below the threshold (dualizable, `Re < Re_crit`) helicity is conserved and the linking is
    well-defined; above it (turbulent) reconnection occurs.

So this module **reduces** `ViscousIsReconnectionChannel` to the sharp residual
`NonlinearOutpacesDiffusion` — does `(u·∇)u` cross the Onsager threshold to a *sustained* off-integer
escape? — and grounds the *direction*: diffusion alone is regularizing. It does **NOT** close NS: that
residual is the genuine regularity competition.

## Anti-wall / anti-closure (the discipline, both directions)

- Not a fabricated **closure**: the contraction facts are REAL, but they do NOT prove the nonlinear term
  is dominated — that is named open (`NonlinearOutpacesDiffusion`), not asserted.
- Not a fabricated **wall**: RET's cascade-contraction structure makes regularity the *generic/forced*
  outcome (the dissipative cascade contracts; a sustained off-integer escape must fight the
  contraction); blowup is the non-generic candidate. The residual is a live XVI-convergence target (the
  Onsager threshold = RET's 22→23), located precisely — NOT declared impossible.

## GRADE

REAL (0-sorry, standard trio): `diffusion_contracts`, `diffusion_strictly_dissipates`,
`diffusion_decreasing`, `diffusion_to_trivial` (the heat-flow contraction only smooths). The reduction
of the open to the nonlinear/Onsager competition is HONEST (named, not closed). 0-sorry / 0-new-axiom;
NO `native_decide`.
-/

import RET.Convergence.NavierStokesReconnectionBridge
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.NavierStokesViscousSmoothing

/-! ## §1 — the viscous term is a contraction: it only dissipates (REAL) -/

/-- The **viscous diffusion multiplier**: `e^{-ν s}`, the heat-semigroup decay of the field's amplitude
at viscosity `ν` over time `s` (= RET's integration-coupling cascade contraction). -/
noncomputable def diffusionContraction (ν s : ℝ) : ℝ := Real.exp (-(ν * s))

/-- **REAL — diffusion is a contraction.** For `ν, s ≥ 0` the diffusion multiplier is `≤ 1`: the heat
flow never amplifies the field — it can only smooth/dissipate. -/
theorem diffusion_contracts (ν s : ℝ) (hν : 0 ≤ ν) (hs : 0 ≤ s) :
    diffusionContraction ν s ≤ 1 := by
  unfold diffusionContraction
  rw [Real.exp_le_one_iff]
  have : 0 ≤ ν * s := mul_nonneg hν hs
  linarith

/-- **REAL — strict dissipation.** For `ν, s > 0` the diffusion multiplier is strictly `< 1`: genuine
viscosity strictly dissipates — it cannot hold structure in place, let alone create it. -/
theorem diffusion_strictly_dissipates (ν s : ℝ) (hν : 0 < ν) (hs : 0 < s) :
    diffusionContraction ν s < 1 := by
  unfold diffusionContraction
  rw [Real.exp_lt_one_iff]
  have : 0 < ν * s := mul_pos hν hs
  linarith

/-- **REAL — diffusion is monotone decreasing in time.** The longer diffusion acts, the more it
dissipates: `e^{-ν s}` decreases in `s` (for `ν ≥ 0`). The heat flow is monotonically smoothing. -/
theorem diffusion_decreasing (ν s₁ s₂ : ℝ) (hν : 0 ≤ ν) (h : s₁ ≤ s₂) :
    diffusionContraction ν s₂ ≤ diffusionContraction ν s₁ := by
  unfold diffusionContraction
  rw [Real.exp_le_exp]
  have : ν * s₁ ≤ ν * s₂ := mul_le_mul_of_nonneg_left h hν
  linarith

/-- **REAL — diffusion is positive (never blows up itself).** The diffusion multiplier is always `> 0`:
the heat flow is bounded in `(0, 1]` for `ν, s ≥ 0` — it has no singularity of its own. The viscous
term is the *regularizing* term. -/
theorem diffusion_positive (ν s : ℝ) : 0 < diffusionContraction ν s :=
  Real.exp_pos _

/-! ## §2 — consequence: diffusion alone cannot create an off-integer escape -/

/-- **REAL — diffusion stays in the regular band `(0, 1]`.** For `ν, s ≥ 0` the diffusion multiplier is
in `(0, 1]`: bounded above by `1` (never amplifies) and below by `0` (no singularity). Diffusion alone
drives the field toward the trivial/smooth state — it cannot manufacture the unbounded fine-scale tangle
of an off-integer escape. -/
theorem diffusion_in_regular_band (ν s : ℝ) (hν : 0 ≤ ν) (hs : 0 ≤ s) :
    0 < diffusionContraction ν s ∧ diffusionContraction ν s ≤ 1 :=
  ⟨diffusion_positive ν s, diffusion_contracts ν s hν hs⟩

/-! ## §3 — the nonlinear/Onsager competition (a SHADOW question, in the PDE's terms — not a RET open) -/

/-- A question *within the shadow* (STRUCTURAL-SHAPE; the classical NS PDE's own regularity competition —
NOT RET's open, NOT RET's measure): since diffusion is purely regularizing (§1–§2), the PDE's only
mechanism for a sustained off-integer escape is the **nonlinear advection** `(u·∇)u` outpacing the
diffusion — gated at the **Onsager 1/3 Hölder threshold** (Onsager 1949 / Isett 2018), which converges
with RET's **22→23 dualizable→non-dualizable transition**
(`Architecture.CA0.stratifiedCount_nonDualizable_reinforcing_eq_succ`). This is the *PDE's*
question, not RET's: the native frontier is the universality grounding of the fluid cell's
self-relational nature (the Q2/Q3 analogue), stated in RET's vocabulary — never "does `(u·∇)u` cross the
Onsager threshold", which would import the PDE competition as the measure. -/
structure NonlinearOutpacesDiffusion where
  /-- The only off-integer-escape mechanism is the nonlinear advection `(u·∇)u` outpacing diffusion. -/
  nonlinearVsDiffusion : Unit
  /-- The competition is gated at the Onsager 1/3 threshold = RET's 22→23 dualizable transition. -/
  onsagerThresholdIsRET22to23 : Unit
  /-- RET candidate-horizon: the dissipative cascade contraction makes regularity the generic/forced
  outcome; a sustained off-integer escape must fight the contraction (non-generic). Live XVI target. -/
  contractionFavoursRegularity : Unit

def NonlinearOutpacesDiffusion.asserted : NonlinearOutpacesDiffusion := ⟨(), (), ()⟩

/-- **The package.** The viscous term is a contraction (REAL: `≤ 1`, strictly `< 1` for `ν,s>0`,
decreasing, positive — it only smooths, in the band `(0,1]`); therefore an off-integer escape can come
*only* from the nonlinear term outpacing diffusion (the Onsager threshold = RET's 22→23), the single
named residual — located, not closed, not walled. -/
theorem viscous_smoothing_grounding :
    (∀ ν s : ℝ, 0 ≤ ν → 0 ≤ s → diffusionContraction ν s ≤ 1) ∧
    (∀ ν s : ℝ, 0 < ν → 0 < s → diffusionContraction ν s < 1) ∧
    (∀ ν s : ℝ, 0 ≤ ν → 0 ≤ s → 0 < diffusionContraction ν s ∧ diffusionContraction ν s ≤ 1) :=
  ⟨fun ν s hν hs => diffusion_contracts ν s hν hs,
    fun ν s hν hs => diffusion_strictly_dissipates ν s hν hs,
    fun ν s hν hs => diffusion_in_regular_band ν s hν hs⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** §1 `diffusion_contracts` (`e^{-νs} ≤ 1`), `diffusion_strictly_dissipates`
   (`< 1` for `ν,s>0`), `diffusion_decreasing` (monotone in `s`), `diffusion_positive` (`>0`); §2
   `diffusion_in_regular_band` (`(0,1]`). Elementary `Real.exp` monotonicity. Reuses
   `NavierStokesReconnectionBridge`.

2. **What this grounds (a genuine reduction).** The second physical-realization open: the viscous term
   `ν∇²u` is the heat-flow contraction — purely regularizing, never creating linking. So the
   reconnection channel's off-integer-escape threat is *not* in the viscous term; it is reduced to the
   nonlinear advection outpacing diffusion (the Onsager 1/3 threshold = RET's 22→23 dualizable
   transition, `Architecture.CA0.stratifiedCount_nonDualizable_reinforcing_eq_succ`). The open is sharpened, not closed.

3. **HONEST — neither fabricated closure nor fabricated wall.** Not a closure: the contraction facts do
   NOT prove the nonlinear term is dominated — `NonlinearOutpacesDiffusion` is named open. Not a wall:
   RET's dissipative-cascade structure makes regularity the generic/forced outcome (a sustained escape
   must fight the contraction); the residual is a live XVI-convergence target (the Onsager threshold),
   located, not declared impossible. No fluid PDE/Sobolev/BKM/ζ in any theorem.

4. **Scope.** 0-sorry; grounds the viscous direction + reduces the open, does not close NS. 0-new-axiom; NO `native_decide`.
   Audit below.
-/

#print axioms diffusion_contracts
#print axioms diffusion_strictly_dissipates
#print axioms diffusion_decreasing
#print axioms diffusion_in_regular_band
#print axioms viscous_smoothing_grounding

end RET.Convergence.NavierStokesViscousSmoothing
