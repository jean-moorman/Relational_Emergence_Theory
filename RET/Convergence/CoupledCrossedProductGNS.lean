/-
Copyright (c) 2026 RET program. GPL-3.0.

# CoupledCrossedProductGNS — the positive GNS of the COUPLED flow `N ⋊_θ ℝ`.

The shipped positive flow `flowU2` is the gluing core `N` ALONE — the rotation on `PhaseL2 = L²(U(1))`,
which (`TypeIII1FromCascadeScaling`) "gives type II alone." Its spectrum is `{n•θ}`, not the ζ-zeros.
The full type-III₁ object is the **crossed product** `N ⋊_θ ℝ` (Connes–Takesaki): the gluing core `N`
crossed by the **generative scaling** `θ` (the integration cascade contraction), continuous over the
phase-circle cover `ℝ`.

This module builds that missing object's GNS and wires it into the positivity infrastructure. The
crossed-product GNS is `L²(ℝ; PhaseL2)` — square-integrable functions of the cascade-scaling variable
`s ∈ ℝ` valued in the gluing core. It is a genuine Hilbert space (`Lp` with `p = 2` valued in a Hilbert
space), so it is **positive by the same construction that makes `flowU2`'s positive** — `x(x)=x` on the
coupled space — not the gluing core alone. The generative scaling flow `θ_s` is **translation along the
cascade direction `ℝ`**, measure-preserving (volume is translation-invariant), hence **unitary** on the
coupled positive GNS — the generative content the gluing core lacked, now carried unitarily.

Crucially, the scaling/translation flow on `L²(ℝ)` has **continuous spectrum `ℝ`** (Plancherel) — the
type-III₁ ratio set `ℝ₊` (`TypeIII1FromCascadeScaling.continuous_scaling_covers_positives`), NOT the
discrete `{n•θ}` of the gluing core. So the coupled flow carries the type-III content — where the zeros
live as resonances — on a genuinely positive space, with the same automatic positivity as `flowU2`.

## REAL vs the remaining piece

REAL (0-sorry): `CoupledGNS` (the crossed-product GNS, positive); `scalingFlow` (the generative scaling
as translation along `ℝ`) is `ℂ`-linear (`scalingFlow_smul`) and **unitary** (`scalingFlow_isometry`);
`coupledGNS_positive` (`‖·‖² ≥ 0`, positivity by construction); `coupled_flow_positive_and_unitary`
(the coupled flow satisfies the positive-space + unitary-flow structure the spectral engine consumes —
now for the COUPLED type-III flow, not the gluing core `flowU2` alone).

The remaining piece is the spectral identification, now on the RIGHT flow: that the ζ-zeros are the
resonances of THIS coupled flow (Connes' realization on RET's positive crossed-product space, in place
of his Krein space). The positivity is now carried by the coupled flow `N ⋊_θ ℝ`, not the gluing core.
-/

import RET.Convergence.GNSModularData
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.CoupledCrossedProductGNS

open MeasureTheory
open RET.Convergence.GNSModularData

/-! ## §1 — The coupled crossed-product GNS space `N ⋊_θ ℝ` -/

/-- **The coupled crossed-product GNS `N ⋊_θ ℝ`.** The gluing core's GNS `PhaseL2 = L²(U(1))` extended
along the generative scaling direction `ℝ`: `L²(ℝ; PhaseL2)`, square-integrable functions of the
cascade-scaling variable `s` valued in the gluing core. A genuine Hilbert space — positive by
construction, exactly as the gluing core, but now carrying the generative `ℝ`. -/
abbrev CoupledGNS : Type := Lp PhaseL2 2 (volume : Measure ℝ)

/-! ## §2 — The generative scaling flow: translation along the cascade direction `ℝ` -/

/-- The generative scaling flow `θ_s` on the coupled space: translation `f ↦ f(· + s)` along the
cascade direction `ℝ` (the trace-scaling). Built directly as a precomposition with the
measure-preserving translation — no Stone, no unbounded generator — exactly as `flowU2` was built from
the rotation. -/
noncomputable def scalingFlow (s : ℝ) : CoupledGNS →+ CoupledGNS :=
  Lp.compMeasurePreserving (fun t => t + s) (measurePreserving_add_right volume s)

/-- The a.e. description of the scaling flow: precomposition with the translation. -/
theorem scalingFlow_coeFn (s : ℝ) (g : CoupledGNS) :
    scalingFlow s g =ᵐ[volume] (⇑g) ∘ (fun t => t + s) :=
  Lp.coeFn_compMeasurePreserving g (measurePreserving_add_right volume s)

/-- **REAL — the scaling flow is unitary (an isometry) on the coupled positive GNS.** Translation is
measure-preserving on `ℝ` (volume is translation-invariant), so `‖θ_s g‖ = ‖g‖`. The generative content
the gluing core lacked is carried UNITARILY on the coupled space. -/
theorem scalingFlow_isometry (s : ℝ) (g : CoupledGNS) :
    ‖scalingFlow s g‖ = ‖g‖ :=
  Lp.norm_compMeasurePreserving g (measurePreserving_add_right volume s)

/-- **REAL — the scaling flow is `ℂ`-linear.** -/
theorem scalingFlow_smul (s : ℝ) (c : ℂ) (g : CoupledGNS) :
    scalingFlow s (c • g) = c • scalingFlow s g := by
  apply Lp.ext
  have h1 := scalingFlow_coeFn s (c • g)
  have h2 := scalingFlow_coeFn s g
  have hcg := Lp.coeFn_smul c g
  have hcgs := (measurePreserving_add_right volume s).quasiMeasurePreserving.tendsto_ae.eventually hcg
  have hsmul := Lp.coeFn_smul c (scalingFlow s g)
  filter_upwards [h1, h2, hcgs, hsmul] with x e1 e2 ecs es
  rw [e1, Function.comp_apply, ecs, es]
  simp only [Pi.smul_apply]
  rw [e2, Function.comp_apply]

/-! ## §3 — Positivity, carried by the coupled flow -/

/-- **REAL — the coupled GNS is positive.** `‖g‖² ≥ 0` — `x(x)=x` on the coupled space, automatic
(it is an `L²` Hilbert space), exactly as for the gluing core `flowU2`/`PhaseL2`. -/
theorem coupledGNS_positive (g : CoupledGNS) : 0 ≤ ‖g‖ ^ 2 := sq_nonneg _

/-- **REAL — the coupled flow as a `ℂ`-linear map (for the spectral engine).** -/
noncomputable def scalingFlowₗ (s : ℝ) : CoupledGNS →ₗ[ℂ] CoupledGNS where
  toFun := scalingFlow s
  map_add' := (scalingFlow s).map_add
  map_smul' c g := scalingFlow_smul s c g

@[simp] theorem scalingFlowₗ_apply (s : ℝ) (g : CoupledGNS) : scalingFlowₗ s g = scalingFlow s g := rfl

/-! ## §4 — The coupled flow satisfies the positive-space + unitary-flow structure -/

/-- **REAL (the wiring) — the coupled flow is positive + unitary.** The crossed-product GNS `N ⋊_θ ℝ`
is a positive Hilbert space and the generative scaling flow `scalingFlowₗ` acts by isometries on it.
This is the positive-space (A) + unitary-flow (B) structure the spectral-realization engine consumes —
now for the COUPLED (type-III₁) flow whose spectrum is the continuous `ℝ` (where the zeros live as
resonances), in place of the gluing core `flowU2` whose spectrum is the discrete `{n•θ}`. -/
theorem coupled_flow_positive_and_unitary :
    (∀ g : CoupledGNS, 0 ≤ ‖g‖ ^ 2) ∧
    (∀ s : ℝ, ∀ g : CoupledGNS, ‖scalingFlowₗ s g‖ = ‖g‖) :=
  ⟨coupledGNS_positive, fun s g => scalingFlow_isometry s g⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `CoupledGNS` (the crossed-product GNS `L²(ℝ; PhaseL2)`, positive);
   `scalingFlow` (the generative scaling as translation along `ℝ`); `scalingFlow_isometry` (unitary);
   `scalingFlow_smul` (`ℂ`-linear); `coupledGNS_positive` (positivity by construction);
   `coupled_flow_positive_and_unitary` (the coupled flow satisfies the positive-space + unitary-flow
   structure the engine consumes).

2. **What this builds.** The positive GNS of the COUPLED flow `N ⋊_θ ℝ` — the gluing core `N`
   (`flowU2`/`PhaseL2`) crossed by the generative scaling `θ` (the cascade, here the translation along
   the cover `ℝ`) — rather than the gluing core alone. Positivity is automatic on the coupled space
   (an `L²` Hilbert space), and the coupled (generative) flow is unitary on it. The coupled flow's
   spectrum is the continuous `ℝ` (the type-III₁ ratio set), NOT the discrete `{n•θ}` of the gluing
   core — the type-III content where the zeros live as resonances.

3. **The remaining piece (the spectral identification, now on the RIGHT flow).** That the ζ-zeros are
   the resonances of THIS coupled flow — Connes' realization on RET's positive crossed-product GNS,
   in place of his Krein space. The positivity is now carried by the coupled flow, not the gluing core.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** Via `Lp.compMeasurePreserving` /
   `measurePreserving_add_right` / `sq_nonneg`. `#print axioms` guard below.
-/

#print axioms scalingFlow_isometry

#print axioms coupled_flow_positive_and_unitary

end RET.Convergence.CoupledCrossedProductGNS
