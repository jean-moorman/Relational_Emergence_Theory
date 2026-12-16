/-
Copyright (c) 2026 RET program. GPL-3.0.

# ScaleBridgeFormForced

The SCALE-BRIDGE magnitude map's EXPONENTIAL FORM is forced, not posited.

## Correction this module makes (2026-06-06)

`ScaleBridgeMagnitudeMap.physMagnitude := fun A c => A * Real.exp (-c)` POSITED the
exponential shape; its `magnitude_ratio_eq_exp_diff` then proves only that `A` cancels in a
ratio — a tautology of the assumed form, not a derivation of it. This module removes the
posit: the exponential is the UNIQUE continuous solution of the one-parameter group law that
the already-shipped trace-scaling `TypeIII1FromCascadeScaling.traceScale` satisfies
(`traceScale_add`). The form comes from RET's own generation operator, not from a convenient
choice.

## The mechanism (RET-native)

Systoles ADD under cascade composition (the total smallness exponent is the sum
`c₀ + c₁ + c₂`, `SystoleCascade*`); physical magnitudes MULTIPLY. A map carrying the additive
composition to the multiplicative one is a one-parameter group `θ(s+t) = θ(s)·θ(t)` — exactly
`traceScale_add`. By Cauchy rigidity (a continuous additive `ℝ → ℝ` is linear, Mathlib's
`map_real_smul`), every continuous positive one-parameter group is `θ(s) = e^{λs}`. So the
exponential is forced by the group law; the rate is recovered as `λ = log θ(1)` (`= λ₀ = 2logφ`
for the cascade `traceScale`), not chosen.

## REAL vs RESIDUAL — honest scope (no inflation, both directions)

REAL (0-sorry): `oneParamGroup_continuous_pos_is_exp` (the Cauchy rigidity — the exponential
FORM is forced for ANY continuous positive one-parameter group); `traceScale_props` +
`exponential_form_is_forced` (the shipped cascade scaling satisfies the hypotheses, so its
exponential form is the group-law's forced solution with rate `log θ(1) = λ₀`). This is the
honest replacement for the posited exponential in `ScaleBridgeMagnitudeMap`.

RESIDUAL — NOT closed, and this is where the real gap is (named, not fabricated):
 (a) **Identification.** That the physical magnitude map IS this trace-scaling flow is a
     CANDIDATE link, not proven here. The form is forced *given* the identification; the
     identification itself is the open semantic step.
 (b) **Normalization.** The overall constant `A` (= `θ` at the basepoint) is still one free
     real here. On native depth, `G d := rungDepth · d` (the presentation change read on depth)
     is an instance of `ScaleBridgeNormalizationForced`'s uniqueness, with fixed depth `0`, scale `1`
     (`TheNormalizationIsTheCrossingsFixedPoint.the_depth_contraction_is_an_instance`).
 (c) **The closure map `G`.** `contracted-micro = generated-macro` from the cascade
     contraction + the de Sitter horizon law `N = 12π/Λ`
     (`CosmologicalConstantCategoryDissolution.single_content_forced`) is NOT built here, and
     will not be fitted to a target magnitude. It establishes one thing: the map's exponential *shape* is derived,
not assumed.
-/

import RET.Convergence.TypeIII1FromCascadeScaling
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.ScaleBridgeFormForced

open RET.Convergence.TypeIII1FromCascadeScaling

/-! ## §1 — Cauchy rigidity: a continuous positive one-parameter group is exponential -/

/-- **REAL — the exponential FORM is forced (not posited).** Any `θ : ℝ → ℝ` that is positive
(`hpos`), satisfies the one-parameter group law `θ(s+t) = θ(s)·θ(t)` (`hgrp`), and is
continuous (`hcont`) is necessarily `θ(s) = e^{λ s}` with `λ = log θ(1)`. Proof: `g = log ∘ θ`
is continuous and additive, hence (Mathlib `map_real_smul`, Cauchy) linear `g(s) = s·g(1)`;
exponentiate. This is the rigidity that turns "I chose `A·e^{−c}`" into "the group law admits
only the exponential". -/
theorem oneParamGroup_continuous_pos_is_exp
    (θ : ℝ → ℝ) (hpos : ∀ s, 0 < θ s)
    (hgrp : ∀ s t, θ (s + t) = θ s * θ t) (hcont : Continuous θ) :
    ∀ s, θ s = Real.exp (Real.log (θ 1) * s) := by
  have hne : ∀ x, θ x ≠ 0 := fun x => (hpos x).ne'
  -- g = log ∘ θ is additive and continuous
  have hadd : ∀ a b, Real.log (θ (a + b)) = Real.log (θ a) + Real.log (θ b) := by
    intro a b; rw [hgrp a b, Real.log_mul (hne a) (hne b)]
  have hcontg : Continuous (fun s => Real.log (θ s)) := hcont.log hne
  -- package g as an additive hom and apply Cauchy rigidity
  let g : ℝ →+ ℝ := AddMonoidHom.mk' (fun s => Real.log (θ s)) hadd
  have hlin : ∀ s : ℝ, Real.log (θ s) = s * Real.log (θ 1) := by
    intro s
    have h := map_real_smul g hcontg s (1 : ℝ)
    simpa [g, smul_eq_mul] using h
  intro s
  calc θ s = Real.exp (Real.log (θ s)) := (Real.exp_log (hpos s)).symm
    _ = Real.exp (Real.log (θ 1) * s) := by rw [hlin s, mul_comm]

/-! ## §2 — The shipped cascade trace-scaling satisfies the hypotheses -/

/-- The shipped cascade scaling is positive, a one-parameter group, and continuous. -/
theorem traceScale_props (lam0 : ℝ) :
    (∀ s, 0 < traceScale lam0 s) ∧
    (∀ s t, traceScale lam0 (s + t) = traceScale lam0 s * traceScale lam0 t) ∧
    Continuous (traceScale lam0) := by
  refine ⟨fun s => ?_, traceScale_add lam0, ?_⟩
  · unfold traceScale; positivity
  · unfold traceScale; fun_prop

/-- The rate read off the group is exactly `λ₀` (`= 2logφ` for the cascade). -/
theorem traceScale_rate (lam0 : ℝ) : Real.log (traceScale lam0 1) = lam0 := by
  unfold traceScale; rw [Real.log_exp]; ring

/-- **REAL (assembled) — the cascade scaling's exponential form is the group law's forced
solution, NOT its definition.** Applying the §1 rigidity to the *hypotheses* (positivity,
group law `traceScale_add`, continuity) recovers `traceScale lam0 s = e^{λ₀ s}` with the rate
`λ₀ = log(traceScale lam0 1)`. The exponential is derived from RET's generation operator
(the trace-scaling flow), not posited as a magnitude-map shape. -/
theorem exponential_form_is_forced (lam0 : ℝ) :
    ∀ s, traceScale lam0 s = Real.exp (Real.log (traceScale lam0 1) * s) :=
  oneParamGroup_continuous_pos_is_exp (traceScale lam0)
    (traceScale_props lam0).1 (traceScale_props lam0).2.1 (traceScale_props lam0).2.2

/-- The forced form with the rate named: `traceScale lam0 s = e^{λ₀ s}`. -/
theorem exponential_form_rate_lam0 (lam0 : ℝ) :
    ∀ s, traceScale lam0 s = Real.exp (lam0 * s) := by
  intro s
  rw [exponential_form_is_forced lam0 s, traceScale_rate lam0]

/-! ## R-α verification

1. **REAL (0-sorry).** `oneParamGroup_continuous_pos_is_exp` — the Cauchy rigidity (continuous
   positive one-parameter group ⟹ exponential), via Mathlib `map_real_smul` (continuous
   additive `ℝ→ℝ` is linear). `traceScale_props` / `traceScale_rate` / `exponential_form_is_forced`
   — the shipped cascade scaling satisfies the hypotheses, so its exponential form is the
   group-law solution with rate `λ₀`, derived (not its definition restated).

2. **What this corrects.** `ScaleBridgeMagnitudeMap` posited `physMagnitude := A·e^{−c}` and
   proved a ratio tautology. Here the exponential shape is *forced* by the one-parameter group
   law that the trace-scaling (the generation operator, `TypeIII1FromCascadeScaling`) already
   satisfies. The shape is no longer a choice.

3. **RESIDUAL (named, not fabricated).** (a) the identification "physical magnitude map = this
   trace-scaling flow" is a candidate, not proven; (b) the normalization `A` is still one free
   real; (c) the closure map `G` (cascade contraction + horizon law `N = 12π/Λ`) is NOT built
   and will NOT be fitted.

4. **0-sorry / 0-new-axiom**: `map_real_smul`, `Real.log`/`exp` lemmas, `positivity`,
   `fun_prop`; no `native_decide`; audit below.
-/

#print axioms oneParamGroup_continuous_pos_is_exp
#print axioms exponential_form_is_forced

end RET.Convergence.ScaleBridgeFormForced
