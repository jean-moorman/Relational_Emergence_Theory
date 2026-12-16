/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCrossingRescalesTheFlowAndFixesOnlyItsEnd — the presentation change carries each channel weight
  of the coupling flow to the weight at `rungDepth` times the scale, so crossing a boundary reads the flow
  at the rescaled scale; that rescaling contracts, its one fixed scale is `0`, where the flow is `0`; and
  on the non-negative scales the flow is unchanged by a crossing only there

## §1 — the crossing acts on the flow by rescaling its scale

`F (eulerFactor c s) = eulerFactor c (rungDepth · s)` (`the_crossing_rescales_a_channel`, from
`TheClosuresRadialExtentCrossesThroughTheMediator.F_eq_rpow` and
`ScalingCascadePrimeConvergence.eulerFactor_eq_transfer`). So the flow with every channel weight crossed
is the flow at the rescaled scale (`the_crossed_flow_is_the_rescaled_flow`, with
`CouplingNonvanishingFromCascadeCap.couplingFlow_eq_cascade_product`).

## §2 — the self-consistent scale

`crossScale s := rungDepth · s` contracts with constant `rungDepth < 1` (`crossScale_contracts`); its fixed
scale is exactly `0` (`crossScale_fixed_iff`), unique by
`IRCTerminationSelfConsistency.self_consistent_scale_unique` (`the_self_consistent_scale_is_unique`);
and the flow there is `0` (`CouplingRunning.couplingFlow_zero`).

## §3 — invariance of the flow

For `s ≥ 0`, `couplingFlow (rungDepth · s) = couplingFlow s` exactly when `s = 0`
(`the_flow_is_invariant_only_at_its_end`, from `CouplingRunning.couplingFlow_strictMonoOn` and
`UnisonScaleFlow.couplingFlow_pos`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheClosuresRadialExtentCrossesThroughTheMediator
import RET.Convergence.IRCTerminationSelfConsistency
import RET.Foundations.GroundedRoutes.Correspondences.CouplingNonvanishingFromCascadeCap
import RET.Foundations.GroundedRoutes.Correspondences.CouplingRunning

namespace RET.Convergence.TheCrossingRescalesTheFlowAndFixesOnlyItsEnd

open RET.Convergence.TheClosuresRadialExtentCrossesThroughTheMediator (F F_eq_rpow)
open RET.Convergence.ScalingCascadePrimeConvergence (eulerFactor eulerFactor_eq_transfer)
open RET.Convergence.TheHalvingTowersReadTheHalfTurnAndTheRung (rungDepth rungDepth_pos)
open RET.Foundations.GroundedRoutes.Correspondences.CouplingNonvanishingFromCascadeCap
  (cascadeLength couplingFlow_eq_cascade_product)
open RET.Foundations.GroundedRoutes.Correspondences.UnisonScaleFlow (couplingFlow couplingFlow_pos)
open RET.Foundations.GroundedRoutes.Correspondences.CouplingRunning
  (couplingFlow_zero couplingFlow_strictMonoOn)

theorem rungDepth_lt_one : rungDepth < 1 :=
  RET.Convergence.TheHalvingTowersAreProductsAndPinTheDigits.rungDepth_digits.2.trans (by norm_num)

/-! ## §1 — the crossing acts on the flow by rescaling its scale -/

/-- **F — THE CROSSING RESCALES A CHANNEL**: the presentation change carries a channel's weight at scale
`s` to its weight at `rungDepth · s`. -/
theorem the_crossing_rescales_a_channel (c s : ℝ) :
    F (eulerFactor c s) = eulerFactor c (rungDepth * s) := by
  rw [F_eq_rpow (by rw [eulerFactor_eq_transfer]; exact Real.exp_pos _), eulerFactor_eq_transfer,
    eulerFactor_eq_transfer, ← Real.exp_mul]
  congr 1
  ring

/-- **F — the flow with every channel weight crossed is the flow at the rescaled scale.** -/
theorem the_crossed_flow_is_the_rescaled_flow (s : ℝ) :
    ∏ i : Fin 4, (1 - F (eulerFactor (cascadeLength i) s)) = couplingFlow (rungDepth * s) := by
  rw [couplingFlow_eq_cascade_product]
  exact Finset.prod_congr rfl fun i _ => by rw [the_crossing_rescales_a_channel]

/-! ## §2 — the self-consistent scale -/

/-- The crossing, on scales. -/
noncomputable def crossScale (s : ℝ) : ℝ := rungDepth * s

/-- **F — it contracts.** -/
theorem crossScale_contracts (x y : ℝ) :
    |crossScale x - crossScale y| ≤ rungDepth * |x - y| := by
  unfold crossScale
  rw [← mul_sub, abs_mul, abs_of_pos rungDepth_pos]

/-- **F — its fixed scale is exactly `0`.** -/
theorem crossScale_fixed_iff (s : ℝ) : crossScale s = s ↔ s = 0 := by
  unfold crossScale
  constructor
  · intro h
    have : (rungDepth - 1) * s = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 (by linarith [rungDepth_lt_one])
    · exact h1
  · rintro rfl; ring

/-- **F — THE SELF-CONSISTENT SCALE IS UNIQUE, AND IT IS `0`, WHERE THE FLOW IS `0`.** -/
theorem the_self_consistent_scale_is_unique :
    (∀ s₁ s₂ : ℝ, s₁ = crossScale s₁ → s₂ = crossScale s₂ → s₁ = s₂) ∧
    crossScale 0 = 0 ∧ couplingFlow 0 = 0 :=
  ⟨fun _ _ h1 h2 => RET.Convergence.IRCTerminationSelfConsistency.self_consistent_scale_unique
    rungDepth_lt_one crossScale_contracts h1 h2,
   (crossScale_fixed_iff 0).mpr rfl, couplingFlow_zero⟩

/-! ## §3 — invariance of the flow -/

/-- **F — ON THE NON-NEGATIVE SCALES THE FLOW IS UNCHANGED BY A CROSSING ONLY AT `0`.** -/
theorem the_flow_is_invariant_only_at_its_end {s : ℝ} (hs : 0 ≤ s) :
    couplingFlow (rungDepth * s) = couplingFlow s ↔ s = 0 := by
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < s := lt_of_le_of_ne hs (Ne.symm hne)
    have hlt : rungDepth * s < s := by nlinarith [rungDepth_lt_one]
    have hrpos : 0 < rungDepth * s := mul_pos rungDepth_pos hpos
    exact absurd h (ne_of_lt (couplingFlow_strictMonoOn hrpos hpos hlt))
  · rintro rfl; simp

/-! ## §4 — capstone -/

/-- **F (capstone) — the crossing rescales the flow and fixes only its end.**
(i) The presentation change carries each channel weight at scale `s` to its weight at `rungDepth · s`,
so the crossed flow is the flow at the rescaled scale.
(ii) The rescaling contracts; its fixed scale is exactly `0`, unique, and the flow there is `0`.
(iii) On the non-negative scales the flow is unchanged by a crossing only at `0`. -/
theorem the_crossing_rescales_the_flow_and_fixes_only_its_end :
    (∀ c s : ℝ, F (eulerFactor c s) = eulerFactor c (rungDepth * s)) ∧
    (∀ s : ℝ, ∏ i : Fin 4, (1 - F (eulerFactor (cascadeLength i) s)) = couplingFlow (rungDepth * s)) ∧
    (∀ x y : ℝ, |crossScale x - crossScale y| ≤ rungDepth * |x - y|) ∧
    (∀ s : ℝ, crossScale s = s ↔ s = 0) ∧
    couplingFlow 0 = 0 ∧
    (∀ s : ℝ, 0 ≤ s → (couplingFlow (rungDepth * s) = couplingFlow s ↔ s = 0)) :=
  ⟨the_crossing_rescales_a_channel, the_crossed_flow_is_the_rescaled_flow, crossScale_contracts,
   crossScale_fixed_iff, couplingFlow_zero, fun _ hs => the_flow_is_invariant_only_at_its_end hs⟩

#print axioms the_crossing_rescales_a_channel
#print axioms the_crossed_flow_is_the_rescaled_flow
#print axioms the_self_consistent_scale_is_unique
#print axioms the_flow_is_invariant_only_at_its_end
#print axioms the_crossing_rescales_the_flow_and_fixes_only_its_end

end RET.Convergence.TheCrossingRescalesTheFlowAndFixesOnlyItsEnd
