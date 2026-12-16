/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheTwoPresentationsExchangeAtTheirMediator — no positive, multiplicative, directed map carrying
  `eNative` to `φ²` is an involution; the pair exchange of `{eNative, φ²}` is an involution swapping them,
  fixed exactly at their mediator, of depth `(1 + rungDepth) / 2`; on the additive scale the affine,
  directed map swapping the scales `1` and `rungDepth` is forced to be `s ↦ (1 + rungDepth) − s`, an
  involution fixed exactly at `(1 + rungDepth) / 2`, the mediator's depth; and the flow there is a
  smallness strictly between its values at `rungDepth` and at `1`

## §1 — no power map swaps the presentations

A presentation change `G` has depth `depth (G x) = depth x · depth (G eNative)`
(`TheBedrockAndTheReturnPresentOneClosure.depth_of_the_presentation_change`), and `depth (G eNative)` is
`± rungDepth` (`TheBedrockAndTheReturnPresentOneClosure.stretch_iff_pair`), so `G (G eNative)` has depth
`rungDepth² ≠ 1`, and it is not `eNative` (`no_presentation_change_is_an_involution`).

## §2 — the pair exchange

`presExchange x := (eNative · φ²) / x` (`MutualForcingNoSelfMediation.pairExchange`) swaps `eNative` and
`φ²` (`presExchange_swaps`) and is an involution on the nonzero scales (`presExchange_involutive`). On the
positive scales it fixes exactly the mediator `√(eNative · φ²)` (`presExchange_fixed_iff`, from
`pairExchange_fixed_iff`), whose depth is `(1 + rungDepth) / 2` (`the_mediators_depth`).

## §3 — the exchange on the additive scale

An affine, directed map of the scale line swapping `1` and `rungDepth` is `scaleExchange s :=
(1 + rungDepth) − s` (`the_scale_exchange_is_forced`, through
`TheCircleForcesTheWindingReading.directed_additive_is_linear`); it is an involution
(`scaleExchange_involutive`) fixed exactly at `(1 + rungDepth) / 2` (`scaleExchange_fixed_iff`), the
mediator's depth (`the_two_welds_agree`). The flow there, `weldFlow := couplingFlow ((1 + rungDepth) / 2)`,
lies strictly between `couplingFlow rungDepth` and `couplingFlow 1`, and in `(0, 1)` (`weldFlow_bounds`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheBedrockAndTheReturnPresentOneClosure
import RET.Convergence.MutualForcingNoSelfMediation
import RET.Convergence.TheCrossingRescalesTheFlowAndFixesOnlyItsEnd

namespace RET.Convergence.TheTwoPresentationsExchangeAtTheirMediator

open RET.Convergence.EIsTheScaleOfUnitDepth
  (depth depth_mul depth_injective depth_eNative eNative eNative_pos depth_phi_sq_is_the_rung_depth)
open RET.Convergence.TheHalvingTowersReadTheHalfTurnAndTheRung (rungDepth rungDepth_pos)
open RET.Convergence.TheClosuresRadialExtentCrossesThroughTheMediator (F F_eNative depth_F)
open RET.Convergence.TheBedrockAndTheReturnPresentOneClosure
  (IsPresentationChange depth_of_the_presentation_change stretch_iff_pair)
open RET.Convergence.TheDepthReadsAReadingAsCoordinateTimesRate (depth_inv)
open RET.Convergence.MutualForcingNoSelfMediation (pairExchange pairExchange_fixed_iff)
open RET.Convergence.TheCircleForcesTheWindingReading (directed_additive_is_linear)
open RET.Convergence.TheCrossingRescalesTheFlowAndFixesOnlyItsEnd (rungDepth_lt_one)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (phi)
open RET.Foundations.GroundedRoutes.Correspondences.UnisonScaleFlow
  (couplingFlow couplingFlow_pos couplingFlow_lt_one)
open RET.Foundations.GroundedRoutes.Correspondences.CouplingRunning (couplingFlow_strictMonoOn)

theorem phi_sq_pos : 0 < phi ^ 2 := by
  have := RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.one_lt_phi
  positivity

/-! ## §1 — no power map swaps the presentations -/

/-- **F — NO PRESENTATION CHANGE IS AN INVOLUTION**: applied twice, it does not return `eNative`. -/
theorem no_presentation_change_is_an_involution {G : ℝ → ℝ} (hG : IsPresentationChange G) :
    G (G eNative) ≠ eNative := by
  intro h
  have hGe := hG.positive _ eNative_pos
  have hd := congrArg depth h
  rw [depth_of_the_presentation_change hG hGe, depth_eNative] at hd
  have hr : depth (phi ^ 2) = rungDepth := depth_phi_sq_is_the_rung_depth.1
  have hc : depth (G eNative) = rungDepth ∨ depth (G eNative) = -rungDepth := by
    rcases stretch_iff_pair.mp hG.carries_the_closure with hc | hc
    · left; rw [hc, hr]
    · right; rw [hc, depth_inv phi_sq_pos, hr]
  rcases hc with hc | hc <;> rw [hc] at hd <;> nlinarith [rungDepth_pos, rungDepth_lt_one]

/-! ## §2 — the pair exchange -/

/-- The **presentation exchange**: the pair exchange of `{eNative, φ²}`. -/
noncomputable def presExchange (x : ℝ) : ℝ := pairExchange (eNative * phi ^ 2) x

/-- **F — it swaps the two presentations.** -/
theorem presExchange_swaps : presExchange eNative = phi ^ 2 ∧ presExchange (phi ^ 2) = eNative := by
  unfold presExchange pairExchange
  have h1 : eNative ≠ 0 := eNative_pos.ne'
  have h2 : phi ^ 2 ≠ 0 := phi_sq_pos.ne'
  have h3 : phi ≠ 0 := fun h => h2 (by rw [h]; ring)
  constructor <;> field_simp

/-- **F — it is an involution on the nonzero scales.** -/
theorem presExchange_involutive {x : ℝ} (hx : x ≠ 0) : presExchange (presExchange x) = x := by
  unfold presExchange pairExchange
  have hP : eNative * phi ^ 2 ≠ 0 := (mul_pos eNative_pos phi_sq_pos).ne'
  have he : eNative ≠ 0 := eNative_pos.ne'
  have h3 : phi ≠ 0 := fun h => hP (by rw [h]; ring)
  field_simp

/-- The **mediator** of the two presentations. -/
noncomputable def mediator : ℝ := Real.sqrt (eNative * phi ^ 2)

theorem mediator_pos : 0 < mediator := Real.sqrt_pos.mpr (mul_pos eNative_pos phi_sq_pos)

/-- **F — ON THE POSITIVE SCALES THE EXCHANGE FIXES EXACTLY THE MEDIATOR.** -/
theorem presExchange_fixed_iff {x : ℝ} (hx : 0 < x) : presExchange x = x ↔ x = mediator := by
  unfold presExchange
  rw [pairExchange_fixed_iff hx.ne']
  constructor
  · intro h
    unfold mediator
    rw [← h, Real.sqrt_sq hx.le]
  · rintro rfl
    unfold mediator
    exact Real.sq_sqrt (mul_pos eNative_pos phi_sq_pos).le

/-- **F — THE MEDIATOR'S DEPTH IS `(1 + rungDepth) / 2`.** -/
theorem the_mediators_depth : depth mediator = (1 + rungDepth) / 2 := by
  have hm := mediator_pos
  have h := depth_mul hm hm
  have hsq : mediator * mediator = eNative * phi ^ 2 :=
    Real.mul_self_sqrt (mul_pos eNative_pos phi_sq_pos).le
  rw [hsq, depth_mul eNative_pos phi_sq_pos, depth_eNative, depth_phi_sq_is_the_rung_depth.1] at h
  linarith

/-! ## §3 — the exchange on the additive scale -/

/-- The **scale exchange**: `s ↦ (1 + rungDepth) − s`. -/
noncomputable def scaleExchange (s : ℝ) : ℝ := 1 + rungDepth - s

/-- **F — THE SCALE EXCHANGE IS FORCED**: an affine, directed map of the scale line swapping `1` and
`rungDepth` is `scaleExchange`. -/
theorem the_scale_exchange_is_forced (f : ℝ → ℝ) (haff : ∀ x y, f (x + y) + f 0 = f x + f y)
    (hdir : Monotone f ∨ Antitone f) (h1 : f 1 = rungDepth) (hr : f rungDepth = 1) :
    ∀ s, f s = scaleExchange s := by
  let g : ℝ →+ ℝ :=
    { toFun := fun x => f x - f 0
      map_zero' := sub_self _
      map_add' := fun x y => by
        show f (x + y) - f 0 = (f x - f 0) + (f y - f 0)
        linarith [haff x y] }
  have hg : Monotone g ∨ Antitone g := by
    rcases hdir with hm | ha
    · exact Or.inl fun a b hab => by simp only [g, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; linarith [hm hab]
    · exact Or.inr fun a b hab => by simp only [g, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; linarith [ha hab]
  have hlin : ∀ x, f x - f 0 = x * (f 1 - f 0) := fun x => directed_additive_is_linear g hg x
  have hrr := hlin rungDepth
  rw [h1, hr] at hrr
  have hne : rungDepth - 1 ≠ 0 := by linarith [rungDepth_lt_one]
  have hslope : rungDepth - f 0 = -1 := by
    have : (rungDepth - 1) * (rungDepth - f 0 + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hne
    · linarith
  intro s
  have := hlin s
  rw [h1, hslope] at this
  unfold scaleExchange
  linarith

/-- **F — it is an involution swapping `1` and `rungDepth`.** -/
theorem scaleExchange_involutive (s : ℝ) :
    scaleExchange (scaleExchange s) = s ∧ scaleExchange 1 = rungDepth ∧ scaleExchange rungDepth = 1 := by
  unfold scaleExchange; refine ⟨by ring, by ring, by ring⟩

/-- **F — it fixes exactly `(1 + rungDepth) / 2`.** -/
theorem scaleExchange_fixed_iff (s : ℝ) : scaleExchange s = s ↔ s = (1 + rungDepth) / 2 := by
  unfold scaleExchange; constructor <;> intro h <;> linarith

/-- **F — THE TWO WELDS AGREE**: the scale exchange's fixed scale is the mediator's depth. -/
theorem the_two_welds_agree : scaleExchange (depth mediator) = depth mediator := by
  rw [scaleExchange_fixed_iff, the_mediators_depth]

/-- The **flow at the weld** of the scale exchange. -/
noncomputable def weldFlow : ℝ := couplingFlow ((1 + rungDepth) / 2)

/-- **F — the flow at the weld lies strictly between its values at `rungDepth` and at `1`, in `(0, 1)`.** -/
theorem weldFlow_bounds :
    couplingFlow rungDepth < weldFlow ∧ weldFlow < couplingFlow 1 ∧ 0 < weldFlow ∧ weldFlow < 1 := by
  have hr := rungDepth_pos
  have hr1 := rungDepth_lt_one
  have hw : 0 < (1 + rungDepth) / 2 := by linarith
  refine ⟨couplingFlow_strictMonoOn hr hw (by linarith),
    couplingFlow_strictMonoOn hw (by norm_num : (0 : ℝ) < 1) (by linarith),
    couplingFlow_pos hw, couplingFlow_lt_one hw⟩

/-! ## §4 — capstone -/

/-- **F (capstone) — the two presentations exchange at their mediator.**
(i) No positive, multiplicative, directed map carrying `eNative` to `φ²` is an involution.
(ii) The pair exchange of `{eNative, φ²}` swaps them, is an involution, and on the positive scales fixes
exactly their mediator, of depth `(1 + rungDepth) / 2`.
(iii) On the additive scale the affine, directed map swapping `1` and `rungDepth` is forced to be
`s ↦ (1 + rungDepth) − s`, an involution fixed exactly at `(1 + rungDepth) / 2`, the mediator's depth; the
flow there lies strictly between its values at `rungDepth` and `1`. -/
theorem the_two_presentations_exchange_at_their_mediator :
    (∀ G : ℝ → ℝ, IsPresentationChange G → G (G eNative) ≠ eNative) ∧
    (presExchange eNative = phi ^ 2 ∧ presExchange (phi ^ 2) = eNative) ∧
    (∀ x : ℝ, x ≠ 0 → presExchange (presExchange x) = x) ∧
    (∀ x : ℝ, 0 < x → (presExchange x = x ↔ x = mediator)) ∧
    depth mediator = (1 + rungDepth) / 2 ∧
    (∀ f : ℝ → ℝ, (∀ x y, f (x + y) + f 0 = f x + f y) → (Monotone f ∨ Antitone f) →
      f 1 = rungDepth → f rungDepth = 1 → ∀ s, f s = scaleExchange s) ∧
    (∀ s : ℝ, scaleExchange s = s ↔ s = (1 + rungDepth) / 2) ∧
    scaleExchange (depth mediator) = depth mediator ∧
    (couplingFlow rungDepth < weldFlow ∧ weldFlow < couplingFlow 1 ∧ 0 < weldFlow ∧ weldFlow < 1) :=
  ⟨fun _ hG => no_presentation_change_is_an_involution hG, presExchange_swaps,
   fun _ hx => presExchange_involutive hx, fun _ hx => presExchange_fixed_iff hx, the_mediators_depth,
   the_scale_exchange_is_forced, scaleExchange_fixed_iff, the_two_welds_agree, weldFlow_bounds⟩

#print axioms no_presentation_change_is_an_involution
#print axioms presExchange_fixed_iff
#print axioms the_mediators_depth
#print axioms the_scale_exchange_is_forced
#print axioms the_two_welds_agree
#print axioms weldFlow_bounds
#print axioms the_two_presentations_exchange_at_their_mediator

end RET.Convergence.TheTwoPresentationsExchangeAtTheirMediator
