/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCouplingIsTheClosureCoherentAcrossTheBoundary — one content held in the bedrock and the return
  presentations at once has one closure count in both, the crossing `F` carrying the bedrock view onto the
  return view; the exchange of the arrow's ends on that count acts on both views at once, intertwined by
  `F`, and fixes one bridge point, `eNative ^ ½` in the bedrock view and `φ` in the return view; the
  coupling read in each view at its own closure count is coherent across the crossing (given the return
  view's reading, the coherent bedrock reading is unique; both views read at any common multiple `λ` of
  their closure counts are coherent, with bridge value `couplingFlow (λ / 2)`), and at the bridge both
  views read it at their closure counts as `couplingFlow ½ ∈ (0.0138, 0.0140)`. In detail: the coupling
  flow's coordinate is the rung ruler;
  the flow at the fixed point of an exchange of the arrow's ends on that ruler is `∏ (1 − r⁻¹)` over the
  four levels' radii, in `(0.0138, 0.0140)`; the bedrock view's bridge point sits at `1 / (2 · rungDepth)`
  on the return count, where the flow — the mixed reading, the bedrock point read on the return view's
  count, not coherent across the crossing — lies in `(0.0151, 0.0168)`; the placed channels all complete a whole number of closed returns exactly at the
  integer coordinates, `1` the least positive, and `1 / rungDepth` is not one; the mediator of the two
  presentations lies between their sink ends; the leg reversal and the crossing fix only `0`

## §1 — the flow's coordinate is the rung ruler

The base factor of the coupling flow at `s` is `1 − (scaleAddress s)⁻¹`
(`TheBaseChannelReadsTheRadialRuler.base_factor_reads_the_ruler`), and `scaleAddress s` has native depth
`s · rungDepth` (`TheDepthReadsAReadingAsCoordinateTimesRate.the_depth_of_the_radial_ruler`)
(`the_flow_reads_the_rung_ruler`). Each placed channel
(`EachLiftedChannelRunsThroughItsViewsTwoDrives.placedFlow`) has weight `(R^n)^{−s}` at `s`, with `R^n` the
shadow radius of its return closed once per drive; the weights are `1` at `s = 0`, where the flow is `0`,
and `(R^n)⁻¹` at `s = 1` (`the_weights_at_zero_and_one`). Every placed channel's weight is an integer power
of `(R^n)⁻¹` exactly when `s` is an integer (`every_channel_closes_exactly_at_the_integers`); the least
positive one is `1`, and the bedrock's coordinate `1 / rungDepth` (`scaleAddress (1 / rungDepth) = eNative`)
is not an integer (`the_bedrock_coordinate_is_not_a_closure`).

## §2 — the return presentation: closure ends `0` and `1`

For an exchange `e` of the arrow's ends on the ruler (`TheEndsExchangeIsForcedOnTheRuler.RulerEndsExchange`),
`e s = 1 − s`, `scaleAddress (e s) · scaleAddress s = scaleAddress 1`, and `e s = s` exactly when `s = ½`,
the rung's bridge cell, where the ruler reads `φ` (`the_return_exchange_fixes_the_bridge`). At every fixed
point `s` of `e`, `couplingFlow s = ∏ (1 − r⁻¹)` and `0.0138 < couplingFlow s < 0.0140`
(`the_flow_at_the_return_fixed_point`).

## §3 — the bedrock presentation: closure ends `0` and `1 / rungDepth`

On the native-depth coordinate `rungDepth · s` the bedrock `eNative` sits at `1`. For an exchange `e` of the
arrow's ends there, `e (rungDepth · s) = rungDepth · s` exactly when `s = 1 / (2 · rungDepth)`
(`the_bedrock_exchange_fixes_half_its_closure`). The flow's coordinate is the return count, so
`couplingFlow s` at such `s` reads the bedrock bridge point on the return view's count — the mixed reading,
shown in §5 not to be coherent across the crossing — and lies in `(0.0151, 0.0168)`
(`the_flow_at_the_bedrock_fixed_point`).

## §4 — the other loci

The ruler reaches the mediator of `eNative` and `φ²` at `(1 + rungDepth) / (2 · rungDepth)`, strictly
between the two sink ends `1` and `1 / rungDepth` (`the_mediator_lies_between_the_two_sink_ends`). The leg
reversal `s ↦ −s` and the crossing `s ↦ rungDepth · s` fix only `0`, where the flow is `0`; the crossing is
not an involution (`the_reversal_and_the_crossing_fix_only_the_source_end`).

## §5 — the joint content

A **rung** is the name of one self-relational closure: the return view's coordinate is *defined* as the
closure count `returnCount y := depth y / rungDepth`, the bedrock view's as `bedrockCount x := depth x`
(one closure is one `eNative`); `returnCount (scaleAddress t) = t`, `bedrockCount (eNative ^ t) = t`. The
crossing carries the bedrock view onto the return view, `F (eNative ^ t) = scaleAddress t`, and
`returnCount (F x) = bedrockCount x` (`the_crossing_carries_the_bedrock_view_onto_the_return_view`): one
content, one closure count `t`, two views. The exchange of the arrow's ends on `t` exchanges the bedrock
view by `x ↦ eNative / x` and the return view by `y ↦ φ² / y`, and `F` intertwines them
(`the_joint_exchange`); its fixed count is `½`, one bridge point seen as `eNative ^ ½` and as `φ`, at
`1 / (2 · rungDepth)` and `½` on the flow's coordinate (`the_joint_exchange_fixes_one_bridge_point`).
Read in each view at its own closure count, the coupling of `x` in the bedrock view equals the coupling of
`F x` in the return view (`the_coupling_is_coherent_across_the_boundary`), and among the bedrock readings
`couplingFlow (κ · depth x)`, `κ > 0`, only `κ = 1` is coherent with the return view's reading at its
closure count (`the_coherent_bedrock_reading_is_unique`). Coherence alone does not fix the common scale:
reading both views at `λ` times their closure counts is coherent for every `λ`, with bridge value
`couplingFlow (λ / 2)` (`the_coherent_readings_at_a_common_scale`); the scale `λ = 1` is the definition of
the closure count.
At the bridge both views read `couplingFlow ½`; read on the return count alone the bedrock view's bridge
point gives `couplingFlow (1 / (2 · rungDepth))`, a different value (`the_coupling_at_the_joint_bridge`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheBaseChannelReadsTheRadialRuler
import RET.Convergence.TheEndsExchangeIsForcedOnTheRuler
import RET.Convergence.TheThreeLivesWithinTheRung
import RET.Convergence.EachLiftedChannelRunsThroughItsViewsTwoDrives
import RET.Convergence.TheGranularCouplingCarriesTheLegsOnTheirPositions

namespace RET.Convergence.TheCouplingIsTheClosureCoherentAcrossTheBoundary

open RET.Convergence.TheGranularCouplingCarriesTheLegsOnTheirPositions
  (carriedLegs the_self_composition_is_the_sum_of_the_legs)
open RET.Convergence.TheDepthReadsAReadingAsCoordinateTimesRate (the_depth_of_the_radial_ruler depth_rpow)
open RET.Convergence.TheClosuresRadialExtentCrossesThroughTheMediator (F F_eq_rpow depth_F F_pos)
open RET.Convergence.TheHalvingTowersReadTheHalfTurnAndTheRung
  (rungDepth rungDepth_pos rungDepth_eq_systole)
open RET.Convergence.TheCrossingRescalesTheFlowAndFixesOnlyItsEnd (rungDepth_lt_one)
open RET.Convergence.EIsTheScaleOfUnitDepth (depth depth_injective depth_eNative eNative eNative_pos)
open RET.Convergence.TheBaseChannelReadsTheRadialRuler
  (base_factor_reads_the_ruler the_ruler_meets_the_mediator)
open RET.Convergence.TheTwoPresentationsExchangeAtTheirMediator (mediator)
open RET.Convergence.TheEndsExchangeIsForcedOnTheRuler
  (RulerEndsExchange the_exchange_is_forced the_weld_is_forced feScale_is_a_ruler_ends_exchange)
open RET.Convergence.TheThreeLivesWithinTheRung (span bridge_span the_bridge_composes_at_the_weld)
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds (bridgeCell)
open RET.Convergence.RHConverterFixedPointAssembly (feScale)
open RET.Convergence.EachLiftedChannelRunsThroughItsViewsTwoDrives
  (placedFlow placedFlow_eq_couplingFlow levelRadius levelRadius_pos vertexLevelEquiv)
open RET.Convergence.TheUniformChannelFlowIsBracketed (chan)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (systole scaleAddress scaleAddress_pos group_law)
open RET.Foundations.GroundedRoutes.Correspondences.UnisonScaleFlow (flowFactor couplingFlow)
open RET.Foundations.GroundedRoutes.Correspondences.CouplingRunning (couplingFlow_strictMonoOn)
open RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade (rhoEta rhoNu)
open RET.Foundations.GroundedRoutes.Correspondences.LehmerSystoleC2 (lambdaL)
open RET.Foundations.GroundedRoutes.Correspondences.CouplingValueG1
  (rhoEta_bracket rhoNu_bracket lambdaL_bracket)
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Convergence.TheAmbientsContentIsItsDrivesComposedWithTheirReturns (drives)

local notation "φ" => RET.Convergence.GL2ZMobiusOrbits.phi

/-! ## §1 — the flow's coordinate is the rung ruler -/

/-- **F — THE FLOW READS THE RUNG RULER.** The base factor at `s` is one minus the inverse of the
ruler's scale at `s`, whose native depth is `s · rungDepth`. -/
theorem the_flow_reads_the_rung_ruler (s : ℝ) :
    flowFactor φ s = 1 - (scaleAddress s)⁻¹ ∧ depth (scaleAddress s) = s * rungDepth :=
  ⟨base_factor_reads_the_ruler s, the_depth_of_the_radial_ruler s⟩

/-- **F — the weights at `s = 0` and `s = 1`.** At `0` every placed channel's weight is `1` and the flow
is `0`; at `1` every weight is the inverse of the radius of the return closed once per drive. -/
theorem the_weights_at_zero_and_one :
    (∀ T : Vertex, (levelRadius (vertexLevelEquiv T) ^ (drives T).card) ^ (-(0 : ℝ)) = 1) ∧
    placedFlow 0 = 0 ∧
    (∀ T : Vertex, (levelRadius (vertexLevelEquiv T) ^ (drives T).card) ^ (-(1 : ℝ)) =
      (levelRadius (vertexLevelEquiv T) ^ (drives T).card)⁻¹) := by
  refine ⟨fun T => by simp, ?_, fun T => Real.rpow_neg_one _⟩
  rw [placedFlow_eq_couplingFlow]
  exact RET.Foundations.GroundedRoutes.Correspondences.CouplingRunning.couplingFlow_zero

theorem one_lt_closedRadius (T : Vertex) : 1 < levelRadius (vertexLevelEquiv T) ^ (drives T).card := by
  have h : 1 < levelRadius (vertexLevelEquiv T) := by
    cases T <;>
      first
      | exact RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade.rhoEta_gt_one
      | exact RET.Foundations.GroundedRoutes.Correspondences.LehmerSystoleC2.lambdaL_gt_one
      | exact RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade.rhoNu_gt_one
      | exact RET.Convergence.TheUniformChannelFlowIsBracketed.goldenSq_gt_one
  have hn : (drives T).card ≠ 0 := by
    rw [RET.Convergence.EachLiftedChannelRunsThroughItsViewsTwoDrives.drives_card_eq]
    split_ifs <;> norm_num
  exact one_lt_pow₀ h hn

/-- **F — EVERY CHANNEL CLOSES EXACTLY AT THE INTEGERS.** Every placed channel's weight at `s` is an
integer power of the inverse of its closed return's radius exactly when `s` is an integer. -/
theorem every_channel_closes_exactly_at_the_integers (s : ℝ) :
    (∀ T : Vertex, ∃ k : ℤ, (levelRadius (vertexLevelEquiv T) ^ (drives T).card) ^ (-s) =
      (levelRadius (vertexLevelEquiv T) ^ (drives T).card) ^ (-(k : ℝ))) ↔ ∃ k : ℤ, s = k := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h Vertex.A
    have hR := one_lt_closedRadius Vertex.A
    refine ⟨k, ?_⟩
    have h1 := (Real.rpow_le_rpow_left_iff hR).mp hk.le
    have h2 := (Real.rpow_le_rpow_left_iff hR).mp hk.ge
    linarith
  · rintro ⟨k, rfl⟩ T
    exact ⟨k, rfl⟩

/-- **F — THE BEDROCK'S COORDINATE IS NOT A CLOSURE.** `scaleAddress (1 / rungDepth) = eNative`, and
`1 / rungDepth` lies strictly between `1` and `2`, so it is not an integer. -/
theorem the_bedrock_coordinate_is_not_a_closure :
    scaleAddress (1 / rungDepth) = eNative ∧ 1 < 1 / rungDepth ∧ 1 / rungDepth < 2 ∧
    ¬ ∃ k : ℤ, 1 / rungDepth = k := by
  have hr := rungDepth_pos
  have hd := RET.Convergence.TheHalvingTowersAreProductsAndPinTheDigits.rungDepth_digits
  have h1 : 1 < 1 / rungDepth := by rw [lt_div_iff₀ hr]; linarith [hd.2]
  have h2 : 1 / rungDepth < 2 := by rw [div_lt_iff₀ hr]; linarith [hd.1]
  refine ⟨?_, h1, h2, ?_⟩
  · apply depth_injective (scaleAddress_pos _) eNative_pos
    rw [the_depth_of_the_radial_ruler, depth_eNative]
    field_simp
  · rintro ⟨k, hk⟩
    rw [hk] at h1 h2
    have a : (1 : ℤ) < k := by exact_mod_cast h1
    have b : k < 2 := by exact_mod_cast h2
    omega

/-! ## §2 — the return presentation: closure ends `0` and `1` -/

/-- **F — THE RETURN EXCHANGE FIXES THE BRIDGE.** An exchange of the arrow's ends on the ruler is
`s ↦ 1 − s`, inverts the ruler's scale about `scaleAddress 1`, and fixes exactly `½`; `½` is the rung's
bridge cell, the fixed locus of the ends' exchange, and the ruler reads `φ` there. -/
theorem the_return_exchange_fixes_the_bridge {e : ℝ → ℝ} (h : RulerEndsExchange e) :
    (∀ s, e s = 1 - s) ∧ (∀ s, scaleAddress (e s) * scaleAddress s = scaleAddress 1) ∧
    (∀ s, e s = s ↔ s = 1 / 2) ∧
    span (1 / 2) bridgeCell = {1 / 2} ∧
    span (1 / 2) bridgeCell = {σ : ℝ | feScale σ = σ} ∧
    scaleAddress (1 / 2) = φ := by
  refine ⟨the_exchange_is_forced h, fun s => ?_, the_weld_is_forced h, bridge_span,
    the_bridge_composes_at_the_weld,
    RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection.scaleAddress_half⟩
  rw [the_exchange_is_forced h, ← group_law]
  ring_nf

/-- The **passage's exponent**: minus the ambient part of the carried legs' self-composition at `½`. -/
noncomputable def passageExponent : ℝ := -(carriedLegs (1 / 2) * carriedLegs (1 / 2)).re.re

/-- **F — at `½` the carried legs keep `rungDepth² / 2`.** -/
theorem passageExponent_eq : passageExponent = rungDepth ^ 2 / 2 := by
  unfold passageExponent
  rw [the_self_composition_is_the_sum_of_the_legs, rungDepth_eq_systole]
  show -(-((systole * (1 / 2)) ^ 2 + (systole * (1 - 1 / 2)) ^ 2)) = systole ^ 2 / 2
  ring

theorem flowFactor_half (r : ℝ) : flowFactor r (1 / 2) = 1 - r⁻¹ := by
  unfold flowFactor
  rw [show -(2 * (1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]

/-- **F — the flow at `½`** is `∏ (1 − r⁻¹)` over the four levels' radii. -/
theorem the_flow_at_the_bridge :
    couplingFlow (1 / 2) = (1 - φ⁻¹) * (1 - rhoEta⁻¹) * (1 - rhoNu⁻¹) * (1 - lambdaL⁻¹) := by
  unfold couplingFlow
  rw [flowFactor_half, flowFactor_half, flowFactor_half, flowFactor_half]

/-- **F — the base factor at `½` is `1/φ²`.** -/
theorem base_factor_at_the_bridge : flowFactor φ (1 / 2) = 1 / φ ^ 2 := by
  have hp : 0 < φ := lt_trans one_pos RET.Convergence.GL2ZMobiusOrbits.one_lt_phi
  rw [flowFactor_half]
  have hsq := RET.Convergence.GL2ZMobiusOrbits.phi_sq
  field_simp
  nlinarith

theorem one_sub_inv_mono {a b : ℝ} (ha : 0 < a) (hab : a < b) : 1 - a⁻¹ < 1 - b⁻¹ := by
  have := inv_strictAnti₀ ha hab
  linarith

/-- **F — the flow at `½` lies in `(0.0138, 0.0140)`.** -/
theorem the_flow_at_the_bridge_is_bracketed :
    (0.0138 : ℝ) < couplingFlow (1 / 2) ∧ couplingFlow (1 / 2) < 0.0140 := by
  obtain ⟨p1, p2⟩ := RET.Convergence.TheWeldFlowIsBracketed.phi_bracket
  obtain ⟨e1, e2⟩ := rhoEta_bracket
  obtain ⟨n1, n2⟩ := rhoNu_bracket
  obtain ⟨l1, l2⟩ := lambdaL_bracket
  have a1 := one_sub_inv_mono (by norm_num) p1
  have a2 := one_sub_inv_mono (by norm_num) e1
  have a3 := one_sub_inv_mono (by norm_num) n1
  have a4 := one_sub_inv_mono (by norm_num) l1
  have b1 := one_sub_inv_mono (by linarith) p2
  have b2 := one_sub_inv_mono (by linarith) e2
  have b3 := one_sub_inv_mono (by linarith) n2
  have b4 := one_sub_inv_mono (by linarith) l2
  have c1 : (0.38195 : ℝ) < 1 - (1.618 : ℝ)⁻¹ := by norm_num
  have c2 : (0.5778 : ℝ) < 1 - (2.369 : ℝ)⁻¹ := by norm_num
  have c3 : (0.4192 : ℝ) < 1 - (1.722 : ℝ)⁻¹ := by norm_num
  have c4 : (0.1496 : ℝ) < 1 - (1.176 : ℝ)⁻¹ := by norm_num
  have d1 : 1 - (1.6181 : ℝ)⁻¹ < 0.3821 := by norm_num
  have d2 : 1 - (2.370 : ℝ)⁻¹ < 0.5781 := by norm_num
  have d3 : 1 - (1.723 : ℝ)⁻¹ < 0.4197 := by norm_num
  have d4 : 1 - (1.177 : ℝ)⁻¹ < 0.1504 := by norm_num
  rw [the_flow_at_the_bridge]
  constructor
  · have h12 : (0.38195 * 0.5778 : ℝ) ≤ (1 - φ⁻¹) * (1 - rhoEta⁻¹) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    have h123 : (0.38195 * 0.5778 * 0.4192 : ℝ) ≤ (1 - φ⁻¹) * (1 - rhoEta⁻¹) * (1 - rhoNu⁻¹) :=
      mul_le_mul h12 (by linarith) (by norm_num) (by nlinarith)
    have h1234 : (0.38195 * 0.5778 * 0.4192 * 0.1496 : ℝ) ≤
        (1 - φ⁻¹) * (1 - rhoEta⁻¹) * (1 - rhoNu⁻¹) * (1 - lambdaL⁻¹) :=
      mul_le_mul h123 (by linarith) (by norm_num) (by nlinarith)
    have : (0.0138 : ℝ) < 0.38195 * 0.5778 * 0.4192 * 0.1496 := by norm_num
    linarith
  · have q2 : 0 < 1 - rhoEta⁻¹ := by linarith
    have q3 : 0 < 1 - rhoNu⁻¹ := by linarith
    have q4 : 0 < 1 - lambdaL⁻¹ := by linarith
    have h12 : (1 - φ⁻¹) * (1 - rhoEta⁻¹) ≤ 0.3821 * 0.5781 :=
      mul_le_mul (by linarith) (by linarith) q2.le (by norm_num)
    have h123 : (1 - φ⁻¹) * (1 - rhoEta⁻¹) * (1 - rhoNu⁻¹) ≤ 0.3821 * 0.5781 * 0.4197 :=
      mul_le_mul h12 (by linarith) q3.le (by norm_num)
    have h1234 : (1 - φ⁻¹) * (1 - rhoEta⁻¹) * (1 - rhoNu⁻¹) * (1 - lambdaL⁻¹) ≤
        0.3821 * 0.5781 * 0.4197 * 0.1504 :=
      mul_le_mul h123 (by linarith) q4.le (by norm_num)
    have : (0.3821 * 0.5781 * 0.4197 * 0.1504 : ℝ) < 0.0140 := by norm_num
    linarith

/-- **F — THE FLOW AT THE RETURN FIXED POINT.** At every fixed point `s` of an exchange of the arrow's ends
on the ruler, `couplingFlow s = ∏ (1 − r⁻¹)` and `0.0138 < couplingFlow s < 0.0140`. -/
theorem the_flow_at_the_return_fixed_point {e : ℝ → ℝ} (h : RulerEndsExchange e) {s : ℝ}
    (hs : e s = s) :
    couplingFlow s = (1 - φ⁻¹) * (1 - rhoEta⁻¹) * (1 - rhoNu⁻¹) * (1 - lambdaL⁻¹) ∧
    (0.0138 : ℝ) < couplingFlow s ∧ couplingFlow s < 0.0140 := by
  obtain rfl := (the_weld_is_forced h s).mp hs
  exact ⟨the_flow_at_the_bridge, the_flow_at_the_bridge_is_bracketed⟩

/-! ## §3 — the bedrock presentation: closure ends `0` and `1 / rungDepth` -/

/-- **F — THE BEDROCK EXCHANGE FIXES HALF ITS CLOSURE.** For an exchange of the arrow's ends on the
native-depth coordinate `rungDepth · s`, `e (rungDepth · s) = rungDepth · s` exactly when
`s = 1 / (2 · rungDepth)`. -/
theorem the_bedrock_exchange_fixes_half_its_closure {e : ℝ → ℝ} (h : RulerEndsExchange e) (s : ℝ) :
    e (rungDepth * s) = rungDepth * s ↔ s = 1 / (2 * rungDepth) := by
  have hr := rungDepth_pos
  rw [the_weld_is_forced h]
  constructor
  · intro h1; field_simp; linarith
  · intro h1; rw [h1]; field_simp

theorem flowFactor_lower_bedrock {r lo d : ℝ} (hlo : 1 < lo) (hrlo : lo < r) (hd : 0 < d)
    (hcert : d ^ 32 ≤ lo) : 1 - 1 / (lo * d) ≤ flowFactor r (33 / 64) := by
  have hr : 0 < r := by linarith
  have hroot : d ≤ r ^ (1 / 32 : ℝ) := by
    calc d = (d ^ 32) ^ (1 / 32 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]; norm_num
      _ ≤ r ^ (1 / 32 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  unfold flowFactor
  rw [show -(2 * (33 / 64 : ℝ)) = -(1 + 1 / 32) by norm_num, Real.rpow_neg hr.le,
    Real.rpow_add hr, Real.rpow_one]
  have hle : lo * d ≤ r * r ^ (1 / 32 : ℝ) :=
    mul_le_mul hrlo.le hroot hd.le hr.le
  have : (r * r ^ (1 / 32 : ℝ))⁻¹ ≤ 1 / (lo * d) := by
    rw [one_div (lo * d)]; exact inv_anti₀ (by positivity) hle
  linarith

theorem flowFactor_upper_bedrock {r hi c : ℝ} (hr1 : 1 < r) (hrhi : r < hi) (hc : 0 < c)
    (hcert : hi ≤ c ^ 16) : flowFactor r (17 / 32) ≤ 1 - 1 / (hi * c) := by
  have hr : 0 < r := by linarith
  have hroot : r ^ (1 / 16 : ℝ) ≤ c := by
    calc r ^ (1 / 16 : ℝ) ≤ (c ^ 16) ^ (1 / 16 : ℝ) :=
          Real.rpow_le_rpow hr.le (by linarith) (by norm_num)
      _ = c := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  unfold flowFactor
  rw [show -(2 * (17 / 32 : ℝ)) = -(1 + 1 / 16) by norm_num, Real.rpow_neg hr.le,
    Real.rpow_add hr, Real.rpow_one]
  have hle : r * r ^ (1 / 16 : ℝ) ≤ hi * c :=
    mul_le_mul hrhi.le hroot (Real.rpow_pos_of_pos hr _).le (by linarith)
  have : 1 / (hi * c) ≤ (r * r ^ (1 / 16 : ℝ))⁻¹ := by
    rw [one_div (hi * c)]; exact inv_anti₀ (mul_pos hr (Real.rpow_pos_of_pos hr _)) hle
  linarith

/-- **F — THE FLOW AT THE BEDROCK FIXED POINT.** At every `s` with `e (rungDepth · s) = rungDepth · s`
for an exchange `e` of the arrow's ends, `0.0151 < couplingFlow s < 0.0168`. -/
theorem the_flow_at_the_bedrock_fixed_point {e : ℝ → ℝ} (h : RulerEndsExchange e) {s : ℝ}
    (hs : e (rungDepth * s) = rungDepth * s) :
    (0.0151 : ℝ) < couplingFlow s ∧ couplingFlow s < 0.0168 := by
  have hs' := (the_bedrock_exchange_fixes_half_its_closure h s).mp hs
  have hr := rungDepth_pos
  have hd := RET.Convergence.TheHalvingTowersAreProductsAndPinTheDigits.rungDepth_digits
  have hlo : (33 / 64 : ℝ) < s := by rw [hs', lt_div_iff₀ (by linarith)]; nlinarith [hd.2]
  have hhi : s < 17 / 32 := by rw [hs', div_lt_iff₀ (by linarith)]; nlinarith [hd.1]
  obtain ⟨p1, p2⟩ := RET.Convergence.TheWeldFlowIsBracketed.phi_bracket
  obtain ⟨e1, e2⟩ := rhoEta_bracket
  obtain ⟨n1, n2⟩ := rhoNu_bracket
  obtain ⟨l1, l2⟩ := lambdaL_bracket
  have a1 := flowFactor_lower_bedrock (by norm_num) p1 (by norm_num : (0 : ℝ) < 1.0151) (by norm_num)
  have a2 := flowFactor_lower_bedrock (by norm_num) e1 (by norm_num : (0 : ℝ) < 1.0273) (by norm_num)
  have a3 := flowFactor_lower_bedrock (by norm_num) n1 (by norm_num : (0 : ℝ) < 1.0171) (by norm_num)
  have a4 := flowFactor_lower_bedrock (by norm_num) l1 (by norm_num : (0 : ℝ) < 1.0050) (by norm_num)
  have c1 := flowFactor_upper_bedrock (by linarith) p2 (by norm_num : (0 : ℝ) < 1.0306) (by norm_num)
  have c2 := flowFactor_upper_bedrock (by linarith) e2 (by norm_num : (0 : ℝ) < 1.0555) (by norm_num)
  have c3 := flowFactor_upper_bedrock (by linarith) n2 (by norm_num : (0 : ℝ) < 1.0346) (by norm_num)
  have c4 := flowFactor_upper_bedrock (by linarith) l2 (by norm_num : (0 : ℝ) < 1.0103) (by norm_num)
  have b1 : (0.3911 : ℝ) ≤ flowFactor φ (33 / 64) := le_trans (by norm_num) a1
  have b2 : (0.5890 : ℝ) ≤ flowFactor rhoEta (33 / 64) := le_trans (by norm_num) a2
  have b3 : (0.4290 : ℝ) ≤ flowFactor rhoNu (33 / 64) := le_trans (by norm_num) a3
  have b4 : (0.1538 : ℝ) ≤ flowFactor lambdaL (33 / 64) := le_trans (by norm_num) a4
  have d1 : flowFactor φ (17 / 32) ≤ 0.4004 := le_trans c1 (by norm_num)
  have d2 : flowFactor rhoEta (17 / 32) ≤ 0.6003 := le_trans c2 (by norm_num)
  have d3 : flowFactor rhoNu (17 / 32) ≤ 0.4391 := le_trans c3 (by norm_num)
  have d4 : flowFactor lambdaL (17 / 32) ≤ 0.1591 := le_trans c4 (by norm_num)
  have q2 := (RET.Foundations.GroundedRoutes.Correspondences.UnisonScaleFlow.flowFactor_mem
    RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade.rhoEta_gt_one
    (by norm_num : (0 : ℝ) < 17 / 32)).1
  have q3 := (RET.Foundations.GroundedRoutes.Correspondences.UnisonScaleFlow.flowFactor_mem
    RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade.rhoNu_gt_one
    (by norm_num : (0 : ℝ) < 17 / 32)).1
  have q4 := (RET.Foundations.GroundedRoutes.Correspondences.UnisonScaleFlow.flowFactor_mem
    RET.Foundations.GroundedRoutes.Correspondences.LehmerSystoleC2.lambdaL_gt_one
    (by norm_num : (0 : ℝ) < 17 / 32)).1
  have hL : (0.0151 : ℝ) < couplingFlow (33 / 64) := by
    unfold couplingFlow
    have h12 : (0.3911 * 0.5890 : ℝ) ≤ flowFactor φ (33 / 64) * flowFactor rhoEta (33 / 64) :=
      mul_le_mul b1 b2 (by norm_num) (by linarith)
    have h123 : (0.3911 * 0.5890 * 0.4290 : ℝ) ≤
        flowFactor φ (33 / 64) * flowFactor rhoEta (33 / 64) * flowFactor rhoNu (33 / 64) :=
      mul_le_mul h12 b3 (by norm_num) (by nlinarith)
    have h1234 := mul_le_mul h123 b4 (by norm_num) (by nlinarith)
    have : (0.0151 : ℝ) < 0.3911 * 0.5890 * 0.4290 * 0.1538 := by norm_num
    linarith
  have hU : couplingFlow (17 / 32) < 0.0168 := by
    unfold couplingFlow
    have h12 : flowFactor φ (17 / 32) * flowFactor rhoEta (17 / 32) ≤ 0.4004 * 0.6003 :=
      mul_le_mul d1 d2 q2.le (by norm_num)
    have h123 : flowFactor φ (17 / 32) * flowFactor rhoEta (17 / 32) * flowFactor rhoNu (17 / 32) ≤
        0.4004 * 0.6003 * 0.4391 := mul_le_mul h12 d3 q3.le (by norm_num)
    have h1234 := mul_le_mul h123 d4 q4.le (by norm_num)
    have : (0.4004 * 0.6003 * 0.4391 * 0.1591 : ℝ) < 0.0168 := by norm_num
    linarith
  have hs0 : (0 : ℝ) < s := by linarith
  exact ⟨hL.trans (couplingFlow_strictMonoOn (by norm_num : (0 : ℝ) < 33 / 64) hs0 hlo),
    (couplingFlow_strictMonoOn hs0 (by norm_num : (0 : ℝ) < 17 / 32) hhi).trans hU⟩

/-! ## §4 — the other loci -/

/-- **F — THE MEDIATOR LIES BETWEEN THE TWO SINK ENDS.** The ruler reaches the mediator of the two
presentations at `(1 + rungDepth) / (2 · rungDepth)`, strictly between the return's sink end `1` and the
bedrock's sink end `1 / rungDepth`. -/
theorem the_mediator_lies_between_the_two_sink_ends :
    (∀ s : ℝ, scaleAddress s = mediator ↔ s = (1 + rungDepth) / (2 * rungDepth)) ∧
    1 < (1 + rungDepth) / (2 * rungDepth) ∧ (1 + rungDepth) / (2 * rungDepth) < 1 / rungDepth := by
  have hr := rungDepth_pos
  have hr1 := rungDepth_lt_one
  refine ⟨the_ruler_meets_the_mediator, ?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_div_iff₀ (by linarith) hr]; nlinarith

/-- **F — THE LEG REVERSAL AND THE CROSSING FIX ONLY `0`.** The leg reversal `s ↦ −s` fixes only `0`,
where the flow is `0`; the crossing `s ↦ rungDepth · s` fixes only `0` and is not an involution. -/
theorem the_reversal_and_the_crossing_fix_only_the_source_end :
    (∀ s : ℝ, -s = s ↔ s = 0) ∧ couplingFlow 0 = 0 ∧
    (∀ s : ℝ, rungDepth * s = s ↔ s = 0) ∧ rungDepth * (rungDepth * 1) ≠ 1 := by
  refine ⟨fun s => by constructor <;> intro h <;> linarith,
    RET.Foundations.GroundedRoutes.Correspondences.CouplingRunning.couplingFlow_zero,
    RET.Convergence.TheCrossingRescalesTheFlowAndFixesOnlyItsEnd.crossScale_fixed_iff, ?_⟩
  have hr := rungDepth_pos
  have hr1 := rungDepth_lt_one
  nlinarith

/-! ## §5 — the joint content: both presentations at once -/

/-- The **return closure count** of a positive scale: its depth in rungs. The flow's coordinate is this
count by definition (`returnCount_scaleAddress`). -/
noncomputable def returnCount (y : ℝ) : ℝ := depth y / rungDepth

/-- The **bedrock closure count** of a positive scale: its native depth, in units of `eNative`. -/
noncomputable def bedrockCount (x : ℝ) : ℝ := depth x

theorem returnCount_scaleAddress (t : ℝ) : returnCount (scaleAddress t) = t := by
  unfold returnCount
  rw [the_depth_of_the_radial_ruler]
  field_simp [rungDepth_pos.ne']

theorem bedrockCount_eNative_rpow (t : ℝ) : bedrockCount (eNative ^ t) = t := by
  unfold bedrockCount
  rw [depth_rpow eNative_pos, depth_eNative, mul_one]

/-- **F — THE CROSSING CARRIES THE BEDROCK VIEW ONTO THE RETURN VIEW.** `F (eNative ^ t) = scaleAddress t`,
and the return count of `F x` is the bedrock count of `x`. -/
theorem the_crossing_carries_the_bedrock_view_onto_the_return_view :
    (∀ t : ℝ, F (eNative ^ t) = scaleAddress t) ∧
    (∀ x : ℝ, 0 < x → returnCount (F x) = bedrockCount x) := by
  refine ⟨fun t => ?_, fun x hx => ?_⟩
  · unfold F; rw [depth_rpow eNative_pos, depth_eNative, mul_one]
  · unfold returnCount bedrockCount
    rw [depth_F hx]
    field_simp [rungDepth_pos.ne']

/-- **F — THE JOINT EXCHANGE.** For an exchange `e` of the arrow's ends on the closure count, the
bedrock view is exchanged by `x ↦ eNative / x` and the return view by `y ↦ φ² / y` (in the forms
`eNative ^ e t · eNative ^ t = eNative` and `scaleAddress (e t) · scaleAddress t = scaleAddress 1`), and the
crossing intertwines the two: `F (eNative / x) · F x = scaleAddress 1`, the return view's closure. -/
theorem the_joint_exchange {e : ℝ → ℝ} (h : RulerEndsExchange e) :
    (∀ t : ℝ, eNative ^ (e t) * eNative ^ t = eNative) ∧
    (∀ t : ℝ, scaleAddress (e t) * scaleAddress t = scaleAddress 1) ∧
    (∀ x : ℝ, 0 < x → F (eNative / x) * F x = scaleAddress 1) := by
  refine ⟨fun t => ?_, fun t => ?_, fun x hx => ?_⟩
  · rw [the_exchange_is_forced h, ← Real.rpow_add eNative_pos]; ring_nf; exact Real.rpow_one _
  · rw [the_exchange_is_forced h, ← group_law]; ring_nf
  · have he := eNative_pos
    have h1 : F eNative = scaleAddress 1 := by
      rw [← the_crossing_carries_the_bedrock_view_onto_the_return_view.1 1, Real.rpow_one]
    rw [← h1, F_eq_rpow (div_pos he hx), F_eq_rpow hx, F_eq_rpow he,
      ← Real.mul_rpow (div_pos he hx).le hx.le, div_mul_cancel₀ _ hx.ne']

/-- **F — THE JOINT EXCHANGE FIXES ONE BRIDGE POINT, SEEN IN BOTH VIEWS.** Its fixed closure count is
exactly `½`; there the bedrock view reads `eNative ^ ½`, the return view reads `scaleAddress ½ = φ`, the
crossing carries the first to the second, and on the flow's coordinate the two sit at `1 / (2 · rungDepth)`
and `½`. -/
theorem the_joint_exchange_fixes_one_bridge_point {e : ℝ → ℝ} (h : RulerEndsExchange e) :
    (∀ t, e t = t ↔ t = 1 / 2) ∧
    F (eNative ^ (1 / 2 : ℝ)) = scaleAddress (1 / 2) ∧ scaleAddress (1 / 2) = φ ∧
    returnCount (eNative ^ (1 / 2 : ℝ)) = 1 / (2 * rungDepth) ∧
    returnCount (scaleAddress (1 / 2)) = 1 / 2 := by
  refine ⟨the_weld_is_forced h, the_crossing_carries_the_bedrock_view_onto_the_return_view.1 _,
    RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection.scaleAddress_half, ?_,
    returnCount_scaleAddress _⟩
  unfold returnCount
  rw [depth_rpow eNative_pos, depth_eNative]
  field_simp [rungDepth_pos.ne']

/-- The **coupling read in the bedrock view**: the flow at the bedrock closure count. -/
noncomputable def bedrockCoupling (x : ℝ) : ℝ := couplingFlow (bedrockCount x)

/-- The **coupling read in the return view**: the flow at the return closure count. -/
noncomputable def returnCoupling (y : ℝ) : ℝ := couplingFlow (returnCount y)

/-- **F — THE COUPLING IS COHERENT ACROSS THE BOUNDARY.** Read in each view at its own closure count, the
coupling of `x` in the bedrock view is the coupling of `F x` in the return view. -/
theorem the_coupling_is_coherent_across_the_boundary (x : ℝ) (hx : 0 < x) :
    returnCoupling (F x) = bedrockCoupling x := by
  unfold returnCoupling bedrockCoupling
  rw [(the_crossing_carries_the_bedrock_view_onto_the_return_view).2 x hx]

/-- **F — GIVEN THE RETURN VIEW'S READING, THE COHERENT BEDROCK READING IS UNIQUE.** Among the bedrock
readings `x ↦ couplingFlow (κ · depth x)`
with `κ > 0`, the one agreeing with the return view's coupling across the crossing is `κ = 1`, the bedrock
closure count. -/
theorem the_coherent_bedrock_reading_is_unique {κ : ℝ} (hκ : 0 < κ) :
    (∀ x : ℝ, 0 < x → couplingFlow (κ * depth x) = returnCoupling (F x)) ↔ κ = 1 := by
  constructor
  · intro h
    have h1 := h eNative eNative_pos
    rw [the_coupling_is_coherent_across_the_boundary eNative eNative_pos] at h1
    unfold bedrockCoupling bedrockCount at h1
    rw [depth_eNative, mul_one] at h1
    exact couplingFlow_strictMonoOn.injOn (Set.mem_Ioi.mpr hκ) (Set.mem_Ioi.mpr one_pos) h1
  · rintro rfl x hx
    rw [one_mul, the_coupling_is_coherent_across_the_boundary x hx]
    rfl

/-- **F — COHERENCE AT EVERY COMMON SCALE.** Reading both views at `λ` times their closure counts is
coherent across the crossing for every `λ`, and the bridge value is then `couplingFlow (λ / 2)` in both
views. -/
theorem the_coherent_readings_at_a_common_scale (lam : ℝ) :
    (∀ x : ℝ, 0 < x → couplingFlow (lam * returnCount (F x)) = couplingFlow (lam * bedrockCount x)) ∧
    couplingFlow (lam * bedrockCount (eNative ^ (1 / 2 : ℝ))) = couplingFlow (lam / 2) ∧
    couplingFlow (lam * returnCount (scaleAddress (1 / 2))) = couplingFlow (lam / 2) := by
  refine ⟨fun x hx => by rw [the_crossing_carries_the_bedrock_view_onto_the_return_view.2 x hx], ?_, ?_⟩
  · rw [bedrockCount_eNative_rpow]; ring_nf
  · rw [returnCount_scaleAddress]; ring_nf

/-- **F — AT THE JOINT BRIDGE BOTH VIEWS READ THE COUPLING AS `couplingFlow ½`**, in
`(0.0138, 0.0140)`; read instead on the return view's count, the bedrock view's bridge point gives
`couplingFlow (1 / (2 · rungDepth))`, in `(0.0151, 0.0168)`, which is not the return view's value. -/
theorem the_coupling_at_the_joint_bridge :
    bedrockCoupling (eNative ^ (1 / 2 : ℝ)) = couplingFlow (1 / 2) ∧
    returnCoupling (scaleAddress (1 / 2)) = couplingFlow (1 / 2) ∧
    ((0.0138 : ℝ) < couplingFlow (1 / 2) ∧ couplingFlow (1 / 2) < 0.0140) ∧
    returnCoupling (eNative ^ (1 / 2 : ℝ)) = couplingFlow (1 / (2 * rungDepth)) ∧
    returnCoupling (eNative ^ (1 / 2 : ℝ)) ≠ returnCoupling (scaleAddress (1 / 2)) := by
  have hb : bedrockCoupling (eNative ^ (1 / 2 : ℝ)) = couplingFlow (1 / 2) := by
    unfold bedrockCoupling; rw [bedrockCount_eNative_rpow]
  have hr : returnCoupling (scaleAddress (1 / 2)) = couplingFlow (1 / 2) := by
    unfold returnCoupling; rw [returnCount_scaleAddress]
  have hc : returnCoupling (eNative ^ (1 / 2 : ℝ)) = couplingFlow (1 / (2 * rungDepth)) := by
    unfold returnCoupling
    rw [(the_joint_exchange_fixes_one_bridge_point feScale_is_a_ruler_ends_exchange).2.2.2.1]
  have hbr := the_flow_at_the_bridge_is_bracketed
  have hbd := the_flow_at_the_bedrock_fixed_point feScale_is_a_ruler_ends_exchange
    (s := 1 / (2 * rungDepth))
    ((the_bedrock_exchange_fixes_half_its_closure feScale_is_a_ruler_ends_exchange _).mpr rfl)
  refine ⟨hb, hr, hbr, hc, ?_⟩
  rw [hc, hr]
  intro heq
  rw [heq] at hbd
  linarith [hbd.1, hbr.2]

/-! ## §6 — capstone -/

/-- **F (capstone) — the coupling flow at the fixed points of the ends' exchange, in both presentations.**
(i) The base factor at `s` is `1 − (scaleAddress s)⁻¹`, the ruler's scale having depth `s · rungDepth`;
every placed channel's weight is an integer power of its closed radius's inverse exactly at the integers;
`scaleAddress (1 / rungDepth) = eNative` and `1 / rungDepth` is not an integer.
(ii) For an exchange `e` of the arrow's ends on the ruler: `e s = 1 − s`, fixed exactly at `½`, the rung's
bridge cell; at each fixed point the flow is `∏ (1 − r⁻¹)`, in `(0.0138, 0.0140)`.
(iii) On the native-depth coordinate the fixed point is `1 / (2 · rungDepth)` on the return count, and the
mixed reading there (the bedrock point on the return view's count) is in
`(0.0151, 0.0168)`.
(iv) The mediator lies strictly between the two sink ends; the leg reversal and the crossing fix only `0`,
and the crossing is not an involution.
(v) The crossing carries the bedrock view onto the return view and their closure counts onto each other;
the coupling read at each view's own closure count is coherent across the crossing; given the return
view's reading, uniquely among the bedrock readings `couplingFlow (κ · depth x)`; at any common multiple
`λ` of both closure counts the readings are coherent and the bridge value is `couplingFlow (λ / 2)`; at the joint bridge both views read `couplingFlow ½`, while the
return count alone reads the bedrock view's bridge point differently. -/
theorem the_coupling_flow_at_the_fixed_points_of_the_ends_exchange :
    (∀ s : ℝ, flowFactor φ s = 1 - (scaleAddress s)⁻¹ ∧ depth (scaleAddress s) = s * rungDepth) ∧
    (∀ s : ℝ, (∀ T : Vertex, ∃ k : ℤ, (levelRadius (vertexLevelEquiv T) ^ (drives T).card) ^ (-s) =
      (levelRadius (vertexLevelEquiv T) ^ (drives T).card) ^ (-(k : ℝ))) ↔ ∃ k : ℤ, s = k) ∧
    (scaleAddress (1 / rungDepth) = eNative ∧ ¬ ∃ k : ℤ, 1 / rungDepth = k) ∧
    (∀ e : ℝ → ℝ, RulerEndsExchange e →
      (∀ s, e s = s ↔ s = 1 / 2) ∧
      (∀ s, e s = s →
        couplingFlow s = (1 - φ⁻¹) * (1 - rhoEta⁻¹) * (1 - rhoNu⁻¹) * (1 - lambdaL⁻¹) ∧
        (0.0138 : ℝ) < couplingFlow s ∧ couplingFlow s < 0.0140) ∧
      (∀ s, e (rungDepth * s) = rungDepth * s ↔ s = 1 / (2 * rungDepth)) ∧
      (∀ s, e (rungDepth * s) = rungDepth * s →
        (0.0151 : ℝ) < couplingFlow s ∧ couplingFlow s < 0.0168)) ∧
    span (1 / 2) bridgeCell = {1 / 2} ∧
    (1 < (1 + rungDepth) / (2 * rungDepth) ∧ (1 + rungDepth) / (2 * rungDepth) < 1 / rungDepth) ∧
    ((∀ s : ℝ, -s = s ↔ s = 0) ∧ (∀ s : ℝ, rungDepth * s = s ↔ s = 0) ∧
      rungDepth * (rungDepth * 1) ≠ 1) ∧
    ((∀ t : ℝ, F (eNative ^ t) = scaleAddress t) ∧
      (∀ x : ℝ, 0 < x → returnCount (F x) = bedrockCount x) ∧
      (∀ x : ℝ, 0 < x → returnCoupling (F x) = bedrockCoupling x) ∧
      (∀ κ : ℝ, 0 < κ →
        ((∀ x : ℝ, 0 < x → couplingFlow (κ * depth x) = returnCoupling (F x)) ↔ κ = 1)) ∧
      bedrockCoupling (eNative ^ (1 / 2 : ℝ)) = couplingFlow (1 / 2) ∧
      returnCoupling (scaleAddress (1 / 2)) = couplingFlow (1 / 2) ∧
      returnCoupling (eNative ^ (1 / 2 : ℝ)) ≠ returnCoupling (scaleAddress (1 / 2)) ∧
      (∀ lam : ℝ, (∀ x : ℝ, 0 < x →
          couplingFlow (lam * returnCount (F x)) = couplingFlow (lam * bedrockCount x)) ∧
        couplingFlow (lam * bedrockCount (eNative ^ (1 / 2 : ℝ))) = couplingFlow (lam / 2) ∧
        couplingFlow (lam * returnCount (scaleAddress (1 / 2))) = couplingFlow (lam / 2))) :=
  ⟨the_flow_reads_the_rung_ruler, every_channel_closes_exactly_at_the_integers,
   ⟨the_bedrock_coordinate_is_not_a_closure.1, the_bedrock_coordinate_is_not_a_closure.2.2.2⟩,
   fun _ h => ⟨the_weld_is_forced h, fun _ hs => the_flow_at_the_return_fixed_point h hs,
     the_bedrock_exchange_fixes_half_its_closure h, fun _ hs => the_flow_at_the_bedrock_fixed_point h hs⟩,
   bridge_span,
   the_mediator_lies_between_the_two_sink_ends.2,
   ⟨the_reversal_and_the_crossing_fix_only_the_source_end.1,
    the_reversal_and_the_crossing_fix_only_the_source_end.2.2.1,
    the_reversal_and_the_crossing_fix_only_the_source_end.2.2.2⟩,
   ⟨the_crossing_carries_the_bedrock_view_onto_the_return_view.1,
    the_crossing_carries_the_bedrock_view_onto_the_return_view.2,
    the_coupling_is_coherent_across_the_boundary, fun _ hκ => the_coherent_bedrock_reading_is_unique hκ,
    the_coupling_at_the_joint_bridge.1, the_coupling_at_the_joint_bridge.2.1,
    the_coupling_at_the_joint_bridge.2.2.2.2, the_coherent_readings_at_a_common_scale⟩⟩

/-! ## Axiom footprint -/

#print axioms the_flow_reads_the_rung_ruler
#print axioms the_weights_at_zero_and_one
#print axioms every_channel_closes_exactly_at_the_integers
#print axioms the_bedrock_coordinate_is_not_a_closure
#print axioms the_return_exchange_fixes_the_bridge
#print axioms passageExponent_eq
#print axioms the_flow_at_the_bridge
#print axioms base_factor_at_the_bridge
#print axioms the_flow_at_the_bridge_is_bracketed
#print axioms the_flow_at_the_return_fixed_point
#print axioms the_bedrock_exchange_fixes_half_its_closure
#print axioms the_flow_at_the_bedrock_fixed_point
#print axioms the_mediator_lies_between_the_two_sink_ends
#print axioms the_reversal_and_the_crossing_fix_only_the_source_end
#print axioms the_crossing_carries_the_bedrock_view_onto_the_return_view
#print axioms the_joint_exchange
#print axioms the_joint_exchange_fixes_one_bridge_point
#print axioms the_coupling_is_coherent_across_the_boundary
#print axioms the_coherent_bedrock_reading_is_unique
#print axioms the_coherent_readings_at_a_common_scale
#print axioms the_coupling_at_the_joint_bridge
#print axioms the_coupling_flow_at_the_fixed_points_of_the_ends_exchange

end RET.Convergence.TheCouplingIsTheClosureCoherentAcrossTheBoundary
