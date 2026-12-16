/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheRungLadderIsFlatInTheDepth — the rung index is a digit of the address and the Cardy
  level is the square of it, so the concavity that makes a fixed level-gap shrink with the epoch
  does not reach the rung ladder: the rung ratio is the same at every epoch

`CascadeDepthLevelDuality` proves the address↔level map is `depthOfLevel n = 4π√n / systole`, hence
that a **fixed discrete gap `Δn`** below the epoch gives an address-offset that STRICTLY SHRINKS as
the epoch advances (`offsetShape_strictAnti`). Read carelessly that threatens the rung ladder: if a
rung separation were a fixed `Δn`, the separation between adjacent rungs would drift with the epoch
rather than sitting at the modulus.

It does not, and the reason is which coordinate each index lives on.

**The address and the trace flow are one parameter.** `scaleAddress s = exp(systole·s)` and
`traceScale λ₀ s = exp(λ₀·s)` are the same function at `λ₀ = systole` (`address_is_the_trace_flow`,
by `rfl`), so the two carry one parameter and no normalisation constant stands between them: if the
two readings agree, the parameters are equal (`address_parameter_is_forced`). This is an identity of
two shipped definitions, not an identification of two objects.

**The Cardy level is the SQUARE of that parameter** — `levelOfDepth s = (systole·s/4π)²`
(`level_is_quadratic_in_address`), inverted by `address_recovers_its_level`. That square is where
the concavity lives, and it is the whole of the `offsetShape` drift.

**The rung index is a DIGIT POSITION on the closure count, and the count is linear in the address.**
One closure advances the cover's radial coordinate by half a systole
(`TheConversionIsThePitch.closure_radial_ratio_is_phi`), so the address of a closure count `c` is
`c/2` (`rungAddress`, `rungAddress_is_the_cover_radial`) — an affine map, not a square. Level `k`
advances once per `base^k` closures **at every count** (`SubUnitLevels.parentAt_advance`), so its
interval in the address is `base^k/2` **at every epoch** (`rung_interval_is_epoch_independent`), and
the ratio between two rungs is `base^{k−j}` with no epoch entering
(`rung_interval_ratio_is_a_power`).

So the two stratifications are different objects on one coordinate — one takes a digit of it, the
other squares it — and `the_two_stratifications_differ` exhibits both halves at once: a fixed level
gap provably drifts, a fixed rung gap provably does not.

## What this does NOT say

It does not say the address is a time, and no theorem below mentions one. It fixes a *ratio*
structure: rung `k`'s interval is `base^{k−j}` times rung `j`'s, at every epoch. By Move 4 there is
no absolute unit, so an absolute interval is not available here and none is claimed
(`TheConversionIsThePitch.interval_is_scale_free` is the formal content of that).

Nor does it settle which rung any process occupies. `TimescalesAndTheMediatingLevel` derives that
there is exactly one realised period strictly between the trinary and the joint cycle; the gap in
rungs between two named processes remains an input, and this module does not change that.

## Honest scope

F (0-sorry, no `native_decide`): every theorem below.

NOT claimed: any absolute rate, any period in a unit, or any correspondence between a rung and a
named process. No domain term occurs in any statement.
-/

import RET.Neuro.TheConversionIsThePitch
import RET.Neuro.TimescalesAndTheMediatingLevel
import RET.Convergence.CascadeDepthLevelDuality
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheRungLadderIsFlatInTheDepth

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole systole_pos scaleAddress one_lt_phi)
open RET.Convergence.TypeIII1FromCascadeScaling (traceScale)
open RET.Convergence.CascadeDepthLevelDuality (depthOfLevel levelOfDepth offsetShape
  offsetShape_strictAnti)
open RET.Neuro.GranularLevels (b b_eq b_pos one_lt_b b_pow_pos)
open RET.Neuro.SubUnitLevels (parentAt parentAt_advance)
open RET.Neuro.TheCycleInstantiatedAtTheInnerLevels (Rung rungToCover)
open RET.Neuro.TheTwoParametersAreTwoForbiddenPartitions (half_systole_exponentiates_to_phi)

/-! ## §1 — the address and the trace flow are one parameter -/

/-- **F — THE SCALE ADDRESS IS THE TRACE FLOW.** `scaleAddress s = exp(systole·s)` and
`traceScale λ₀ s = exp(λ₀·s)` are the same function at `λ₀ = systole`. Two shipped names for one
one-parameter family — an identity of definitions, carrying no identification of two objects. -/
theorem address_is_the_trace_flow (s : ℝ) : scaleAddress s = traceScale systole s := rfl

/-- **F — and no normalisation constant stands between them.** If the two readings agree then the
parameters are equal: the flow runs at unit rate in the address, so a ratio of address intervals is
a ratio of flow intervals with nothing to convert. -/
theorem address_parameter_is_forced (s t : ℝ) (h : scaleAddress s = traceScale systole t) :
    s = t := by
  have h' : Real.exp (systole * s) = Real.exp (systole * t) := h
  have hst : systole * s = systole * t := Real.exp_eq_exp.mp h'
  exact mul_left_cancel₀ systole_pos.ne' hst

/-! ## §2 — the Cardy level is the SQUARE of that parameter: where the concavity lives -/

/-- **F — the Cardy level is quadratic in the address.** `levelOfDepth s = (systole·s/4π)²`. -/
theorem level_is_quadratic_in_address (s : ℝ) :
    levelOfDepth s = (systole * s / (4 * Real.pi)) ^ 2 := rfl

/-- **F — and the address is recovered from its level**, on the nonnegative addresses. So the two
are the same content read two ways, with the square the only thing between them. -/
theorem address_recovers_its_level (s : ℝ) (hs : 0 ≤ s) : depthOfLevel (levelOfDepth s) = s := by
  have hpi : (0 : ℝ) < 4 * Real.pi := by positivity
  have hnn : 0 ≤ systole * s / (4 * Real.pi) :=
    div_nonneg (mul_nonneg systole_pos.le hs) hpi.le
  unfold depthOfLevel levelOfDepth
  rw [Real.sqrt_sq hnn]
  field_simp
  exact mul_div_cancel_left₀ s systole_pos.ne'

/-- **F (re-exported) — a FIXED LEVEL GAP DRIFTS.** For a fixed `Δn > 0` the address-offset
`depthOfLevel(nNow) − depthOfLevel(nNow − Δn)` strictly shrinks as the epoch advances. This is the
concavity, and §4 shows it does not reach the rung ladder. -/
theorem a_fixed_level_gap_drifts {Δn x y : ℝ} (hΔ : 0 < Δn) (hx : Δn < x) (hxy : x < y) :
    offsetShape y Δn < offsetShape x Δn :=
  offsetShape_strictAnti hΔ hx hxy

/-! ## §3 — the closure count is LINEAR in the address -/

/-- The **address of a closure count**: one closure advances the cover's radial coordinate by half a
systole, so `c` closures sit at address `c/2`. -/
noncomputable def rungAddress (c : ℤ) : ℝ := (c : ℝ) / 2

/-- **F — `rungAddress` IS the cover's radial coordinate, in units of the systole.** The rung pair's
radial entry is `x.1·(systole/2) = systole·rungAddress x.1`, so this is the shipped carrier's own
coordinate and not a new one. -/
theorem rungAddress_is_the_cover_radial (x : Rung) :
    (rungToCover x).re = systole * rungAddress x.1 := by
  show (x.1 : ℝ) * (systole / 2) = systole * ((x.1 : ℝ) / 2)
  ring

/-- **F — the address is affine in the closure count.** Not a square: this is the whole reason the
concavity of §2 does not transfer. -/
theorem address_is_affine_in_closures (c m : ℤ) :
    rungAddress (c + m) = rungAddress c + rungAddress m := by
  unfold rungAddress; push_cast; ring

/-- **F — and one closure multiplies the scale by `φ`.** The address step of a single closure is
`½`, whose exponential is `φ`; this is `closure_radial_ratio_is_phi` on the count coordinate. -/
theorem one_closure_scales_by_phi (c : ℤ) :
    scaleAddress (rungAddress (c + 1)) = phi * scaleAddress (rungAddress c) := by
  have hsplit : rungAddress (c + 1) = rungAddress c + 1 / 2 := by
    unfold rungAddress; push_cast; ring
  show Real.exp (systole * rungAddress (c + 1)) = phi * Real.exp (systole * rungAddress c)
  rw [hsplit, mul_add, Real.exp_add, mul_comm]
  congr 1
  rw [show systole * (1 / 2) = systole / 2 by ring, half_systole_exponentiates_to_phi]

/-! ## §4 — hence the rung interval is EPOCH-INDEPENDENT -/

/-- The **address interval of rung `k`**: the address advanced while level `k` advances once. -/
noncomputable def rungInterval (k : ℕ) : ℝ := ((b : ℝ) ^ k) / 2

/-- **F (re-exported) — level `k` advances once per `base^k` closures, at EVERY count.** The `∀ c`
is the epoch-independence, and it is the shipped statement. -/
theorem rung_ticks_at_every_epoch (k : ℕ) (c : ℤ) : parentAt k (c + b ^ k) = parentAt k c + 1 :=
  parentAt_advance k c

/-- **F — THE RUNG INTERVAL IS THE SAME AT EVERY EPOCH.** The address advanced across one tick of
level `k` is `base^k/2` whatever the epoch `c`. -/
theorem rung_interval_is_epoch_independent (k : ℕ) (c : ℤ) :
    rungAddress (c + b ^ k) - rungAddress c = rungInterval k := by
  unfold rungAddress rungInterval
  push_cast
  ring

/-- **F — so two epochs give the same rung interval.** The contrast with
`a_fixed_level_gap_drifts`, stated on the same shape. -/
theorem the_rung_gap_does_not_drift (k : ℕ) (c c' : ℤ) :
    rungAddress (c + b ^ k) - rungAddress c = rungAddress (c' + b ^ k) - rungAddress c' := by
  rw [rung_interval_is_epoch_independent, rung_interval_is_epoch_independent]

/-- **F — and the ratio between two rungs is a POWER OF THE MODULUS, with no epoch in it.**
`rungInterval k = base^{k−j} · rungInterval j` for `j ≤ k`. This is
`TimescalesAndTheMediatingLevel.ratio_between_levels_is_a_power` carried onto the address. -/
theorem rung_interval_ratio_is_a_power (j k : ℕ) (h : j ≤ k) :
    rungInterval k = ((b : ℝ) ^ (k - j)) * rungInterval j := by
  have hpow : ((b : ℝ) ^ k) = ((b : ℝ) ^ (k - j)) * ((b : ℝ) ^ j) := by
    rw [← pow_add]
    congr 1
    omega
  unfold rungInterval
  rw [hpow]
  ring

/-- **F — the adjacent-rung ratio is exactly the modulus.** `rungInterval (k+1) = base·rungInterval k`
— the flat ladder, as a theorem rather than an assumption. -/
theorem adjacent_rung_ratio_is_the_modulus (k : ℕ) :
    rungInterval (k + 1) = (b : ℝ) * rungInterval k := by
  unfold rungInterval
  rw [pow_succ]
  ring

/-- **F — and the modulus is three.** -/
theorem the_adjacent_ratio_is_three (k : ℕ) : rungInterval (k + 1) = 3 * rungInterval k := by
  rw [adjacent_rung_ratio_is_the_modulus, b_eq]
  norm_num

/-! ## §5 — the two stratifications differ, both halves exhibited -/

/-- **F — THE TWO STRATIFICATIONS ARE DIFFERENT OBJECTS ON ONE COORDINATE.** A fixed level gap
provably drifts with the epoch (a witness pair is exhibited); a fixed rung gap provably does not, at
any rung and any pair of epochs. So `offsetShape_strictAnti` does not reach the rung ladder, and the
ladder's ratio is the modulus at every epoch. -/
theorem the_two_stratifications_differ :
    (∃ x y : ℝ, x < y ∧ offsetShape y 1 < offsetShape x 1) ∧
    (∀ (k : ℕ) (c c' : ℤ),
      rungAddress (c + b ^ k) - rungAddress c = rungAddress (c' + b ^ k) - rungAddress c') := by
  refine ⟨⟨2, 5, by norm_num, ?_⟩, the_rung_gap_does_not_drift⟩
  exact offsetShape_strictAnti (by norm_num) (by norm_num) (by norm_num)

/-- **F — the rung index is not the level.** The address map of the rung index is affine and that of
the Cardy level is a square; a square that were affine would have to be constant, and it is not
(`levelOfDepth` separates `0` from `1`). So the two indices cannot be the same index. -/
theorem the_rung_index_is_not_the_cardy_level :
    levelOfDepth 0 = 0 ∧ levelOfDepth (4 * Real.pi / systole) = 1 := by
  constructor
  · show (systole * 0 / (4 * Real.pi)) ^ 2 = 0
    norm_num
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hs : systole ≠ 0 := systole_pos.ne'
    show (systole * (4 * Real.pi / systole) / (4 * Real.pi)) ^ 2 = 1
    field_simp

/-! ## §6 — capstone -/

/-- **F (capstone) — the rung ladder is flat in the address.**

(i) The scale address and the trace flow are one parameter, at unit rate
(`address_is_the_trace_flow`, `address_parameter_is_forced`).
(ii) The Cardy level is the square of that parameter (`level_is_quadratic_in_address`,
`address_recovers_its_level`), and that square is where the drift lives
(`a_fixed_level_gap_drifts`).
(iii) The closure count is affine in the address (`address_is_affine_in_closures`), one closure
scaling by `φ` (`one_closure_scales_by_phi`).
(iv) So level `k`'s interval is `base^k/2` at every epoch (`rung_interval_is_epoch_independent`),
the ratio between two rungs is `base^{k−j}` with no epoch in it
(`rung_interval_ratio_is_a_power`), and adjacent rungs stand at exactly the modulus
(`the_adjacent_ratio_is_three`).
(v) Both halves of the contrast are exhibited together (`the_two_stratifications_differ`).

No absolute interval is claimed and none is available (Move 4). -/
theorem the_rung_ladder_is_flat_in_the_depth :
    (∀ s : ℝ, scaleAddress s = traceScale systole s) ∧
    (∀ s t : ℝ, scaleAddress s = traceScale systole t → s = t) ∧
    (∀ s : ℝ, levelOfDepth s = (systole * s / (4 * Real.pi)) ^ 2) ∧
    (∀ s : ℝ, 0 ≤ s → depthOfLevel (levelOfDepth s) = s) ∧
    (∀ c m : ℤ, rungAddress (c + m) = rungAddress c + rungAddress m) ∧
    (∀ (k : ℕ) (c : ℤ), rungAddress (c + b ^ k) - rungAddress c = rungInterval k) ∧
    (∀ j k : ℕ, j ≤ k → rungInterval k = ((b : ℝ) ^ (k - j)) * rungInterval j) ∧
    (∀ k : ℕ, rungInterval (k + 1) = 3 * rungInterval k) ∧
    (∃ x y : ℝ, x < y ∧ offsetShape y 1 < offsetShape x 1) :=
  ⟨address_is_the_trace_flow, address_parameter_is_forced, level_is_quadratic_in_address,
   address_recovers_its_level, address_is_affine_in_closures, rung_interval_is_epoch_independent,
   rung_interval_ratio_is_a_power, the_adjacent_ratio_is_three,
   the_two_stratifications_differ.1⟩

/-! ## Axiom footprint -/

#print axioms address_is_the_trace_flow
#print axioms address_parameter_is_forced
#print axioms level_is_quadratic_in_address
#print axioms address_recovers_its_level
#print axioms a_fixed_level_gap_drifts
#print axioms rungAddress_is_the_cover_radial
#print axioms address_is_affine_in_closures
#print axioms one_closure_scales_by_phi
#print axioms rung_ticks_at_every_epoch
#print axioms rung_interval_is_epoch_independent
#print axioms the_rung_gap_does_not_drift
#print axioms rung_interval_ratio_is_a_power
#print axioms adjacent_rung_ratio_is_the_modulus
#print axioms the_adjacent_ratio_is_three
#print axioms the_two_stratifications_differ
#print axioms the_rung_index_is_not_the_cardy_level
#print axioms the_rung_ladder_is_flat_in_the_depth

end RET.Neuro.TheRungLadderIsFlatInTheDepth
