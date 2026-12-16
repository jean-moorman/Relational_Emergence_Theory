/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheHalvingTowersReadTheHalfTurnAndTheRung — one halving `a ↦ √(2 + a)` with fixed point `2`, seeded
  at the half-turn's trace `−2` and the full return's trace `3`: its two contraction rates are the
  depth of the half-turn and the depth of the rung, the forward-branch Briggs logarithm reads `−1`,
  `φ²` and `−φ` at those depths, and `π`, the systole and the pitch are their convergent shadows

## §1 — the halving and its fixed point

`halve a = √(2 + a)` is what halving the depth does to a trace. It fixes `2 = 1 + 1⁻¹`, the bedrock
read with its mirror (`halve_two`), and `2` is its only fixed point at or above `−2`
(`halve_fixed_iff`).

## §2 — the two seeds

* the **turning tower** starts at `−2`, the trace `χ(p/2) + χ(p/2)⁻¹` of the forced half-step of any
  winding reading (`TheSpiralReadingIsForced.the_turning_seed_is_the_half_step`);
* the **rung tower** starts at `3 = φ² + φ⁻²`, the trace of the full return `Mφ²`
  (`the_rung_seed_is_the_full_return`, from `EulerFormulaReturnAndDiscriminant.trace_three_from_halfTurn`).

The turning tower stays in `[−2, 2]` and the rung tower in `(2, 3]` (`turnTrace_bounds`,
`rungTrace_bounds`).

## §3 — the turning depth: the half-turn, squeezed from both sides

`turnChord k = 2ᵏ·√(2 − tₖ)` rises (`turnChord_le_succ`) and `turnOuter k = 2·turnChord (k+1)/t_{k+2}`
falls (`turnOuter_succ_le`), with `turnChord (k+1) ≤ turnOuter k`. `turnDepth := ⨆ turnChord`; the chords
tend to it and every `turnOuter k` bounds it from above (`turnChord_le_turnDepth`,
`turnDepth_le_turnOuter`). At the first stages: `2√2 ≤ turnDepth ≤ 4`.

## §4 — the rung depth: the full return, squeezed from both sides

`rungChord k = 2ᵏ·√(rₖ − 2)` falls (`rungChord_succ_le`) and `rungInner k = 2·rungChord k/r_{k+1}` rises
(`rungInner_le_succ`), with `rungInner k ≤ rungChord k`. `rungDepth := ⨅ rungChord`; the chords tend to it
and every `rungInner k` bounds it from below. At the first stages: `2/√5 ≤ rungDepth ≤ 1`.

## §5 — the contraction rates and the pitch

`4ᵏ·(2 − tₖ) → turnDepth²` and `4ᵏ·(rₖ − 2) → rungDepth²` (`turn_contraction`, `rung_contraction`); both
towers tend to `2` (`turnTrace_tendsto_two`, `rungTrace_tendsto_two`). The ratio of the two towers'
distances from `2` at equal depth, `2·√((2 − tₖ)/(rₖ − 2))`, tends to `nativePitch := 2·turnDepth/rungDepth`
(`the_towers_ratio_is_the_pitch`), and `nativePitch · rungDepth = 2·turnDepth` (`nativePitch_weld`).

## §6 — the forward-branch square root and the Briggs logarithm

`fsqrt w = ⟨√((‖w‖ + Re w)/2), ±√((‖w‖ − Re w)/2)⟩`, the sign `+` exactly when `Im w ≥ 0`. It is a square
root (`fsqrt_mul_self`), on the closed upper half-plane it lands in the closed first quadrant, and there
it is the only square root that does (`fsqrt_unique`). The Briggs stage is `2ᵏ·(fsqrt^[k] z − 1)`, and
`HasBriggsLog z L` says the stages tend to `L`; the limit is unique (`briggsLog_unique`).

## §7 — the three readings

* the half-turn: `fsqrt^[k] (−1)` is `turnRoot k = (tₖ + i√(4 − tₖ²))/2` (`fsqrt_iterate_neg_one`), and
  `HasBriggsLog (−1) (turnDepth · i)` (`briggs_reads_the_half_turn`);
* the full return: `fsqrt^[k] φ² = rungRoot k` with `rₖ = rungRoot k + (rungRoot k)⁻¹` (`rungTrace_eq`),
  and `HasBriggsLog φ² rungDepth` (`briggs_reads_the_full_return`);
* the outward leg: `fsqrt^[k] (−φ) = rungRoot (k+1) · turnRoot k` (`fsqrt_iterate_neg_phi`), its first
  root is `i·√φ = i·scaleAddress ¼`, the quarter-turn times the quarter-systole
  (`the_half_leg_is_the_two_mediators`), and `HasBriggsLog (−φ) (rungDepth/2 + turnDepth · i)`
  (`briggs_reads_the_outward_leg`).

## §8 — the convergent shadows

`turnDepth = π`, from Mathlib's polygon bounds `Real.pi_gt_sqrtTwoAddSeries`/`pi_lt_sqrtTwoAddSeries`,
whose series is the turning tower shifted by one (`turnTrace_succ_eq_series`); `rungDepth = systole`, from
`rungRoot k = exp(systole/2ᵏ)` (`turnDepth_eq_pi`, `rungDepth_eq_systole`). Hence `nativePitch` is the
shipped `BridgeCompositionIsProduct.pitch` (`nativePitch_eq_pitch`), and the Briggs readings agree with
`Complex.log` at `−1` and `φ²` (`briggs_agrees_with_complex_log`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.MutualForcingNoSelfMediation
import RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
import RET.Convergence.GL2ZMobiusOrbits
import RET.Convergence.EulerFormulaReturnAndDiscriminant
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheHalvingTowersReadTheHalfTurnAndTheRung

open Filter Topology
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole one_lt_phi scaleAddress)

/-! ## §1 — the halving and its fixed point -/

/-- The **halving** on traces: halving the depth sends a trace `a` to `√(2 + a)`. -/
noncomputable def halve (a : ℝ) : ℝ := Real.sqrt (2 + a)

theorem halve_nonneg (a : ℝ) : 0 ≤ halve a := Real.sqrt_nonneg _

theorem halve_sq {a : ℝ} (h : -2 ≤ a) : halve a ^ 2 = 2 + a := Real.sq_sqrt (by linarith)

theorem sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **F — the collapsed trace is fixed**: `2`, the bedrock `1` read with its mirror `1⁻¹`. -/
theorem halve_two : halve 2 = 2 ∧ (2 : ℝ) = 1 + 1⁻¹ := by
  refine ⟨?_, by norm_num⟩
  unfold halve
  rw [show (2 : ℝ) + 2 = 4 by norm_num]
  exact sqrt_four

/-- **F — and it is the only fixed point at or above the half-turn's trace.** -/
theorem halve_fixed_iff {a : ℝ} (ha : -2 ≤ a) : halve a = a ↔ a = 2 := by
  constructor
  · intro h
    have h0 : 0 ≤ a := h ▸ halve_nonneg a
    have hsq := halve_sq ha
    rw [h] at hsq
    have hf : (a - 2) * (a + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hf with h1 | h1
    · linarith
    · linarith
  · rintro rfl; exact halve_two.1

/-! ## §2 — the two towers and their seeds -/

/-- The **turning tower**: from the half-turn's trace `−2`, halved. -/
noncomputable def turnTrace : ℕ → ℝ
  | 0 => -2
  | k + 1 => halve (turnTrace k)

/-- The **rung tower**: from the full return's trace `3`, halved. -/
noncomputable def rungTrace : ℕ → ℝ
  | 0 => 3
  | k + 1 => halve (rungTrace k)

theorem turnTrace_succ (k : ℕ) : turnTrace (k + 1) = halve (turnTrace k) := rfl

theorem rungTrace_succ (k : ℕ) : rungTrace (k + 1) = halve (rungTrace k) := rfl

theorem phi_pos : 0 < phi := by linarith [one_lt_phi]

theorem phi_sq_eq : phi ^ 2 = phi + 1 := RET.Convergence.MutualForcingNoSelfMediation.phi_sq'

theorem phi_sq_inv : (phi ^ 2)⁻¹ = 3 - phi ^ 2 := by
  apply inv_eq_of_mul_eq_one_right
  linear_combination (1 - phi - phi ^ 2) * phi_sq_eq

/-- **F — the rung seed is the full return's trace**: `3 = φ² + φ⁻²`, the trace of `Mφ²`. -/
theorem the_rung_seed_is_the_full_return :
    rungTrace 0 = phi ^ 2 + (phi ^ 2)⁻¹ ∧
    rungTrace 0 = ((Matrix.trace (RET.Convergence.GL2ZMobiusOrbits.Mφ ^ 2) : ℤ) : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [phi_sq_inv]; simp [rungTrace]
  · rw [RET.Convergence.EulerFormulaReturnAndDiscriminant.trace_three_from_halfTurn]
    simp [rungTrace]

/-- **F — the turning tower stays in `[−2, 2]`.** -/
theorem turnTrace_bounds (k : ℕ) : -2 ≤ turnTrace k ∧ turnTrace k ≤ 2 := by
  induction k with
  | zero => simp [turnTrace]
  | succ k ih =>
      rw [turnTrace_succ]
      refine ⟨by linarith [halve_nonneg (turnTrace k)], ?_⟩
      unfold halve
      calc Real.sqrt (2 + turnTrace k) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
        _ = 2 := sqrt_four

theorem turnTrace_succ_nonneg (k : ℕ) : 0 ≤ turnTrace (k + 1) := halve_nonneg _

theorem one_le_turnTrace (k : ℕ) : 1 ≤ turnTrace (k + 2) := by
  rw [turnTrace_succ]
  unfold halve
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (2 + turnTrace (k + 1)) :=
        Real.sqrt_le_sqrt (by linarith [turnTrace_succ_nonneg k])

theorem turnTrace_succ_sq (k : ℕ) : turnTrace (k + 1) ^ 2 = 2 + turnTrace k :=
  halve_sq (turnTrace_bounds k).1

/-- **F — the rung tower stays in `(2, 3]`.** -/
theorem rungTrace_bounds (k : ℕ) : 2 < rungTrace k ∧ rungTrace k ≤ 3 := by
  induction k with
  | zero => simp [rungTrace]; norm_num
  | succ k ih =>
      rw [rungTrace_succ]
      unfold halve
      refine ⟨?_, ?_⟩
      · calc (2 : ℝ) = Real.sqrt 4 := sqrt_four.symm
          _ < Real.sqrt (2 + rungTrace k) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      · calc Real.sqrt (2 + rungTrace k) ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = 3 := Real.sqrt_sq (by norm_num)

theorem rungTrace_succ_sq (k : ℕ) : rungTrace (k + 1) ^ 2 = 2 + rungTrace k :=
  halve_sq (by linarith [(rungTrace_bounds k).1])

/-! ## §3 — the turning depth -/

/-- The **turning chord** at stage `k`: `2ᵏ·√(2 − tₖ)`. -/
noncomputable def turnChord (k : ℕ) : ℝ := 2 ^ k * Real.sqrt (2 - turnTrace k)

/-- The **turning outer bound** at stage `k`: `2·turnChord (k+1) / t_{k+2}`. -/
noncomputable def turnOuter (k : ℕ) : ℝ := 2 * turnChord (k + 1) / turnTrace (k + 2)

theorem turnChord_nonneg (k : ℕ) : 0 ≤ turnChord k := by unfold turnChord; positivity

/-- **F — the turning chords rise.** -/
theorem turnChord_le_succ (k : ℕ) : turnChord k ≤ turnChord (k + 1) := by
  unfold turnChord
  have h1 := (turnTrace_bounds k).1
  have husq := turnTrace_succ_sq k
  have hu2 := (turnTrace_bounds (k + 1)).2
  have key : Real.sqrt (2 - turnTrace k) ≤ 2 * Real.sqrt (2 - turnTrace (k + 1)) := by
    have : Real.sqrt (2 - turnTrace k) ≤ Real.sqrt (4 * (2 - turnTrace (k + 1))) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (turnTrace (k + 1) - 2)])
    rwa [Real.sqrt_mul (by norm_num), sqrt_four] at this
  have hp : (0 : ℝ) ≤ 2 ^ k := by positivity
  calc 2 ^ k * Real.sqrt (2 - turnTrace k)
      ≤ 2 ^ k * (2 * Real.sqrt (2 - turnTrace (k + 1))) := mul_le_mul_of_nonneg_left key hp
    _ = 2 ^ (k + 1) * Real.sqrt (2 - turnTrace (k + 1)) := by ring

theorem turnChord_mono : Monotone turnChord := monotone_nat_of_le_succ turnChord_le_succ

/-- `√(2 − t_{k+1}) = √(2 − t_{k+2}) · t_{k+3}`. -/
theorem sqrt_turn_split (k : ℕ) :
    Real.sqrt (2 - turnTrace (k + 1)) =
      Real.sqrt (2 - turnTrace (k + 2)) * turnTrace (k + 3) := by
  have husq := turnTrace_succ_sq (k + 1)
  have hu2 := (turnTrace_bounds (k + 2)).2
  rw [turnTrace_succ (k + 2)]
  unfold halve
  rw [← Real.sqrt_mul (by linarith)]
  congr 1
  nlinarith [husq]

/-- **F — the turning outer bounds fall.** -/
theorem turnOuter_succ_le (k : ℕ) : turnOuter (k + 1) ≤ turnOuter k := by
  unfold turnOuter turnChord
  have hu1 := one_le_turnTrace k
  have hv1 := one_le_turnTrace (k + 1)
  have hu2 := (turnTrace_bounds (k + 2)).2
  have hvsq := turnTrace_succ_sq (k + 2)
  rw [sqrt_turn_split k, show k + 1 + 1 = k + 2 from rfl, show k + 1 + 2 = k + 3 from rfl]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  set u := turnTrace (k + 2)
  set v := turnTrace (k + 3)
  set c := 2 ^ (k + 1) * Real.sqrt (2 - u) with hc_def
  have hc : 0 ≤ c := by positivity
  calc 2 * (2 ^ (k + 2) * Real.sqrt (2 - u)) * u = 4 * c * u := by rw [hc_def]; ring
    _ ≤ 2 * c * (2 + u) := by nlinarith [mul_nonneg hc (sub_nonneg.2 hu2)]
    _ = 2 * (2 ^ (k + 1) * (Real.sqrt (2 - u) * v)) * v := by rw [hc_def, ← hvsq]; ring

theorem turnOuter_anti : Antitone turnOuter := antitone_nat_of_succ_le turnOuter_succ_le

theorem turnChord_le_turnOuter (k : ℕ) : turnChord (k + 1) ≤ turnOuter k := by
  unfold turnOuter
  have hu1 := one_le_turnTrace k
  have hu2 := (turnTrace_bounds (k + 2)).2
  have hc := turnChord_nonneg (k + 1)
  rw [le_div_iff₀ (by linarith)]
  nlinarith

theorem turnTrace_one : turnTrace 1 = 0 := by
  rw [turnTrace_succ]; unfold halve; simp [turnTrace]

theorem turnTrace_two : turnTrace 2 = Real.sqrt 2 := by
  rw [turnTrace_succ, turnTrace_one]; unfold halve; simp

theorem turnChord_one : turnChord 1 = 2 * Real.sqrt 2 := by
  unfold turnChord; rw [turnTrace_one]; simp

theorem turnOuter_zero : turnOuter 0 = 4 := by
  unfold turnOuter
  rw [turnChord_one, turnTrace_two]
  have : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  norm_num

theorem turnChord_le_four (k : ℕ) : turnChord k ≤ 4 :=
  (turnChord_le_succ k).trans ((turnChord_le_turnOuter k).trans
    (turnOuter_zero ▸ turnOuter_anti (Nat.zero_le k)))

theorem turnChord_bdd : BddAbove (Set.range turnChord) :=
  ⟨4, by rintro _ ⟨k, rfl⟩; exact turnChord_le_four k⟩

/-- The **turning depth**: the supremum of the turning chords. -/
noncomputable def turnDepth : ℝ := ⨆ k, turnChord k

/-- **F — the turning chords tend to the turning depth.** -/
theorem tendsto_turnChord : Tendsto turnChord atTop (𝓝 turnDepth) :=
  tendsto_atTop_ciSup turnChord_mono turnChord_bdd

theorem turnChord_le_turnDepth (k : ℕ) : turnChord k ≤ turnDepth := le_ciSup turnChord_bdd k

/-- **F — every outer bound bounds the turning depth.** -/
theorem turnDepth_le_turnOuter (k : ℕ) : turnDepth ≤ turnOuter k := by
  apply ciSup_le
  intro j
  calc turnChord j ≤ turnChord (j + k + 1) := turnChord_mono (by omega)
    _ ≤ turnOuter (j + k) := turnChord_le_turnOuter (j + k)
    _ ≤ turnOuter k := turnOuter_anti (by omega)

/-- **F — at the first stages: `2√2 ≤ turnDepth ≤ 4`.** -/
theorem turnDepth_first_bracket : 2 * Real.sqrt 2 ≤ turnDepth ∧ turnDepth ≤ 4 :=
  ⟨turnChord_one ▸ turnChord_le_turnDepth 1, turnOuter_zero ▸ turnDepth_le_turnOuter 0⟩

theorem turnDepth_pos : 0 < turnDepth := by
  have := turnDepth_first_bracket.1
  have : 0 < Real.sqrt 2 := by positivity
  linarith

/-! ## §4 — the rung depth -/

/-- The **rung chord** at stage `k`: `2ᵏ·√(rₖ − 2)`. -/
noncomputable def rungChord (k : ℕ) : ℝ := 2 ^ k * Real.sqrt (rungTrace k - 2)

/-- The **rung inner bound** at stage `k`: `2·rungChord k / r_{k+1}`. -/
noncomputable def rungInner (k : ℕ) : ℝ := 2 * rungChord k / rungTrace (k + 1)

theorem rungChord_nonneg (k : ℕ) : 0 ≤ rungChord k := by unfold rungChord; positivity

/-- `√(r_k − 2) = √(r_{k+1} − 2) · r_{k+2}`. -/
theorem sqrt_rung_split (k : ℕ) :
    Real.sqrt (rungTrace k - 2) = Real.sqrt (rungTrace (k + 1) - 2) * rungTrace (k + 2) := by
  have husq := rungTrace_succ_sq k
  have hu := (rungTrace_bounds (k + 1)).1
  rw [rungTrace_succ (k + 1)]
  unfold halve
  rw [← Real.sqrt_mul (by linarith)]
  congr 1
  nlinarith [husq]

/-- **F — the rung chords fall.** -/
theorem rungChord_succ_le (k : ℕ) : rungChord (k + 1) ≤ rungChord k := by
  unfold rungChord
  rw [sqrt_rung_split k]
  have hu := (rungTrace_bounds (k + 1)).1
  have hv : 2 ≤ rungTrace (k + 2) := by
    rw [rungTrace_succ]; unfold halve
    calc (2 : ℝ) = Real.sqrt 4 := sqrt_four.symm
      _ ≤ Real.sqrt (2 + rungTrace (k + 1)) := Real.sqrt_le_sqrt (by linarith)
  have hc : 0 ≤ 2 ^ k * Real.sqrt (rungTrace (k + 1) - 2) := by positivity
  calc 2 ^ (k + 1) * Real.sqrt (rungTrace (k + 1) - 2)
      = 2 ^ k * Real.sqrt (rungTrace (k + 1) - 2) * 2 := by ring
    _ ≤ 2 ^ k * Real.sqrt (rungTrace (k + 1) - 2) * rungTrace (k + 2) :=
        mul_le_mul_of_nonneg_left hv hc
    _ = 2 ^ k * (Real.sqrt (rungTrace (k + 1) - 2) * rungTrace (k + 2)) := by ring

theorem rungChord_anti : Antitone rungChord := antitone_nat_of_succ_le rungChord_succ_le

/-- **F — the rung inner bounds rise.** -/
theorem rungInner_le_succ (k : ℕ) : rungInner k ≤ rungInner (k + 1) := by
  unfold rungInner rungChord
  rw [sqrt_rung_split k]
  have hu := (rungTrace_bounds (k + 1)).1
  have hv := (rungTrace_bounds (k + 2)).1
  have hvsq := rungTrace_succ_sq (k + 1)
  rw [show k + 1 + 1 = k + 2 from rfl]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  set u := rungTrace (k + 1)
  set v := rungTrace (k + 2)
  set c := 2 ^ k * Real.sqrt (u - 2) with hc_def
  have hc : 0 ≤ c := by positivity
  calc 2 * (2 ^ k * (Real.sqrt (u - 2) * v)) * v = 2 * c * (2 + u) := by rw [hc_def, ← hvsq]; ring
    _ ≤ 4 * c * u := by nlinarith [mul_nonneg hc (sub_nonneg.2 hu.le)]
    _ = 2 * (2 ^ (k + 1) * Real.sqrt (u - 2)) * u := by rw [hc_def]; ring

theorem rungInner_mono : Monotone rungInner := monotone_nat_of_le_succ rungInner_le_succ

theorem rungInner_le_rungChord (k : ℕ) : rungInner k ≤ rungChord k := by
  unfold rungInner
  have hu := (rungTrace_bounds (k + 1)).1
  have hc := rungChord_nonneg k
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem rungChord_bdd : BddBelow (Set.range rungChord) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; exact rungChord_nonneg k⟩

/-- The **rung depth**: the infimum of the rung chords. -/
noncomputable def rungDepth : ℝ := ⨅ k, rungChord k

/-- **F — the rung chords tend to the rung depth.** -/
theorem tendsto_rungChord : Tendsto rungChord atTop (𝓝 rungDepth) :=
  tendsto_atTop_ciInf rungChord_anti rungChord_bdd

theorem rungDepth_le_rungChord (k : ℕ) : rungDepth ≤ rungChord k := ciInf_le rungChord_bdd k

/-- **F — every inner bound bounds the rung depth from below.** -/
theorem rungInner_le_rungDepth (k : ℕ) : rungInner k ≤ rungDepth := by
  apply le_ciInf
  intro j
  calc rungInner k ≤ rungInner (j + k) := rungInner_mono (by omega)
    _ ≤ rungChord (j + k) := rungInner_le_rungChord (j + k)
    _ ≤ rungChord j := rungChord_anti (by omega)

theorem rungTrace_one : rungTrace 1 = Real.sqrt 5 := by
  rw [rungTrace_succ]; unfold halve; simp [rungTrace]; norm_num

theorem rungChord_zero : rungChord 0 = 1 := by
  unfold rungChord; simp [rungTrace]; norm_num

theorem rungInner_zero : rungInner 0 = 2 / Real.sqrt 5 := by
  unfold rungInner; rw [rungChord_zero, rungTrace_one]; ring

/-- **F — at the first stages: `2/√5 ≤ rungDepth ≤ 1`.** -/
theorem rungDepth_first_bracket : 2 / Real.sqrt 5 ≤ rungDepth ∧ rungDepth ≤ 1 :=
  ⟨rungInner_zero ▸ rungInner_le_rungDepth 0, rungChord_zero ▸ rungDepth_le_rungChord 0⟩

theorem rungDepth_pos : 0 < rungDepth := by
  have := rungDepth_first_bracket.1
  have : 0 < 2 / Real.sqrt 5 := by positivity
  linarith

/-! ## §5 — the contraction rates and the pitch -/

theorem turnChord_sq (k : ℕ) : turnChord k ^ 2 = 4 ^ k * (2 - turnTrace k) := by
  unfold turnChord
  rw [mul_pow, Real.sq_sqrt (by linarith [(turnTrace_bounds k).2]), ← pow_mul, mul_comm k 2,
    pow_mul]
  norm_num

theorem rungChord_sq (k : ℕ) : rungChord k ^ 2 = 4 ^ k * (rungTrace k - 2) := by
  unfold rungChord
  rw [mul_pow, Real.sq_sqrt (by linarith [(rungTrace_bounds k).1]), ← pow_mul, mul_comm k 2,
    pow_mul]
  norm_num

/-- **F — THE TURNING CONTRACTION: `4ᵏ·(2 − tₖ) → turnDepth²`.** -/
theorem turn_contraction :
    Tendsto (fun k => 4 ^ k * (2 - turnTrace k)) atTop (𝓝 (turnDepth ^ 2)) := by
  have h := tendsto_turnChord.pow 2
  refine h.congr fun k => ?_
  exact turnChord_sq k

/-- **F — THE RUNG CONTRACTION: `4ᵏ·(rₖ − 2) → rungDepth²`.** -/
theorem rung_contraction :
    Tendsto (fun k => 4 ^ k * (rungTrace k - 2)) atTop (𝓝 (rungDepth ^ 2)) := by
  have h := tendsto_rungChord.pow 2
  refine h.congr fun k => ?_
  exact rungChord_sq k

theorem quarter_pow_tendsto : Tendsto (fun k : ℕ => (1 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- **F — the turning tower tends to the collapsed trace `2`.** -/
theorem turnTrace_tendsto_two : Tendsto turnTrace atTop (𝓝 2) := by
  have h := (turn_contraction.mul quarter_pow_tendsto)
  rw [mul_zero] at h
  have h2 : Tendsto (fun k => 2 - 4 ^ k * (2 - turnTrace k) * (1 / 4 : ℝ) ^ k) atTop (𝓝 (2 - 0)) :=
    tendsto_const_nhds.sub h
  rw [sub_zero] at h2
  refine h2.congr fun k => ?_
  have : (4 : ℝ) ^ k * (1 / 4) ^ k = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(2 - turnTrace k)) * this

/-- **F — the rung tower tends to the collapsed trace `2`.** -/
theorem rungTrace_tendsto_two : Tendsto rungTrace atTop (𝓝 2) := by
  have h := (rung_contraction.mul quarter_pow_tendsto)
  rw [mul_zero] at h
  have h2 : Tendsto (fun k => 2 + 4 ^ k * (rungTrace k - 2) * (1 / 4 : ℝ) ^ k) atTop (𝓝 (2 + 0)) :=
    tendsto_const_nhds.add h
  rw [add_zero] at h2
  refine h2.congr fun k => ?_
  have : (4 : ℝ) ^ k * (1 / 4) ^ k = 1 := by rw [← mul_pow]; norm_num
  linear_combination (rungTrace k - 2) * this

/-- The **native pitch**: twice the turning depth over the rung depth. -/
noncomputable def nativePitch : ℝ := 2 * turnDepth / rungDepth

/-- **F — the two quanta close the turn**: `nativePitch · rungDepth = 2 · turnDepth`. -/
theorem nativePitch_weld : nativePitch * rungDepth = 2 * turnDepth := by
  unfold nativePitch
  field_simp [rungDepth_pos.ne']

/-- **F — THE TOWERS' RATIO IS THE PITCH.** Twice the square root of the ratio of the two towers'
distances from `2`, at equal halving depth, tends to the native pitch. -/
theorem the_towers_ratio_is_the_pitch :
    Tendsto (fun k => 2 * Real.sqrt ((2 - turnTrace k) / (rungTrace k - 2))) atTop
      (𝓝 nativePitch) := by
  have h := (tendsto_turnChord.div tendsto_rungChord rungDepth_pos.ne').const_mul 2
  unfold nativePitch
  rw [show 2 * turnDepth / rungDepth = 2 * (turnDepth / rungDepth) by ring]
  refine h.congr fun k => ?_
  show 2 * (turnChord k / rungChord k) = 2 * Real.sqrt ((2 - turnTrace k) / (rungTrace k - 2))
  unfold turnChord rungChord
  rw [Real.sqrt_div' _ (by linarith [(rungTrace_bounds k).1])]
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp

/-! ## §6 — the forward-branch square root and the Briggs logarithm -/

/-- The **forward-branch square root**: real part `√((‖w‖ + Re w)/2)`, imaginary part
`±√((‖w‖ − Re w)/2)`, the sign `+` exactly when `Im w ≥ 0`. -/
noncomputable def fsqrt (w : ℂ) : ℂ :=
  ⟨Real.sqrt ((‖w‖ + w.re) / 2), (if 0 ≤ w.im then 1 else -1) * Real.sqrt ((‖w‖ - w.re) / 2)⟩

theorem fsqrt_re (w : ℂ) : (fsqrt w).re = Real.sqrt ((‖w‖ + w.re) / 2) := rfl

theorem fsqrt_im (w : ℂ) :
    (fsqrt w).im = (if 0 ≤ w.im then 1 else -1) * Real.sqrt ((‖w‖ - w.re) / 2) := rfl

theorem norm_sq_parts (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- **F — it is a square root.** -/
theorem fsqrt_mul_self (w : ℂ) : fsqrt w * fsqrt w = w := by
  have hn := norm_sq_parts w
  have ha : 0 ≤ (‖w‖ + w.re) / 2 := by
    have := neg_abs_le w.re; have := Complex.abs_re_le_norm w; linarith
  have hb : 0 ≤ (‖w‖ - w.re) / 2 := by
    have := le_abs_self w.re; have := Complex.abs_re_le_norm w; linarith
  have hab : Real.sqrt ((‖w‖ + w.re) / 2) * Real.sqrt ((‖w‖ - w.re) / 2) = |w.im| / 2 := by
    rw [← Real.sqrt_mul ha]
    have : (‖w‖ + w.re) / 2 * ((‖w‖ - w.re) / 2) = (|w.im| / 2) ^ 2 := by
      rw [div_pow, sq_abs]; linear_combination (1 / 4 : ℝ) * hn
    rw [this, Real.sqrt_sq (by positivity)]
  have h1 := Real.mul_self_sqrt ha
  have h2 := Real.mul_self_sqrt hb
  apply Complex.ext
  · rw [Complex.mul_re, fsqrt_re, fsqrt_im]
    split_ifs <;> nlinarith [h1, h2]
  · rw [Complex.mul_im, fsqrt_re, fsqrt_im]
    split_ifs with h
    · rw [abs_of_nonneg h] at hab; linear_combination 2 * hab
    · rw [abs_of_neg (not_le.mp h)] at hab; linear_combination (-2) * hab

theorem fsqrt_re_nonneg (w : ℂ) : 0 ≤ (fsqrt w).re := Real.sqrt_nonneg _

theorem fsqrt_im_nonneg {w : ℂ} (h : 0 ≤ w.im) : 0 ≤ (fsqrt w).im := by
  rw [fsqrt_im, if_pos h, one_mul]; exact Real.sqrt_nonneg _

/-- **F — on the closed upper half-plane it is the only square root in the closed first quadrant.**
That is the forward side: the root read with non-negative real and imaginary parts. -/
theorem fsqrt_unique {w z : ℂ} (hw : 0 ≤ w.im) :
    (z * z = w ∧ 0 ≤ z.re ∧ 0 ≤ z.im) ↔ z = fsqrt w := by
  constructor
  · rintro ⟨hz, hre, him⟩
    have hf := fsqrt_mul_self w
    have h0 : (z - fsqrt w) * (z + fsqrt w) = 0 := by linear_combination hz - hf
    rcases mul_eq_zero.mp h0 with h1 | h1
    · linear_combination h1
    · have hzf : z = -fsqrt w := by linear_combination h1
      have hr := fsqrt_re_nonneg w
      have hi := fsqrt_im_nonneg hw
      have hre' : z.re = -(fsqrt w).re := by rw [hzf]; simp
      have him' : z.im = -(fsqrt w).im := by rw [hzf]; simp
      apply Complex.ext <;> linarith
  · rintro rfl
    exact ⟨fsqrt_mul_self w, fsqrt_re_nonneg w, fsqrt_im_nonneg hw⟩

/-- **F — on a non-negative real it is the real square root.** -/
theorem fsqrt_ofReal {x : ℝ} (hx : 0 ≤ x) : fsqrt (x : ℂ) = ((Real.sqrt x : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [fsqrt_re, Complex.norm_of_nonneg hx, Complex.ofReal_re, Complex.ofReal_re]
    congr 1; ring
  · rw [fsqrt_im, Complex.norm_of_nonneg hx, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_im, if_pos le_rfl]
    simp

/-- **F — it commutes with a positive real scale.** -/
theorem fsqrt_ofReal_mul {c : ℝ} (hc : 0 < c) (w : ℂ) :
    fsqrt ((c : ℂ) * w) = ((Real.sqrt c : ℝ) : ℂ) * fsqrt w := by
  have hnorm : ‖(c : ℂ) * w‖ = c * ‖w‖ := by rw [norm_mul, Complex.norm_of_nonneg hc.le]
  apply Complex.ext
  · show Real.sqrt ((‖(c : ℂ) * w‖ + ((c : ℂ) * w).re) / 2) =
      (((Real.sqrt c : ℝ) : ℂ) * fsqrt w).re
    rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, fsqrt_re, hnorm,
      show (c * ‖w‖ + c * w.re) / 2 = c * ((‖w‖ + w.re) / 2) by ring, Real.sqrt_mul hc.le]
  · show (if 0 ≤ ((c : ℂ) * w).im then (1 : ℝ) else -1) *
        Real.sqrt ((‖(c : ℂ) * w‖ - ((c : ℂ) * w).re) / 2) = (((Real.sqrt c : ℝ) : ℂ) * fsqrt w).im
    rw [Complex.im_ofReal_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, fsqrt_im, hnorm,
      show (c * ‖w‖ - c * w.re) / 2 = c * ((‖w‖ - w.re) / 2) by ring, Real.sqrt_mul hc.le]
    simp only [mul_nonneg_iff_of_pos_left hc]
    split_ifs <;> ring

/-- The **Briggs stage** of `z` at depth `k`: `2ᵏ·(fsqrt^[k] z − 1)`. -/
noncomputable def briggsStage (z : ℂ) (k : ℕ) : ℂ := (2 : ℂ) ^ k * (fsqrt^[k] z - 1)

/-- `z` **has Briggs logarithm** `L`: the Briggs stages tend to `L`. -/
def HasBriggsLog (z L : ℂ) : Prop := Tendsto (briggsStage z) atTop (𝓝 L)

/-- **F — the Briggs logarithm is unique.** -/
theorem briggsLog_unique {z L L' : ℂ} (h : HasBriggsLog z L) (h' : HasBriggsLog z L') : L = L' :=
  tendsto_nhds_unique h h'

theorem two_pow_complex (k : ℕ) : (2 : ℂ) ^ k = (((2 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl

/-! ## §7 — the three readings -/

/-! ### the half-turn -/

/-- The **turning root** at depth `k`: `(tₖ + i·√(4 − tₖ²))/2`. -/
noncomputable def turnRoot (k : ℕ) : ℂ :=
  ⟨turnTrace k / 2, Real.sqrt (4 - turnTrace k ^ 2) / 2⟩

theorem four_sub_sq_nonneg (k : ℕ) : 0 ≤ 4 - turnTrace k ^ 2 := by
  obtain ⟨h1, h2⟩ := turnTrace_bounds k; nlinarith

theorem turnRoot_norm (k : ℕ) : ‖turnRoot k‖ = 1 := by
  have h := four_sub_sq_nonneg k
  rw [Complex.norm_def, Complex.normSq_apply]
  show Real.sqrt (turnTrace k / 2 * (turnTrace k / 2) +
    Real.sqrt (4 - turnTrace k ^ 2) / 2 * (Real.sqrt (4 - turnTrace k ^ 2) / 2)) = 1
  have hs := Real.mul_self_sqrt h
  rw [show turnTrace k / 2 * (turnTrace k / 2) +
    Real.sqrt (4 - turnTrace k ^ 2) / 2 * (Real.sqrt (4 - turnTrace k ^ 2) / 2) = 1 by
      nlinarith [hs]]
  exact Real.sqrt_one

/-- **F — the forward root of a turning root is the next turning root.** -/
theorem fsqrt_turnRoot (k : ℕ) : fsqrt (turnRoot k) = turnRoot (k + 1) := by
  obtain ⟨h1, h2⟩ := turnTrace_bounds k
  have hu := turnTrace_succ_sq k
  apply Complex.ext
  · rw [fsqrt_re, turnRoot_norm]
    show Real.sqrt ((1 + turnTrace k / 2) / 2) = turnTrace (k + 1) / 2
    rw [turnTrace_succ, show (1 + turnTrace k / 2) / 2 = (2 + turnTrace k) / 4 by ring,
      Real.sqrt_div' _ (by norm_num), sqrt_four]
    rfl
  · rw [fsqrt_im, turnRoot_norm]
    show (if 0 ≤ Real.sqrt (4 - turnTrace k ^ 2) / 2 then (1 : ℝ) else -1) *
        Real.sqrt ((1 - turnTrace k / 2) / 2) = Real.sqrt (4 - turnTrace (k + 1) ^ 2) / 2
    rw [if_pos (by positivity), one_mul, hu,
      show (1 - turnTrace k / 2) / 2 = (2 - turnTrace k) / 4 by ring,
      show 4 - (2 + turnTrace k) = 2 - turnTrace k by ring,
      Real.sqrt_div' _ (by norm_num), sqrt_four]

theorem turnRoot_zero : turnRoot 0 = -1 := by
  apply Complex.ext <;> norm_num [turnRoot, turnTrace]

/-- **F — the forward roots of the half-turn are the turning roots.** -/
theorem fsqrt_iterate_neg_one (k : ℕ) : fsqrt^[k] (-1) = turnRoot k := by
  induction k with
  | zero => exact turnRoot_zero.symm
  | succ k ih => rw [Function.iterate_succ_apply', ih, fsqrt_turnRoot]

/-- The real and imaginary parts of the half-turn's Briggs stage. -/
theorem briggsStage_neg_one (k : ℕ) :
    briggsStage (-1) k =
      ((-(turnChord k ^ 2 * (1 / 2 : ℝ) ^ k) / 2 : ℝ) : ℂ) +
        ((turnChord k * turnTrace (k + 1) / 2 : ℝ) : ℂ) * Complex.I := by
  unfold briggsStage
  rw [fsqrt_iterate_neg_one, two_pow_complex]
  have hsq := turnChord_sq k
  have hsplit : Real.sqrt (4 - turnTrace k ^ 2) =
      Real.sqrt (2 - turnTrace k) * turnTrace (k + 1) := by
    obtain ⟨h1, h2⟩ := turnTrace_bounds k
    rw [turnTrace_succ]; unfold halve
    rw [← Real.sqrt_mul (by linarith)]
    congr 1; ring
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re,
      Complex.one_re]
    show (2 : ℝ) ^ k * (turnTrace k / 2 - 1) = _
    rw [hsq]
    have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num, div_pow, one_pow]
    field_simp
    ring
  · rw [Complex.im_ofReal_mul, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im,
      Complex.one_im]
    show (2 : ℝ) ^ k * (Real.sqrt (4 - turnTrace k ^ 2) / 2 - 0) = _
    rw [hsplit]
    unfold turnChord
    ring

theorem half_pow_tendsto : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem ofReal_tendsto {f : ℕ → ℝ} {a : ℝ} (h : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun k => (f k : ℂ)) atTop (𝓝 (a : ℂ)) :=
  (Complex.continuous_ofReal.tendsto a).comp h

/-- **F — THE BRIGGS LOGARITHM READS THE HALF-TURN AT THE TURNING DEPTH.** -/
theorem briggs_reads_the_half_turn : HasBriggsLog (-1) ((turnDepth : ℂ) * Complex.I) := by
  have hre : Tendsto (fun k => -(turnChord k ^ 2 * (1 / 2 : ℝ) ^ k) / 2) atTop (𝓝 0) := by
    have := ((tendsto_turnChord.pow 2).mul half_pow_tendsto).neg.div_const 2
    simpa using this
  have him : Tendsto (fun k => turnChord k * turnTrace (k + 1) / 2) atTop (𝓝 turnDepth) := by
    have h1 : Tendsto (fun k => turnTrace (k + 1)) atTop (𝓝 2) :=
      turnTrace_tendsto_two.comp (tendsto_add_atTop_nat 1)
    have := (tendsto_turnChord.mul h1).div_const 2
    simpa using this
  have h := (ofReal_tendsto hre).add ((ofReal_tendsto him).mul_const Complex.I)
  rw [Complex.ofReal_zero, zero_add] at h
  unfold HasBriggsLog
  exact h.congr fun k => (briggsStage_neg_one k).symm

/-! ### the full return -/

/-- The **rung roots**: `φ²` and its forward square roots. -/
noncomputable def rungRoot : ℕ → ℝ
  | 0 => phi ^ 2
  | k + 1 => Real.sqrt (rungRoot k)

theorem rungRoot_succ (k : ℕ) : rungRoot (k + 1) = Real.sqrt (rungRoot k) := rfl

theorem one_le_rungRoot (k : ℕ) : 1 ≤ rungRoot k := by
  induction k with
  | zero => show 1 ≤ phi ^ 2; nlinarith [one_lt_phi]
  | succ k ih =>
      rw [rungRoot_succ]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (rungRoot k) := Real.sqrt_le_sqrt ih

theorem rungRoot_pos (k : ℕ) : 0 < rungRoot k := by linarith [one_le_rungRoot k]

theorem rungRoot_succ_sq (k : ℕ) : rungRoot (k + 1) ^ 2 = rungRoot k :=
  Real.sq_sqrt (rungRoot_pos k).le

/-- **F — the forward roots of the full return are the rung roots.** -/
theorem fsqrt_iterate_phi_sq (k : ℕ) :
    fsqrt^[k] (((phi ^ 2 : ℝ)) : ℂ) = ((rungRoot k : ℝ) : ℂ) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, fsqrt_ofReal (rungRoot_pos k).le]; rfl

/-- **F — the rung tower is the trace of the rung roots**: `rₖ = uₖ + uₖ⁻¹`. -/
theorem rungTrace_eq (k : ℕ) : rungTrace k = rungRoot k + (rungRoot k)⁻¹ := by
  induction k with
  | zero => exact the_rung_seed_is_the_full_return.1
  | succ k ih =>
      rw [rungTrace_succ, ih]
      unfold halve
      have hs := rungRoot_succ_sq k
      have hpos := rungRoot_pos (k + 1)
      rw [← hs]
      have hne : rungRoot (k + 1) ≠ 0 := hpos.ne'
      rw [show 2 + (rungRoot (k + 1) ^ 2 + (rungRoot (k + 1) ^ 2)⁻¹) =
          (rungRoot (k + 1) + (rungRoot (k + 1))⁻¹) ^ 2 by field_simp; ring]
      exact Real.sqrt_sq (by positivity)

/-- **F — the rung stage is the rung chord times the next rung root.** -/
theorem rung_stage_eq (k : ℕ) :
    (2 : ℝ) ^ k * (rungRoot k - 1) = rungChord k * rungRoot (k + 1) := by
  unfold rungChord
  have hs := rungRoot_succ_sq k
  have h1 := one_le_rungRoot (k + 1)
  have hpos := rungRoot_pos (k + 1)
  have hsq : Real.sqrt (rungTrace k - 2) = (rungRoot k - 1) / rungRoot (k + 1) := by
    rw [rungTrace_eq, ← hs]
    rw [show rungRoot (k + 1) ^ 2 + (rungRoot (k + 1) ^ 2)⁻¹ - 2 =
        ((rungRoot (k + 1) ^ 2 - 1) / rungRoot (k + 1)) ^ 2 by field_simp; ring]
    apply Real.sqrt_sq
    apply div_nonneg _ hpos.le
    nlinarith
  rw [hsq]
  field_simp

/-- **F — each forward root halves the rung root's excess over the bedrock, at least.** -/
theorem rungRoot_excess_le (k : ℕ) : rungRoot k - 1 ≤ (phi ^ 2 - 1) * (1 / 2) ^ k := by
  induction k with
  | zero => simp [rungRoot]
  | succ k ih =>
      have hs := rungRoot_succ_sq k
      have h1 := one_le_rungRoot (k + 1)
      have hstep : rungRoot (k + 1) - 1 ≤ (rungRoot k - 1) / 2 := by
        rw [← hs]; nlinarith [sq_nonneg (rungRoot (k + 1) - 1)]
      rw [pow_succ (1 / 2 : ℝ) k]
      nlinarith

/-- **F — the rung roots tend to the bedrock `1`.** -/
theorem rungRoot_tendsto_one : Tendsto rungRoot atTop (𝓝 1) := by
  have hup : Tendsto (fun k => 1 + (phi ^ 2 - 1) * (1 / 2 : ℝ) ^ k) atTop (𝓝 (1 + (phi ^ 2 - 1) * 0)) :=
    tendsto_const_nhds.add (half_pow_tendsto.const_mul _)
  rw [mul_zero, add_zero] at hup
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun k => one_le_rungRoot k) (fun k => by linarith [rungRoot_excess_le k])

/-- The **rung stage**, real: `2ᵏ·(uₖ − 1)`. -/
noncomputable def rungStage (k : ℕ) : ℝ := (2 : ℝ) ^ k * (rungRoot k - 1)

/-- **F — the rung stages tend to the rung depth.** -/
theorem tendsto_rungStage : Tendsto rungStage atTop (𝓝 rungDepth) := by
  have h := tendsto_rungChord.mul (rungRoot_tendsto_one.comp (tendsto_add_atTop_nat 1))
  rw [mul_one] at h
  exact h.congr fun k => (rung_stage_eq k).symm

/-- **F — THE BRIGGS LOGARITHM READS THE FULL RETURN AT THE RUNG DEPTH.** -/
theorem briggs_reads_the_full_return :
    HasBriggsLog (((phi ^ 2 : ℝ)) : ℂ) ((rungDepth : ℝ) : ℂ) := by
  unfold HasBriggsLog
  refine (ofReal_tendsto tendsto_rungStage).congr fun k => ?_
  unfold briggsStage rungStage
  rw [fsqrt_iterate_phi_sq, two_pow_complex]
  push_cast
  ring

/-! ### the outward leg -/

theorem rungRoot_one : rungRoot 1 = phi := by
  rw [rungRoot_succ]; exact Real.sqrt_sq phi_pos.le

/-- **F — the forward roots of the outward leg `−φ` are the rung roots times the turning roots.** -/
theorem fsqrt_iterate_neg_phi (k : ℕ) :
    fsqrt^[k] (-(phi : ℂ)) = ((rungRoot (k + 1) : ℝ) : ℂ) * turnRoot k := by
  induction k with
  | zero => rw [rungRoot_one, turnRoot_zero]; simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, fsqrt_ofReal_mul (rungRoot_pos (k + 1)), fsqrt_turnRoot]
      rfl

/-- **F — THE HALF LEG IS THE TWO MEDIATORS.** The forward root of the outward leg `−φ` is
`i · √φ = i · scaleAddress ¼`: the quarter-turn (`MutualForcingNoSelfMediation.radial_mediator_is_quarter_turn`)
times the quarter-systole (`MutualForcingNoSelfMediation.isometric_mediator_is_quarter_systole`). -/
theorem the_half_leg_is_the_two_mediators :
    fsqrt (-(phi : ℂ)) = Complex.I * ((scaleAddress (1 / 4) : ℝ) : ℂ) := by
  have h := fsqrt_iterate_neg_phi 1
  simp only [Function.iterate_one] at h
  rw [h, ← RET.Convergence.MutualForcingNoSelfMediation.isometric_mediator_is_quarter_systole]
  have hr : rungRoot 2 = Real.sqrt phi := by rw [rungRoot_succ, rungRoot_one]
  have ht : turnRoot 1 = Complex.I := by
    apply Complex.ext
    · show turnTrace 1 / 2 = 0; rw [turnTrace_one]; norm_num
    · show Real.sqrt (4 - turnTrace 1 ^ 2) / 2 = 1
      rw [turnTrace_one]; norm_num [sqrt_four]
  rw [hr, ht]; ring

/-- **F — THE BRIGGS LOGARITHM READS THE OUTWARD LEG AT HALF THE RUNG DEPTH PLUS THE TURNING DEPTH.** -/
theorem briggs_reads_the_outward_leg :
    HasBriggsLog (-(phi : ℂ)) (((rungDepth / 2 : ℝ) : ℂ) + (turnDepth : ℂ) * Complex.I) := by
  have hturn := briggs_reads_the_half_turn
  unfold HasBriggsLog at hturn ⊢
  have hu : Tendsto (fun k => ((rungRoot (k + 1) : ℝ) : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
    ofReal_tendsto (rungRoot_tendsto_one.comp (tendsto_add_atTop_nat 1))
  have hs : Tendsto (fun k => rungStage (k + 1) / 2) atTop (𝓝 (rungDepth / 2)) :=
    (tendsto_rungStage.comp (tendsto_add_atTop_nat 1)).div_const 2
  have h := (hturn.mul hu).add (ofReal_tendsto hs)
  rw [Complex.ofReal_one, mul_one, add_comm] at h
  refine h.congr fun k => ?_
  unfold briggsStage rungStage
  rw [fsqrt_iterate_neg_phi, fsqrt_iterate_neg_one, two_pow_complex]
  push_cast
  ring

/-! ## §8 — the convergent shadows -/

/-- **F — the turning tower, shifted by one, is Mathlib's `sqrtTwoAddSeries 0`.** -/
theorem turnTrace_succ_eq_series (n : ℕ) : turnTrace (n + 1) = Real.sqrtTwoAddSeries 0 n := by
  induction n with
  | zero => rw [turnTrace_one, Real.sqrtTwoAddSeries_zero]
  | succ n ih => rw [turnTrace_succ, ih]; rfl

/-- **F (shadow) — the turning depth is `π`**, by Mathlib's polygon bounds
`Real.pi_gt_sqrtTwoAddSeries` and `Real.pi_lt_sqrtTwoAddSeries`, which bracket the turning chords. -/
theorem turnDepth_eq_pi : turnDepth = Real.pi := by
  have hc : ∀ n, turnChord (n + 1) = 2 ^ (n + 1) * Real.sqrt (2 - Real.sqrtTwoAddSeries 0 n) := by
    intro n; unfold turnChord; rw [turnTrace_succ_eq_series]
  have h4 : Tendsto (fun n : ℕ => (1 : ℝ) / 4 ^ n) atTop (𝓝 0) :=
    quarter_pow_tendsto.congr fun n => one_div_pow (4 : ℝ) n
  have hlo : Tendsto (fun n : ℕ => Real.pi - 1 / 4 ^ n) atTop (𝓝 Real.pi) := by
    simpa using (tendsto_const_nhds (x := Real.pi)).sub h4
  have hsq : Tendsto (fun n => turnChord (n + 1)) atTop (𝓝 Real.pi) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
      (fun n => by
        show Real.pi - 1 / 4 ^ n ≤ turnChord (n + 1)
        have := Real.pi_lt_sqrtTwoAddSeries n; rw [hc]; linarith)
      (fun n => by
        show turnChord (n + 1) ≤ Real.pi
        have := Real.pi_gt_sqrtTwoAddSeries n; rw [hc]; linarith)
  exact tendsto_nhds_unique (tendsto_turnChord.comp (tendsto_add_atTop_nat 1)) hsq

/-- **F (shadow) — the rung roots are `exp(systole/2ᵏ)`.** -/
theorem rungRoot_eq_exp (k : ℕ) : rungRoot k = Real.exp (systole / 2 ^ k) := by
  induction k with
  | zero =>
      show phi ^ 2 = Real.exp (systole / 2 ^ 0)
      rw [pow_zero, div_one]
      unfold systole
      rw [show 2 * Real.log phi = Real.log (phi ^ 2) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (pow_pos phi_pos 2)]
  | succ k ih =>
      rw [rungRoot_succ, ih,
        show systole / 2 ^ k = systole / 2 ^ (k + 1) + systole / 2 ^ (k + 1) by
          rw [pow_succ]; field_simp; ring,
        Real.exp_add]
      exact Real.sqrt_mul_self (Real.exp_pos _).le

/-- **F (shadow) — the rung stages tend to the systole.** -/
theorem tendsto_rungStage_systole : Tendsto rungStage atTop (𝓝 systole) := by
  have hx : Tendsto (fun k : ℕ => systole / 2 ^ k) atTop (𝓝 0) := by
    have := half_pow_tendsto.const_mul systole
    rw [mul_zero] at this
    exact this.congr fun k => by rw [one_div_pow]; ring
  have hup : Tendsto (fun k : ℕ => systole * Real.exp (systole / 2 ^ k)) atTop (𝓝 systole) := by
    have := ((Real.continuous_exp.tendsto 0).comp hx).const_mul systole
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun k => ?_) (fun k => ?_)
  · show systole ≤ rungStage k
    unfold rungStage
    rw [rungRoot_eq_exp]
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    have hs : systole = 2 ^ k * (systole / 2 ^ k) := by field_simp
    have he := Real.add_one_le_exp (systole / 2 ^ k)
    calc systole = 2 ^ k * (systole / 2 ^ k) := hs
      _ ≤ 2 ^ k * (Real.exp (systole / 2 ^ k) - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) h2.le
  · show rungStage k ≤ systole * Real.exp (systole / 2 ^ k)
    unfold rungStage
    rw [rungRoot_eq_exp]
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    have hs : systole = 2 ^ k * (systole / 2 ^ k) := by field_simp
    set x := systole / 2 ^ k
    have h1 := Real.add_one_le_exp (-x)
    have hex := Real.exp_pos x
    have hprod : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have hbound : Real.exp x - 1 ≤ x * Real.exp x := by
      nlinarith [mul_le_mul_of_nonneg_right h1 hex.le]
    calc 2 ^ k * (Real.exp x - 1) ≤ 2 ^ k * (x * Real.exp x) :=
          mul_le_mul_of_nonneg_left hbound h2.le
      _ = (2 ^ k * x) * Real.exp x := by ring
      _ = systole * Real.exp x := by rw [← hs]

/-- **F (shadow) — the rung depth is the systole `2 log φ`.** -/
theorem rungDepth_eq_systole : rungDepth = systole :=
  tendsto_nhds_unique tendsto_rungStage tendsto_rungStage_systole

/-- **F (shadow) — the native pitch is the shipped pitch `π / log φ`.** -/
theorem nativePitch_eq_pitch :
    nativePitch = RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.pitch := by
  unfold nativePitch RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.pitch
  rw [turnDepth_eq_pi, rungDepth_eq_systole]
  unfold systole
  have := RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.log_phi_ne_zero
  field_simp

/-- **F (shadow) — `Log(−1) = iπ`.** -/
theorem the_half_turn_reads_pi : HasBriggsLog (-1) ((Real.pi : ℂ) * Complex.I) := by
  have h := briggs_reads_the_half_turn
  rwa [turnDepth_eq_pi] at h

/-- **F (shadow) — `Log(φ²) = systole`.** -/
theorem the_full_return_reads_the_systole :
    HasBriggsLog (((phi ^ 2 : ℝ)) : ℂ) ((systole : ℝ) : ℂ) := by
  have h := briggs_reads_the_full_return
  rwa [rungDepth_eq_systole] at h

/-- **F (shadow) — `Log(−φ) = log φ + iπ`.** -/
theorem the_outward_leg_reads_log_phi_and_pi :
    HasBriggsLog (-(phi : ℂ)) (((Real.log phi : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I) := by
  have h := briggs_reads_the_outward_leg
  rw [rungDepth_eq_systole, turnDepth_eq_pi] at h
  have hs : systole / 2 = Real.log phi := by unfold systole; ring
  rwa [hs] at h

/-- **F (shadow) — the Briggs logarithm agrees with `Complex.log` at the half-turn and the full
return.** -/
theorem briggs_agrees_with_complex_log :
    HasBriggsLog (-1) (Complex.log (-1)) ∧
    HasBriggsLog (((phi ^ 2 : ℝ)) : ℂ) (Complex.log (((phi ^ 2 : ℝ)) : ℂ)) := by
  refine ⟨?_, ?_⟩
  · rw [Complex.log_neg_one]; exact the_half_turn_reads_pi
  · rw [← Complex.ofReal_log (pow_pos phi_pos 2).le]
    have hs : Real.log (phi ^ 2) = systole := by
      unfold systole; rw [Real.log_pow]; push_cast; ring
    rw [hs]
    exact the_full_return_reads_the_systole

/-! ## §9 — capstone -/

/-- **F (capstone) — the halving towers read the half-turn and the rung.**

(i) The halving `a ↦ √(2 + a)` fixes `2` and nothing else at or above `−2`; the turning tower starts at
the trace of the forced half-step, the rung tower at the trace `3` of the full return `Mφ²`.
(ii) The turning chords rise to `turnDepth` and every outer bound lies above it; the rung chords fall to
`rungDepth` and every inner bound lies below it; `2√2 ≤ turnDepth ≤ 4`, `2/√5 ≤ rungDepth ≤ 1`.
(iii) `4ᵏ·(2 − tₖ) → turnDepth²`, `4ᵏ·(rₖ − 2) → rungDepth²`, and `2·√((2 − tₖ)/(rₖ − 2)) → nativePitch`,
with `nativePitch · rungDepth = 2·turnDepth`.
(iv) The forward-branch Briggs logarithm reads `−1` as `turnDepth · i`, `φ²` as `rungDepth`, and `−φ` as
`rungDepth/2 + turnDepth · i`; the first forward root of `−φ` is `i · scaleAddress ¼`.
(v) Shadows: `turnDepth = π`, `rungDepth = systole`, `nativePitch = pitch`. -/
theorem the_halving_towers_read_the_half_turn_and_the_rung :
    (halve 2 = 2 ∧ ∀ a, -2 ≤ a → (halve a = a ↔ a = 2)) ∧
    (rungTrace 0 = ((Matrix.trace (RET.Convergence.GL2ZMobiusOrbits.Mφ ^ 2) : ℤ) : ℝ)) ∧
    (Tendsto turnChord atTop (𝓝 turnDepth) ∧ ∀ k, turnDepth ≤ turnOuter k) ∧
    (Tendsto rungChord atTop (𝓝 rungDepth) ∧ ∀ k, rungInner k ≤ rungDepth) ∧
    (2 * Real.sqrt 2 ≤ turnDepth ∧ turnDepth ≤ 4) ∧
    (2 / Real.sqrt 5 ≤ rungDepth ∧ rungDepth ≤ 1) ∧
    Tendsto (fun k => 4 ^ k * (2 - turnTrace k)) atTop (𝓝 (turnDepth ^ 2)) ∧
    Tendsto (fun k => 4 ^ k * (rungTrace k - 2)) atTop (𝓝 (rungDepth ^ 2)) ∧
    Tendsto (fun k => 2 * Real.sqrt ((2 - turnTrace k) / (rungTrace k - 2))) atTop
      (𝓝 nativePitch) ∧
    nativePitch * rungDepth = 2 * turnDepth ∧
    HasBriggsLog (-1) ((turnDepth : ℂ) * Complex.I) ∧
    HasBriggsLog (((phi ^ 2 : ℝ)) : ℂ) ((rungDepth : ℝ) : ℂ) ∧
    HasBriggsLog (-(phi : ℂ)) (((rungDepth / 2 : ℝ) : ℂ) + (turnDepth : ℂ) * Complex.I) ∧
    fsqrt (-(phi : ℂ)) = Complex.I * ((scaleAddress (1 / 4) : ℝ) : ℂ) ∧
    turnDepth = Real.pi ∧ rungDepth = systole ∧
    nativePitch = RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.pitch :=
  ⟨⟨halve_two.1, fun _ ha => halve_fixed_iff ha⟩,
   the_rung_seed_is_the_full_return.2,
   ⟨tendsto_turnChord, turnDepth_le_turnOuter⟩,
   ⟨tendsto_rungChord, rungInner_le_rungDepth⟩,
   turnDepth_first_bracket, rungDepth_first_bracket,
   turn_contraction, rung_contraction, the_towers_ratio_is_the_pitch, nativePitch_weld,
   briggs_reads_the_half_turn, briggs_reads_the_full_return, briggs_reads_the_outward_leg,
   the_half_leg_is_the_two_mediators,
   turnDepth_eq_pi, rungDepth_eq_systole, nativePitch_eq_pitch⟩

/-! ## Axiom footprint -/

#print axioms halve_fixed_iff
#print axioms the_rung_seed_is_the_full_return
#print axioms turnDepth_le_turnOuter
#print axioms rungInner_le_rungDepth
#print axioms turn_contraction
#print axioms rung_contraction
#print axioms the_towers_ratio_is_the_pitch
#print axioms fsqrt_mul_self
#print axioms fsqrt_unique
#print axioms briggs_reads_the_half_turn
#print axioms briggs_reads_the_full_return
#print axioms briggs_reads_the_outward_leg
#print axioms the_half_leg_is_the_two_mediators
#print axioms turnDepth_eq_pi
#print axioms rungDepth_eq_systole
#print axioms nativePitch_eq_pitch
#print axioms the_outward_leg_reads_log_phi_and_pi
#print axioms briggs_agrees_with_complex_log
#print axioms the_halving_towers_read_the_half_turn_and_the_rung

end RET.Convergence.TheHalvingTowersReadTheHalfTurnAndTheRung
