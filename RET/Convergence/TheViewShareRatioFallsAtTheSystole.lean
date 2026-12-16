/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheViewShareRatioFallsAtTheSystole — the ratio of one view's share at depth `d` to its share at
  depth `d'` is the scale ruler at the offset `d' − d`; as `d` advances it falls at the systole times
  itself; the per-view rate's logarithm falls by one leg, `log φ`, per unit depth; and twice the square
  of the depth-rate of `1 − (rate ratio)` is `log φ` times the share ratio's rate of fall

## §1 — the ratios are the ruler at the offset

`perViewRate d = 2√π·φ^{−d}` (`TheDeSitterThreeIsTheAmbientsViewCount.perViewRate_eq`), so the rate
ratio `perViewRate d / perViewRate d'` is `scaleAddress ((d' − d)/2)` (`rateRatio_eq`) and the share
ratio `perViewRate d ² / perViewRate d' ²` is `scaleAddress (d' − d)` (`shareRatio_eq`). The share
ratio is `1` at equal depths (`shareRatio_self`) and below `1` exactly when `d` is past `d'`
(`shareRatio_lt_one_iff`).

## §2 — the rates

As `d` advances the share ratio falls at `systole · shareRatio` (`hasDerivAt_shareRatio`); the per-view
rate's logarithm falls at `log φ`, one leg per unit depth (`hasDerivAt_log_perViewRate`); and
`1 − rateRatio` rises at `log φ · rateRatio` (`hasDerivAt_one_sub_rateRatio`).

## §3 — the doubled square

`2 · (log φ · rateRatio)² = log φ · (systole · shareRatio)` (`twice_sq_rate`): twice the square of the
rate of `1 − rateRatio` is `log φ` times the share ratio's rate of fall. With the view count `3`,
`(log φ / 3) · 2 · systole = systole² / 3 = (4/3)(log φ)²`, and `systole² / 3` is `2/3` of
`systole² / 2` (`the_coefficient_over_the_views`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheDeSitterThreeIsTheAmbientsViewCount
import RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter

namespace RET.Convergence.TheViewShareRatioFallsAtTheSystole

open RET.Convergence.TheDeSitterThreeIsTheAmbientsViewCount
  (perViewRate perViewRate_eq perViewRate_pos views viewCount_real)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole scaleAddress systole_pos one_lt_phi)

/-- The two spellings of `φ` are one definition. -/
theorem phi_eq : RET.Convergence.UnisonAndNDepth.phi = phi := rfl

/-! ## §1 — the ratios are the ruler at the offset -/

/-- The **rate ratio** of depth `d` to depth `d'`. -/
noncomputable def rateRatio (d d' : ℝ) : ℝ := perViewRate d / perViewRate d'

/-- The **share ratio** of depth `d` to depth `d'`. -/
noncomputable def shareRatio (d d' : ℝ) : ℝ := perViewRate d ^ 2 / perViewRate d' ^ 2

/-- **F — the rate ratio is the ruler at half the offset.** -/
theorem rateRatio_eq (d d' : ℝ) : rateRatio d d' = scaleAddress ((d' - d) / 2) := by
  unfold rateRatio scaleAddress
  rw [perViewRate_eq, perViewRate_eq, phi_eq]
  have hc : (0 : ℝ) < 2 * Real.sqrt Real.pi := by positivity
  rw [mul_div_mul_left _ _ hc.ne', ← Real.exp_sub]
  congr 1
  unfold systole; ring

/-- **F — the share ratio is the ruler at the offset.** -/
theorem shareRatio_eq (d d' : ℝ) : shareRatio d d' = scaleAddress (d' - d) := by
  have h : shareRatio d d' = rateRatio d d' ^ 2 := by
    unfold shareRatio rateRatio; rw [div_pow]
  rw [h, rateRatio_eq]
  unfold scaleAddress
  rw [sq, ← Real.exp_add]
  congr 1; ring

/-- **F — at equal depths the share ratio is `1`.** -/
theorem shareRatio_self (d : ℝ) : shareRatio d d = 1 := by
  rw [shareRatio_eq, sub_self]; unfold scaleAddress; simp

/-- **F — it is below `1` exactly when `d` is past `d'`.** -/
theorem shareRatio_lt_one_iff (d d' : ℝ) : shareRatio d d' < 1 ↔ d' < d := by
  rw [shareRatio_eq]
  unfold scaleAddress
  rw [Real.exp_lt_one_iff]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : 0 ≤ systole * (d' - d) := mul_nonneg systole_pos.le (by linarith)
    linarith
  · intro h
    exact mul_neg_of_pos_of_neg systole_pos (by linarith)

/-! ## §2 — the rates -/

/-- **F — THE SHARE RATIO FALLS AT THE SYSTOLE TIMES ITSELF.** -/
theorem hasDerivAt_shareRatio (d d' : ℝ) :
    HasDerivAt (fun x => shareRatio x d') (-(systole * shareRatio d d')) d := by
  have hf : (fun x => shareRatio x d') = fun x => Real.exp (systole * (d' - x)) := by
    funext x; rw [shareRatio_eq]; rfl
  rw [hf, shareRatio_eq]
  have hlin : HasDerivAt (fun x : ℝ => systole * (d' - x)) (-systole) d := by
    have := ((hasDerivAt_id d).const_sub d').const_mul systole
    simpa using this
  have := hlin.exp
  unfold scaleAddress
  convert this using 1
  ring

/-- **F — the per-view rate's logarithm falls by one leg, `log φ`, per unit depth.** -/
theorem hasDerivAt_log_perViewRate (d : ℝ) :
    HasDerivAt (fun x => Real.log (perViewRate x)) (-(Real.log phi)) d := by
  have hc : (2 * Real.sqrt Real.pi) ≠ 0 := by positivity
  have hf : (fun x => Real.log (perViewRate x))
      = fun x => Real.log (2 * Real.sqrt Real.pi) + -x * Real.log phi := by
    funext x
    rw [perViewRate_eq, phi_eq, Real.log_mul hc (Real.exp_pos _).ne', Real.log_exp]
  rw [hf]
  have : HasDerivAt (fun x : ℝ => -x * Real.log phi) (-(Real.log phi)) d := by
    have := ((hasDerivAt_id d).neg).mul_const (Real.log phi)
    simpa using this
  simpa using this.const_add (Real.log (2 * Real.sqrt Real.pi))

/-- **F — `1 − rateRatio` rises at `log φ · rateRatio`.** -/
theorem hasDerivAt_one_sub_rateRatio (d d' : ℝ) :
    HasDerivAt (fun x => 1 - rateRatio x d') (Real.log phi * rateRatio d d') d := by
  have hf : (fun x => 1 - rateRatio x d')
      = fun x => 1 - Real.exp (systole * ((d' - x) / 2)) := by
    funext x; rw [rateRatio_eq]; rfl
  rw [hf, rateRatio_eq]
  have hlin : HasDerivAt (fun x : ℝ => systole * ((d' - x) / 2)) (-(systole / 2)) d := by
    have := (((hasDerivAt_id d).const_sub d').div_const 2).const_mul systole
    convert this using 1; ring
  have := hlin.exp.const_sub 1
  unfold scaleAddress
  convert this using 1
  unfold systole; ring

/-! ## §3 — the doubled square -/

/-- **F — TWICE THE SQUARE OF THE RATE OF `1 − rateRatio` IS `log φ` TIMES THE SHARE RATIO'S RATE OF
FALL.** -/
theorem twice_sq_rate (d d' : ℝ) :
    2 * (Real.log phi * rateRatio d d') ^ 2 = Real.log phi * (systole * shareRatio d d') := by
  have h : shareRatio d d' = rateRatio d d' ^ 2 := by
    unfold shareRatio rateRatio; rw [div_pow]
  rw [h]; unfold systole; ring

/-- **F — over the view count, `log φ · 2 · systole / 3 = systole² / 3 = (4/3)(log φ)²`, which is `2/3`
of `systole² / 2`.** -/
theorem the_coefficient_over_the_views :
    (views.card : ℝ) = 3 ∧
    2 * Real.log phi * systole / views.card = systole ^ 2 / views.card ∧
    systole ^ 2 / views.card = (4 / 3) * Real.log phi ^ 2 ∧
    systole ^ 2 / views.card = (2 / 3) * (systole ^ 2 / 2) := by
  rw [viewCount_real]
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> unfold systole <;> ring

/-! ## §4 — capstone -/

/-- **F (capstone) — the view-share ratio falls at the systole.**
(i) The rate ratio of depth `d` to `d'` is `scaleAddress ((d' − d)/2)` and the share ratio is
`scaleAddress (d' − d)`; the share ratio is `1` at equal depths and below `1` exactly when `d` is past
`d'`.
(ii) As `d` advances the share ratio falls at `systole · shareRatio`, the per-view rate's logarithm
falls at `log φ`, and `1 − rateRatio` rises at `log φ · rateRatio`.
(iii) Twice the square of that rise is `log φ · systole · shareRatio`.
(iv) The view count is `3`, and `systole² / 3 = (4/3)(log φ)² = (2/3)(systole² / 2)`. -/
theorem the_view_share_ratio_falls_at_the_systole :
    (∀ d d' : ℝ, rateRatio d d' = scaleAddress ((d' - d) / 2)) ∧
    (∀ d d' : ℝ, shareRatio d d' = scaleAddress (d' - d)) ∧
    (∀ d : ℝ, shareRatio d d = 1) ∧
    (∀ d d' : ℝ, shareRatio d d' < 1 ↔ d' < d) ∧
    (∀ d d' : ℝ, HasDerivAt (fun x => shareRatio x d') (-(systole * shareRatio d d')) d) ∧
    (∀ d : ℝ, HasDerivAt (fun x => Real.log (perViewRate x)) (-(Real.log phi)) d) ∧
    (∀ d d' : ℝ, HasDerivAt (fun x => 1 - rateRatio x d') (Real.log phi * rateRatio d d') d) ∧
    (∀ d d' : ℝ,
      2 * (Real.log phi * rateRatio d d') ^ 2 = Real.log phi * (systole * shareRatio d d')) ∧
    ((views.card : ℝ) = 3 ∧ systole ^ 2 / views.card = (4 / 3) * Real.log phi ^ 2 ∧
      systole ^ 2 / views.card = (2 / 3) * (systole ^ 2 / 2)) :=
  ⟨rateRatio_eq, shareRatio_eq, shareRatio_self, shareRatio_lt_one_iff, hasDerivAt_shareRatio,
   hasDerivAt_log_perViewRate, hasDerivAt_one_sub_rateRatio, twice_sq_rate,
   ⟨the_coefficient_over_the_views.1, the_coefficient_over_the_views.2.2.1,
    the_coefficient_over_the_views.2.2.2⟩⟩

/-! ## Axiom footprint -/

#print axioms rateRatio_eq
#print axioms shareRatio_eq
#print axioms shareRatio_self
#print axioms shareRatio_lt_one_iff
#print axioms hasDerivAt_shareRatio
#print axioms hasDerivAt_log_perViewRate
#print axioms hasDerivAt_one_sub_rateRatio
#print axioms twice_sq_rate
#print axioms the_coefficient_over_the_views
#print axioms the_view_share_ratio_falls_at_the_systole

end RET.Convergence.TheViewShareRatioFallsAtTheSystole
