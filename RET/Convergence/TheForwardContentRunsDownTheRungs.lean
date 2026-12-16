/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheForwardContentRunsDownTheRungs — the forward content `forwardK = 3π` over the depth-zero cell
  count times the scale ruler at depth `d` is `3π · φ^{−2d}`; one passage divides it by `φ²`; at the
  epoch read from the electron it lies in `(0.7625, 0.78) × 10⁻¹²²`

## §1 — the running

`forwardLambda d := forwardK / (card (Source → Sink) · scaleAddress d)`: the content of
`TheAmbientsContentIsItsViewsClosuresSelfComposed` over the depth-zero cell count
(`TheBareAmbientIsOneCell.nothing_is_one_cell`, one cell) times the ruler's reading at depth `d`. It is
`3π · scaleAddress (−d)` (`forwardLambda_eq`), one passage divides it by `φ²` (`forwardLambda_step`, from
`scaleAddress 1 = φ²`), and after `m` whole passages it is `3π / (φ²)^m` (`forwardLambda_passages`).

## §2 — at the electron-read epoch

`CalibrationPegInvariance.lambdaOfDepth d = 12π · scaleAddress (−d)`, so `forwardLambda d` is one quarter
of it (`forwardLambda_eq_quarter`, a rewriting used for the computation), and at
`dFromElectron planckMass electronMass electronGeneration` the shipped bracket
(`TheElectronReadDepth.lambda_from_electron_tight`) gives `forwardLambda ∈ (0.7625, 0.78) × 10⁻¹²²`
(`forwardLambda_at_the_electron_read_depth`).

## §3 — comparison

`4 · forwardK = universalK` (`comparison_with_universalK`), and the forward value at the electron-read
epoch lies below `2.85 × 10⁻¹²²` (`forward_value_below`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheAmbientsContentIsItsViewsClosuresSelfComposed
import RET.Convergence.TheBareAmbientIsOneCell
import RET.Convergence.TheElectronReadDepth
import Mathlib

namespace RET.Convergence.TheForwardContentRunsDownTheRungs

open Real
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole scaleAddress scaleAddress_pos group_law one_lt_phi)
open RET.Philosophy.PriorityFromInitiality (Source Sink)
open RET.Convergence.TheBareAmbientIsOneCell (nothing_is_one_cell)
open RET.Convergence.TheAmbientsContentIsItsViewsClosuresSelfComposed (forwardK forwardK_eq)
open RET.Foundations.GroundedRoutes.Correspondences.CalibrationPegInvariance (lambdaOfDepth dFromElectron)
open RET.Convergence.TheElectronReadDepth
  (planckMass electronMass electronGeneration lambda_from_electron_tight)
open RET.Convergence.TheDeSitterConstantIsTheAmbientsOwnContent (universalK universalK_eq_12pi)

/-! ## §1 — the running -/

/-- The **forward content per cell** at depth `d`: `forwardK` over the depth-zero cell count times the
ruler's reading at `d`. -/
noncomputable def forwardLambda (d : ℝ) : ℝ :=
  forwardK / ((Fintype.card (Source.{0} → Sink.{0}) : ℝ) * scaleAddress d)

/-- **F — it is `3π · scaleAddress (−d)`.** -/
theorem forwardLambda_eq (d : ℝ) : forwardLambda d = 3 * π * scaleAddress (-d) := by
  unfold forwardLambda
  rw [nothing_is_one_cell, Nat.cast_one, one_mul, forwardK_eq]
  have h : scaleAddress (-d) * scaleAddress d = 1 := by
    rw [← group_law, neg_add_cancel]; unfold scaleAddress; simp
  have hd := scaleAddress_pos d
  field_simp
  linarith [h]

/-- **F — the ruler reads one passage as `φ²`.** -/
theorem scaleAddress_one : scaleAddress 1 = phi ^ 2 := by
  unfold scaleAddress systole
  rw [mul_one, show 2 * Real.log phi = Real.log (phi ^ 2) by rw [Real.log_pow]; norm_num,
    Real.exp_log (by have := one_lt_phi; positivity)]

/-- **F — ONE PASSAGE DIVIDES IT BY `φ²`.** -/
theorem forwardLambda_step (d : ℝ) : forwardLambda (d + 1) = forwardLambda d / phi ^ 2 := by
  have hφ : (0 : ℝ) < phi ^ 2 := by have := one_lt_phi; positivity
  rw [forwardLambda_eq, forwardLambda_eq, show -(d + 1) = -d + -1 by ring, group_law]
  have h1 : scaleAddress (-1) * phi ^ 2 = 1 := by
    rw [← scaleAddress_one, ← group_law, neg_add_cancel]; unfold scaleAddress; simp
  rw [eq_div_iff hφ.ne']
  linear_combination (3 * π * scaleAddress (-d)) * h1

/-- **F — after `m` whole passages it is `3π / (φ²)^m`.** -/
theorem forwardLambda_passages (m : ℕ) : forwardLambda m = 3 * π / (phi ^ 2) ^ m := by
  induction m with
  | zero =>
    rw [forwardLambda_eq]; simp [scaleAddress]
  | succ m ih =>
    push_cast
    rw [forwardLambda_step, ih, div_div, ← pow_succ]

/-! ## §2 — at the electron-read epoch -/

/-- **F — it is one quarter of `12π · scaleAddress (−d)`.** -/
theorem forwardLambda_eq_quarter (d : ℝ) : forwardLambda d = lambdaOfDepth d / 4 := by
  rw [forwardLambda_eq]; unfold lambdaOfDepth; ring

/-- **F — AT THE ELECTRON-READ EPOCH THE FORWARD CONTENT PER CELL LIES IN `(0.7625, 0.78) × 10⁻¹²²`.** -/
theorem forwardLambda_at_the_electron_read_depth :
    0.7625e-122 < forwardLambda (dFromElectron planckMass electronMass electronGeneration) ∧
      forwardLambda (dFromElectron planckMass electronMass electronGeneration) < 0.78e-122 := by
  obtain ⟨h1, h2⟩ := lambda_from_electron_tight
  rw [forwardLambda_eq_quarter]
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

/-! ## §3 — comparison -/

/-- **F — four times the forward content is `universalK`.** -/
theorem comparison_with_universalK : 4 * forwardK = universalK := by
  rw [forwardK_eq, universalK_eq_12pi]; ring

/-- **F — the forward value at the electron-read epoch lies below `2.85 × 10⁻¹²²`.** -/
theorem forward_value_below :
    forwardLambda (dFromElectron planckMass electronMass electronGeneration) < 2.85e-122 := by
  have := forwardLambda_at_the_electron_read_depth.2
  norm_num at this ⊢; linarith

/-! ## §4 — capstone -/

/-- **F (capstone) — the forward content runs down the rungs.**
(i) `forwardLambda d = 3π · scaleAddress (−d)`; one passage divides it by `φ²`; after `m` passages it is
`3π / (φ²)^m`.
(ii) At the electron-read epoch it lies in `(0.7625, 0.78) × 10⁻¹²²`.
(iii) `4 · forwardK = universalK`. -/
theorem the_forward_content_runs_down_the_rungs :
    (∀ d : ℝ, forwardLambda d = 3 * π * scaleAddress (-d)) ∧
    (∀ d : ℝ, forwardLambda (d + 1) = forwardLambda d / phi ^ 2) ∧
    (∀ m : ℕ, forwardLambda m = 3 * π / (phi ^ 2) ^ m) ∧
    (0.7625e-122 < forwardLambda (dFromElectron planckMass electronMass electronGeneration) ∧
      forwardLambda (dFromElectron planckMass electronMass electronGeneration) < 0.78e-122) ∧
    4 * forwardK = universalK :=
  ⟨forwardLambda_eq, forwardLambda_step, forwardLambda_passages,
   forwardLambda_at_the_electron_read_depth, comparison_with_universalK⟩

/-! ## Axiom footprint -/

#print axioms forwardLambda_eq
#print axioms scaleAddress_one
#print axioms forwardLambda_step
#print axioms forwardLambda_passages
#print axioms forwardLambda_eq_quarter
#print axioms forwardLambda_at_the_electron_read_depth
#print axioms comparison_with_universalK
#print axioms forward_value_below
#print axioms the_forward_content_runs_down_the_rungs

end RET.Convergence.TheForwardContentRunsDownTheRungs
