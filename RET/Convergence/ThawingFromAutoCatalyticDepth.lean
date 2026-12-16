/-
Copyright (c) 2026 RET program. GPL-3.0.

# ThawingFromAutoCatalyticDepth — the ladder's radial advance per rung is the systole at every depth, and its
  isometric advance per rung is `2π`; so the rate `c · exp (k d)` read against the ladder's per-rung ratio,
  scaled by a positive coefficient, strictly increases along a strictly increasing depth exactly when
  `k > 0`, and is constant at `k = 0`

## §1 — the ladder's ratio

The radial log-advance of one rung, `log (scaleAddress (d + 1)) − log (scaleAddress d)`, is the systole at
every depth (`radialAdvance_eq_systole`). The isometric advance of one rung is `pitch · systole = 2π`
(`BridgeCompositionIsProduct.pitch_weld`). Their ratio `ladderRatio d` is `systole / (2π)` at every depth
(`ladderRatio_eq`), positive (`ladderRatio_pos`).

## §2 — the rate against the ratio

`AutoCatalyticRateFromReturn.deepeningRate c k d = c · exp (k d)`. Along a strictly increasing depth
`dtraj`, `cc · (deepeningRate c k (dtraj L) · ladderRatio (dtraj L))` with `c, cc > 0` is strictly
increasing exactly when `k > 0` (`strictMono_iff_pos_exponent`), and constant at `k = 0`
(`constant_at_zero_exponent`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.AutoCatalyticRateFromReturn
import RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct

namespace RET.Convergence.ThawingFromAutoCatalyticDepth

open Real
open RET.Convergence.AutoCatalyticRateFromReturn (deepeningRate deepeningRate_pos)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (scaleAddress scaleAddress_pos group_law systole systole_pos)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch pitch_weld)

/-! ## §1 — the ladder's ratio -/

/-- The radial log-advance of one rung at depth `d`. -/
noncomputable def radialAdvance (d : ℝ) : ℝ := Real.log (scaleAddress (d + 1)) - Real.log (scaleAddress d)

/-- **F — the radial log-advance of one rung is the systole at every depth.** -/
theorem radialAdvance_eq_systole (d : ℝ) : radialAdvance d = systole := by
  unfold radialAdvance scaleAddress
  rw [Real.log_exp, Real.log_exp]
  ring

/-- The ladder's ratio at depth `d`: one rung's radial log-advance over its isometric advance
`pitch · systole`. -/
noncomputable def ladderRatio (d : ℝ) : ℝ := radialAdvance d / (pitch * systole)

/-- **F — the ratio is `systole / (2π)` at every depth.** -/
theorem ladderRatio_eq (d : ℝ) : ladderRatio d = systole / (2 * Real.pi) := by
  unfold ladderRatio
  rw [radialAdvance_eq_systole, pitch_weld]

/-- **F — and positive.** -/
theorem ladderRatio_pos (d : ℝ) : 0 < ladderRatio d := by
  rw [ladderRatio_eq]
  exact div_pos systole_pos (by positivity)

/-! ## §2 — the rate against the ratio -/

/-- **F — at `k = 0` the scaled reading is constant.** -/
theorem constant_at_zero_exponent (c cc : ℝ) (dtraj : ℝ → ℝ) (L : ℝ) :
    cc * (deepeningRate c 0 (dtraj L) * ladderRatio (dtraj L)) =
      cc * (c * (systole / (2 * Real.pi))) := by
  rw [RET.Convergence.AutoCatalyticRateFromReturn.deepeningRate_selfsimilar, ladderRatio_eq]

/-- **F — along a strictly increasing depth, the scaled reading of the rate against the ladder's ratio
strictly increases exactly when `k > 0`.** -/
theorem strictMono_iff_pos_exponent {c k cc : ℝ} (hc : 0 < c) (hcc : 0 < cc)
    {dtraj : ℝ → ℝ} (hd : StrictMono dtraj) :
    StrictMono (fun L => cc * (deepeningRate c k (dtraj L) * ladderRatio (dtraj L))) ↔ 0 < k := by
  have hr : 0 < systole / (2 * Real.pi) := by rw [← ladderRatio_eq 0]; exact ladderRatio_pos 0
  have key : (fun L => cc * (deepeningRate c k (dtraj L) * ladderRatio (dtraj L))) =
      fun L => (cc * c * (systole / (2 * Real.pi))) * Real.exp (k * dtraj L) := by
    funext L; rw [ladderRatio_eq]; unfold deepeningRate; ring
  have hA : 0 < cc * c * (systole / (2 * Real.pi)) := by positivity
  rw [key]
  constructor
  · intro h
    by_contra hk'
    have hk : k ≤ 0 := not_lt.mp hk'
    have h01 := h (show (0 : ℝ) < 1 by norm_num)
    have hle : Real.exp (k * dtraj 1) ≤ Real.exp (k * dtraj 0) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hd (show (0 : ℝ) < 1 by norm_num)).le hk)
    have := mul_le_mul_of_nonneg_left hle hA.le
    simp only at h01
    linarith
  · intro hk x y hxy
    simp only
    have := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (hd hxy) hk)
    nlinarith

/-- **F (capstone) — the ladder's ratio is the same at every depth, and the rate read against it
strictly increases exactly when `k > 0`.** -/
theorem the_rate_against_the_ladder {c k cc : ℝ} (hc : 0 < c) (hcc : 0 < cc)
    {dtraj : ℝ → ℝ} (hd : StrictMono dtraj) :
    (∀ d : ℝ, radialAdvance d = systole) ∧
    (∀ d : ℝ, ladderRatio d = systole / (2 * Real.pi)) ∧
    (StrictMono (fun L => cc * (deepeningRate c k (dtraj L) * ladderRatio (dtraj L))) ↔ 0 < k) :=
  ⟨radialAdvance_eq_systole, ladderRatio_eq, strictMono_iff_pos_exponent hc hcc hd⟩

#print axioms radialAdvance_eq_systole
#print axioms ladderRatio_eq
#print axioms constant_at_zero_exponent
#print axioms strictMono_iff_pos_exponent
#print axioms the_rate_against_the_ladder

end RET.Convergence.ThawingFromAutoCatalyticDepth
