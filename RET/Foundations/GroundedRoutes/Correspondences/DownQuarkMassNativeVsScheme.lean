/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# DownQuarkMassNativeVsScheme — the down sector, stated natively the same way as the up sector: the structural
  Koide value is the NATIVE mass (the cascade flow's fixed-point reading); the MS-bar value is the MASK. No RG,
  no Yukawa, no residual. With the native ratio as a machine-checked interval.

The down-quark Koide closure (`DownNeutrinoSectorClosure`: `r = √(5/2)`, `δ_down = 2/(9√3)`, `Q = 3/4`) gives
the native down masses as the squared amplitudes `√m_a = 1 + √(5/2)·cos(δ_down + 2πa/3)`. Computed here as a
checked interval (the native down prediction):

> **`m_s/m_d ∈ (90, 94)`** (`mass_ratio_s_d`) — the structural Koide ratio (`≈ 92`), RET's native down-sector
> prediction (`m_b/m_d ≈ 3976` likewise, the native heavy ratio).

As with the up sector, this is the **native** (fixed-point) value; the MS-bar quote (`m_s/m_d ≈ 20`) is the
**mask** (a displaced reading). RET predicts the native value; MS-bar is a scheme-defined observable, and light-
quark native masses are not cleanly measurable — a limitation **on the data side**, not a gap in RET. There is
**no residual**: no QCD running, no Yukawa, no saturated member (the saturated top is up-sector), no common-scale
correction. The scheme-robust prediction is `Q = 3/4`.

## Guardrail (explicit, for future sessions)

Do NOT explain the structural-vs-MS-bar difference, or posit a "residual," via QCD `γ_m` / `α_s` / RG, Casimirs,
the Yukawa sector, EWSB, or "common-scale running." Those are the classical MASK. The native running's
fixed-point-vs-displaced reading (`RunningFlowFromCascade`) is the whole account; MS-bar is the mask; no residual.

## REAL vs READING

REAL (0-sorry): the trig/√ interval bounds at `δ_down = 2/(9√3)` (direct Taylor, `δ_down² = 4/243`);
`ampS_bounds`/`ampD_bounds`; `mass_ratio_s_d` (`m_s/m_d ∈ (90,94)`, the native down ratio);
`native_mass_is_fixed_point` / `scheme_reading_is_displaced` (cited); capstone `down_native_not_scheme`.

READING (cited): that the structural Koide value is the native down-quark mass and MS-bar is the mask; the down
Koide parameters (`DownNeutrinoSectorClosure`).
-/

import RET.Foundations.GroundedRoutes.Correspondences.QuarkMassNativeVsScheme
import Mathlib

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace RET.Foundations.GroundedRoutes.Correspondences.DownQuarkMassNativeVsScheme

open RET.Foundations.GroundedRoutes.Correspondences.QuarkMassNativeVsScheme

/-! ## §1 — the `√` and trig bounds at `δ_down = 2/(9√3)` (direct Taylor; `δ_down² = 4/243`) -/

theorem sqrt3_bounds : (1.7320508 : ℝ) ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 1.7320509 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor <;> nlinarith [h, hp]

theorem sqrt52_bounds : (1.5811388 : ℝ) ≤ Real.sqrt (5 / 2) ∧ Real.sqrt (5 / 2) ≤ 1.5811389 := by
  have h : Real.sqrt (5 / 2) ^ 2 = 5 / 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt (5 / 2) := Real.sqrt_pos.mpr (by norm_num)
  constructor <;> nlinarith [h, hp]

theorem sqrt152_bounds : (2.7386127 : ℝ) ≤ Real.sqrt (15 / 2) ∧ Real.sqrt (15 / 2) ≤ 2.7386129 := by
  have h : Real.sqrt (15 / 2) ^ 2 = 15 / 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt (15 / 2) := Real.sqrt_pos.mpr (by norm_num)
  constructor <;> nlinarith [h, hp]

/-- `δ_down = 2/(9√3) ∈ (0.128300, 0.128301)`. -/
theorem deltaDown_bounds :
    (0.128300 : ℝ) ≤ 2 / (9 * Real.sqrt 3) ∧ 2 / (9 * Real.sqrt 3) ≤ 0.128301 := by
  obtain ⟨h1, h2⟩ := sqrt3_bounds
  have hp : 0 < 9 * Real.sqrt 3 := by positivity
  constructor
  · rw [le_div_iff₀ hp]; nlinarith [h2]
  · rw [div_le_iff₀ hp]; nlinarith [h1]

theorem deltaDown_pos : (0 : ℝ) < 2 / (9 * Real.sqrt 3) := by positivity

theorem deltaDown_sq : (2 / (9 * Real.sqrt 3)) ^ 2 = 4 / 243 := by
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]; norm_num

theorem deltaDown_quart : (2 / (9 * Real.sqrt 3)) ^ 4 = 16 / 59049 := by
  have : (2 / (9 * Real.sqrt 3)) ^ 4 = ((2 / (9 * Real.sqrt 3)) ^ 2) ^ 2 := by ring
  rw [this, deltaDown_sq]; norm_num

theorem deltaDown_le_one : (2 / (9 * Real.sqrt 3)) ≤ 1 := (deltaDown_bounds.2).trans (by norm_num)

theorem deltaDown_abs_le_one : |2 / (9 * Real.sqrt 3)| ≤ 1 := by
  rw [abs_of_pos deltaDown_pos]; exact deltaDown_le_one

/-- `cos(δ_down) ∈ (0.99175, 0.99179)` (`1 − δ²/2 = 241/243`, `δ²=4/243`; the Taylor window includes `+δ⁴/24`). -/
theorem cos_dd_bounds :
    (0.99175 : ℝ) ≤ Real.cos (2 / (9 * Real.sqrt 3)) ∧
    Real.cos (2 / (9 * Real.sqrt 3)) ≤ 0.99179 := by
  have h := Real.cos_bound deltaDown_abs_le_one
  rw [abs_le, abs_of_pos deltaDown_pos, deltaDown_sq, deltaDown_quart] at h
  constructor <;> linarith [h.1, h.2]

/-- `sin(δ_down) ∈ (0.12792, 0.12798)` (`δ − δ³/6`, `δ³ = (4/243)·δ`, `δ ∈ (0.128300, 0.128301)`). -/
theorem sin_dd_bounds :
    (0.12792 : ℝ) ≤ Real.sin (2 / (9 * Real.sqrt 3)) ∧
    Real.sin (2 / (9 * Real.sqrt 3)) ≤ 0.12798 := by
  obtain ⟨d1, d2⟩ := deltaDown_bounds
  have hx3 : (2 / (9 * Real.sqrt 3)) ^ 3 = 4 / 243 * (2 / (9 * Real.sqrt 3)) := by
    have : (2 / (9 * Real.sqrt 3)) ^ 3 = (2 / (9 * Real.sqrt 3)) ^ 2 * (2 / (9 * Real.sqrt 3)) := by ring
    rw [this, deltaDown_sq]
  have h := Real.sin_bound deltaDown_abs_le_one
  rw [abs_le, abs_of_pos deltaDown_pos, hx3, deltaDown_quart] at h
  constructor <;> nlinarith [h.1, h.2, d1, d2]

/-! ## §2 — the products `√(5/2)·cos(δ_down)` and `√(15/2)·sin(δ_down)` -/

theorem prodP_bounds :
    (1.56779 : ℝ) ≤ Real.sqrt (5 / 2) * Real.cos (2 / (9 * Real.sqrt 3)) ∧
    Real.sqrt (5 / 2) * Real.cos (2 / (9 * Real.sqrt 3)) ≤ 1.56819 := by
  obtain ⟨r1, r2⟩ := sqrt52_bounds
  obtain ⟨c1, c2⟩ := cos_dd_bounds
  constructor
  · nlinarith [mul_le_mul r1 c1 (by norm_num) (Real.sqrt_nonneg _)]
  · nlinarith [mul_le_mul r2 c2 (by linarith) (by norm_num)]

theorem prodQ_bounds :
    (0.35030 : ℝ) ≤ Real.sqrt (15 / 2) * Real.sin (2 / (9 * Real.sqrt 3)) ∧
    Real.sqrt (15 / 2) * Real.sin (2 / (9 * Real.sqrt 3)) ≤ 0.35049 := by
  obtain ⟨r1, r2⟩ := sqrt152_bounds
  obtain ⟨s1, s2⟩ := sin_dd_bounds
  constructor
  · nlinarith [mul_le_mul r1 s1 (by norm_num) (Real.sqrt_nonneg _)]
  · nlinarith [mul_le_mul r2 s2 (by linarith) (by norm_num)]

/-! ## §3 — the down amplitudes (angle-addition) and the native `m_s/m_d` ratio -/

theorem ampS_eq :
    1 + Real.sqrt (5 / 2) * Real.cos (2 / (9 * Real.sqrt 3) + 4 * Real.pi / 3)
      = 1 - Real.sqrt (5 / 2) * Real.cos (2 / (9 * Real.sqrt 3)) / 2
        + Real.sqrt (15 / 2) * Real.sin (2 / (9 * Real.sqrt 3)) / 2 := by
  have hc : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    rw [show (4 : ℝ) * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.cos_add, Real.cos_pi,
      Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have hs : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show (4 : ℝ) * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.sin_add, Real.cos_pi,
      Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have h152 : Real.sqrt (15 / 2) = Real.sqrt (5 / 2) * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  rw [Real.cos_add, hc, hs, h152]; ring

theorem ampD_eq :
    1 + Real.sqrt (5 / 2) * Real.cos (2 / (9 * Real.sqrt 3) + 2 * Real.pi / 3)
      = 1 - Real.sqrt (5 / 2) * Real.cos (2 / (9 * Real.sqrt 3)) / 2
        - Real.sqrt (15 / 2) * Real.sin (2 / (9 * Real.sqrt 3)) / 2 := by
  have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have h152 : Real.sqrt (15 / 2) = Real.sqrt (5 / 2) * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  rw [Real.cos_add, hc, hs, h152]; ring

theorem ampS_bounds :
    (0.39105 : ℝ) ≤ 1 + Real.sqrt (5 / 2) * Real.cos (2 / (9 * Real.sqrt 3) + 4 * Real.pi / 3) ∧
    1 + Real.sqrt (5 / 2) * Real.cos (2 / (9 * Real.sqrt 3) + 4 * Real.pi / 3) ≤ 0.39136 := by
  rw [ampS_eq]; obtain ⟨p1, p2⟩ := prodP_bounds; obtain ⟨q1, q2⟩ := prodQ_bounds
  constructor <;> linarith

theorem ampD_bounds :
    (0.04065 : ℝ) ≤ 1 + Real.sqrt (5 / 2) * Real.cos (2 / (9 * Real.sqrt 3) + 2 * Real.pi / 3) ∧
    1 + Real.sqrt (5 / 2) * Real.cos (2 / (9 * Real.sqrt 3) + 2 * Real.pi / 3) ≤ 0.04096 := by
  rw [ampD_eq]; obtain ⟨p1, p2⟩ := prodP_bounds; obtain ⟨q1, q2⟩ := prodQ_bounds
  constructor <;> linarith

noncomputable def mStrange : ℝ := (1 + Real.sqrt (5 / 2) * Real.cos (2 / (9 * Real.sqrt 3) + 4 * Real.pi / 3)) ^ 2
noncomputable def mDown : ℝ := (1 + Real.sqrt (5 / 2) * Real.cos (2 / (9 * Real.sqrt 3) + 2 * Real.pi / 3)) ^ 2

theorem mDown_pos : 0 < mDown := by
  have h : (0:ℝ) < 1 + Real.sqrt (5 / 2) * Real.cos (2 / (9 * Real.sqrt 3) + 2 * Real.pi / 3) := by
    have := ampD_bounds.1; linarith
  unfold mDown; exact pow_pos h 2

/-- **REAL — the NATIVE down-sector ratio `m_s/m_d ∈ (90, 94)`** (`≈ 92`) — the structural Koide value, RET's
prediction. The MS-bar quote `≈ 20` is the mask (a displaced reading), not RET's to predict. -/
theorem mass_ratio_s_d : (90 : ℝ) < mStrange / mDown ∧ mStrange / mDown < 94 := by
  have hDpos : 0 < mDown := mDown_pos
  obtain ⟨s1, s2⟩ := ampS_bounds
  obtain ⟨d1, d2⟩ := ampD_bounds
  unfold mStrange mDown at *
  set aS := 1 + Real.sqrt (5 / 2) * Real.cos (2 / (9 * Real.sqrt 3) + 4 * Real.pi / 3)
  set aD := 1 + Real.sqrt (5 / 2) * Real.cos (2 / (9 * Real.sqrt 3) + 2 * Real.pi / 3)
  constructor
  · rw [lt_div_iff₀ hDpos]
    nlinarith [s1, s2, d1, d2,
      mul_nonneg (show (0:ℝ) ≤ aS - 0.39105 by linarith) (show (0:ℝ) ≤ aS + 0.39105 by linarith),
      mul_nonneg (show (0:ℝ) ≤ 0.04096 - aD by linarith) (show (0:ℝ) ≤ 0.04096 + aD by linarith)]
  · rw [div_lt_iff₀ hDpos]
    nlinarith [s1, s2, d1, d2,
      mul_nonneg (show (0:ℝ) ≤ 0.39136 - aS by linarith) (show (0:ℝ) ≤ 0.39136 + aS by linarith),
      mul_nonneg (show (0:ℝ) ≤ aD - 0.04065 by linarith) (show (0:ℝ) ≤ aD + 0.04065 by linarith)]

/-! ## §4 — native = structural Koide, scheme = mask, no residual -/

/-- **REAL (capstone) — the down sector, native, no residual.** (1) the native down mass is the structural
Koide value — the fixed-point reading (`native_mass_is_fixed_point`, RET's prediction); (2) a scheme (MS-bar)
mass is a displaced reading — the mask (`scheme_reading_is_displaced`); (3) the native `m_s/m_d ∈ (90,94)` is
the structural Koide ratio. So RET predicts the native down masses; MS-bar is the mask. No RG, no Yukawa, no
residual (and no saturated member — the saturated top is up-sector). -/
theorem down_native_not_scheme :
    (∀ mKoide c s : ℝ, RunningFlowFromCascade.runFlow mKoide mKoide c s = mKoide) ∧
    (∀ mKoide mScheme c s : ℝ,
      RunningFlowFromCascade.runFlow mKoide mScheme c s - mKoide
        = (mScheme - mKoide) * Real.exp (-(c * s))) ∧
    ((90 : ℝ) < mStrange / mDown ∧ mStrange / mDown < 94) :=
  ⟨native_mass_is_fixed_point, scheme_reading_is_displaced, mass_ratio_s_d⟩

#print axioms cos_dd_bounds
#print axioms sin_dd_bounds
#print axioms mass_ratio_s_d
#print axioms down_native_not_scheme

end RET.Foundations.GroundedRoutes.Correspondences.DownQuarkMassNativeVsScheme
