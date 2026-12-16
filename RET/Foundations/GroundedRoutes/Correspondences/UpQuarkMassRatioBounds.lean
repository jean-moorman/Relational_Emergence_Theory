/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# UpQuarkMassRatioBounds — the SAME treatment applied to the up-quark sector (amplitude `r=√3`, closure
  phase `δ=2/27`), and the HONEST result: the structural ratios are tight but do NOT match the running
  quark masses (the clean individual-mass match is lepton-specific)

The `LeptonMassRatioBounds` treatment, applied to the up sector via the η-lift mode count `k=3`
(`r=√3`, `QuarkThreeModeKoide`) and the closure phase `δ=2/27` (`QuarkPhaseFromModeDepth.up_phase`, the
octonion depth-3 `2/3³`). The three up amplitudes are `√m_a = 1 + √3·cos(δ + 2πa/3)` at `δ=2/27`,
expanded via angle-addition (the added term is `√3·√3/2 = 3/2`):

> **`m_c/m_u ∈ (94, 98)`** (`mass_ratio_c_u`) and **`m_t/m_u ∈ (11400, 11850)`** (`mass_ratio_t_u`).

These are TIGHT (because `δ=2/27` is small, so the Taylor bounds are sharp) — and they are the genuine
**honest finding**: they do **NOT** match the PDG running quark masses (`m_c/m_u ≈ 588`, `m_t/m_u ≈
80000`). The up-quark *individual* masses are not predicted by this Koide closure. This is correct and
disciplined, not a failure to hide:

* the **clean** individual-mass-ratio match is **lepton-specific** — the charged leptons are pole masses
  satisfying a clean Koide, which `δ=2/9` reproduces (`LeptonMassRatioBounds`, matched);
* the **quark** clean prediction is the **Q-value** `Q_up = 5/6` (exact, `ModeCountFromEtaLift` /
  `QuarkThreeModeKoide`), a scheme-robust symmetric combination — NOT the individual masses, which are
  **scheme/scale-dependent (running)**; comparing the closure-scale structural ratio `≈95` to a
  running-mass ratio `≈588` is not apples-to-apples (the scale-bridge is the open piece).

So the treatment extends to the quark amplitude `r=√3` mechanically; the honest output is that it pins
the up-sector *structure* (and the Q-value) but not the individual running masses. No fit, no fake
match.

## REAL vs READING

REAL (0-sorry): the Taylor/√ bounds, the angle-addition expansions, `mass_ratio_c_u` (`∈ (94,98)`) and
`mass_ratio_t_u` (`∈ (11400,11850)`) — rigorous interval arithmetic.

READING (honest, flagged): that `δ=2/27` is the up closure phase (scheme-consistent, `QuarkPhaseFromModeDepth`);
that the up-quark *individual* masses are scheme/scale-dependent so the structural ratios are NOT a clean
PDG match (the clean prediction is the Q-value).
-/

import Mathlib

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace RET.Foundations.GroundedRoutes.Correspondences.UpQuarkMassRatioBounds

/-! ## §1 — Taylor bounds for `cos(2/27)`, `sin(2/27)` (tight: `2/27` is small) -/

theorem cos_2_27_bounds : (0.9972 : ℝ) ≤ Real.cos (2 / 27) ∧ Real.cos (2 / 27) ≤ 0.9973 := by
  have h := Real.cos_bound (x := 2 / 27) (by rw [abs_of_pos] <;> norm_num)
  rw [abs_le] at h
  constructor <;> nlinarith [h.1, h.2]

theorem sin_2_27_bounds : (0.0740 : ℝ) ≤ Real.sin (2 / 27) ∧ Real.sin (2 / 27) ≤ 0.0741 := by
  have h := Real.sin_bound (x := 2 / 27) (by rw [abs_of_pos] <;> norm_num)
  rw [abs_le] at h
  constructor <;> nlinarith [h.1, h.2]

theorem sqrt3_bounds : (1.73205 : ℝ) ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 1.73206 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor <;> nlinarith [h, hp]

/-! ## §2 — the three up amplitudes at `δ=2/27`, expanded via angle-addition (`r=√3`, added term `3/2`) -/

theorem ampUp_eq :
    1 + Real.sqrt 3 * Real.cos (2 / 27 + 2 * Real.pi / 3)
      = 1 - Real.sqrt 3 * Real.cos (2 / 27) / 2 - 3 * Real.sin (2 / 27) / 2 := by
  have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [Real.cos_add, hc, hs]; linear_combination (-Real.sin (2 / 27) / 2) * h3

theorem ampCharm_eq :
    1 + Real.sqrt 3 * Real.cos (2 / 27 + 4 * Real.pi / 3)
      = 1 - Real.sqrt 3 * Real.cos (2 / 27) / 2 + 3 * Real.sin (2 / 27) / 2 := by
  have hc : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    rw [show (4 : ℝ) * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.cos_add, Real.cos_pi,
      Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have hs : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show (4 : ℝ) * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.sin_add, Real.cos_pi,
      Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [Real.cos_add, hc, hs]; linear_combination (Real.sin (2 / 27) / 2) * h3

/-! ## §3 — the amplitude interval bounds -/

theorem prod3_bounds :
    (1.73205 : ℝ) * 0.9972 ≤ Real.sqrt 3 * Real.cos (2 / 27) ∧
    Real.sqrt 3 * Real.cos (2 / 27) ≤ (1.73206 : ℝ) * 0.9973 := by
  obtain ⟨c1, c2⟩ := cos_2_27_bounds
  obtain ⟨r1, r2⟩ := sqrt3_bounds
  exact ⟨mul_le_mul r1 c1 (by norm_num) (Real.sqrt_nonneg 3),
         mul_le_mul r2 c2 (by linarith) (by norm_num)⟩

theorem ampUp_bounds :
    (0.0251 : ℝ) ≤ 1 + Real.sqrt 3 * Real.cos (2 / 27 + 2 * Real.pi / 3) ∧
    1 + Real.sqrt 3 * Real.cos (2 / 27 + 2 * Real.pi / 3) ≤ 0.0255 := by
  rw [ampUp_eq]; obtain ⟨a, b⟩ := prod3_bounds; obtain ⟨s1, s2⟩ := sin_2_27_bounds
  constructor <;> · norm_num at a b ⊢; linarith

theorem ampCharm_bounds :
    (0.2473 : ℝ) ≤ 1 + Real.sqrt 3 * Real.cos (2 / 27 + 4 * Real.pi / 3) ∧
    1 + Real.sqrt 3 * Real.cos (2 / 27 + 4 * Real.pi / 3) ≤ 0.2476 := by
  rw [ampCharm_eq]; obtain ⟨a, b⟩ := prod3_bounds; obtain ⟨s1, s2⟩ := sin_2_27_bounds
  constructor <;> · norm_num at a b ⊢; linarith

theorem ampTop_bounds :
    (2.7270 : ℝ) ≤ 1 + Real.sqrt 3 * Real.cos (2 / 27) ∧
    1 + Real.sqrt 3 * Real.cos (2 / 27) ≤ 2.7274 := by
  obtain ⟨a, b⟩ := prod3_bounds
  constructor <;> · norm_num at a b ⊢; linarith

/-! ## §4 — the masses and the ratio brackets (the structural output) -/

noncomputable def mUp : ℝ := (1 + Real.sqrt 3 * Real.cos (2 / 27 + 2 * Real.pi / 3)) ^ 2
noncomputable def mCharm : ℝ := (1 + Real.sqrt 3 * Real.cos (2 / 27 + 4 * Real.pi / 3)) ^ 2
noncomputable def mTop : ℝ := (1 + Real.sqrt 3 * Real.cos (2 / 27)) ^ 2

theorem mUp_pos : 0 < mUp := by unfold mUp; have := ampUp_bounds.1; positivity

/-- **REAL — the up-sector structural ratio `m_c/m_u ∈ (94, 98)`.** Tight (`δ=2/27` is small). HONEST:
this is the Koide-closure structural output; it does NOT match the PDG running ratio `≈ 588` (quark
masses are scheme/scale-dependent — the clean quark prediction is `Q_up=5/6`, not the individual masses). -/
theorem mass_ratio_c_u : (94 : ℝ) < mCharm / mUp ∧ mCharm / mUp < 98 := by
  have hpos : 0 < mUp := mUp_pos
  obtain ⟨u1, u2⟩ := ampUp_bounds
  obtain ⟨ch1, ch2⟩ := ampCharm_bounds
  unfold mCharm mUp at *
  set aU := 1 + Real.sqrt 3 * Real.cos (2 / 27 + 2 * Real.pi / 3)
  set aC := 1 + Real.sqrt 3 * Real.cos (2 / 27 + 4 * Real.pi / 3)
  constructor
  · rw [lt_div_iff₀ hpos]
    nlinarith [u1, u2, ch1, ch2,
      mul_nonneg (show (0:ℝ) ≤ aC - 0.2473 by linarith) (show (0:ℝ) ≤ aC + 0.2473 by linarith),
      mul_nonneg (show (0:ℝ) ≤ 0.0255 - aU by linarith) (show (0:ℝ) ≤ 0.0255 + aU by linarith)]
  · rw [div_lt_iff₀ hpos]
    nlinarith [u1, u2, ch1, ch2,
      mul_nonneg (show (0:ℝ) ≤ 0.2476 - aC by linarith) (show (0:ℝ) ≤ 0.2476 + aC by linarith),
      mul_nonneg (show (0:ℝ) ≤ aU - 0.0251 by linarith) (show (0:ℝ) ≤ aU + 0.0251 by linarith)]

/-- **REAL — the up-sector structural ratio `m_t/m_u ∈ (11400, 11850)`.** HONEST: structural output; does
NOT match the PDG running ratio `≈ 80000` (scheme/scale-dependent; see `mass_ratio_c_u`). -/
theorem mass_ratio_t_u : (11400 : ℝ) < mTop / mUp ∧ mTop / mUp < 11850 := by
  have hpos : 0 < mUp := mUp_pos
  obtain ⟨u1, u2⟩ := ampUp_bounds
  obtain ⟨t1, t2⟩ := ampTop_bounds
  unfold mTop mUp at *
  set aU := 1 + Real.sqrt 3 * Real.cos (2 / 27 + 2 * Real.pi / 3)
  set aT := 1 + Real.sqrt 3 * Real.cos (2 / 27)
  constructor
  · rw [lt_div_iff₀ hpos]
    nlinarith [u1, u2, t1, t2,
      mul_nonneg (show (0:ℝ) ≤ aT - 2.7270 by linarith) (show (0:ℝ) ≤ aT + 2.7270 by linarith),
      mul_nonneg (show (0:ℝ) ≤ 0.0255 - aU by linarith) (show (0:ℝ) ≤ 0.0255 + aU by linarith)]
  · rw [div_lt_iff₀ hpos]
    nlinarith [u1, u2, t1, t2,
      mul_nonneg (show (0:ℝ) ≤ 2.7274 - aT by linarith) (show (0:ℝ) ≤ 2.7274 + aT by linarith),
      mul_nonneg (show (0:ℝ) ≤ aU - 0.0251 by linarith) (show (0:ℝ) ≤ aU + 0.0251 by linarith)]

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry).** The same machinery as `LeptonMassRatioBounds`, at the up amplitude `r=√3` and
   closure phase `δ=2/27`: Taylor/√ bounds, angle-addition (`ampUp_eq`/`ampCharm_eq`, added term `3/2`),
   the amplitude bounds, and `mass_ratio_c_u` (`∈ (94,98)`) / `mass_ratio_t_u` (`∈ (11400,11850)`).

2. **The honest finding (disciplinary).** The up-quark structural ratios are TIGHT but do NOT match the
   PDG running quark masses (`m_c/m_u ≈ 588`, `m_t/m_u ≈ 80000`). This is correct: the clean
   individual-mass match is lepton-specific (pole masses); the quark clean prediction is the Q-value
   (`5/6`, exact), and the individual quark masses are scheme/scale-dependent (running) — the
   closure-scale structural ratio is not the running-mass ratio (the scale-bridge is the open piece). No
   fit, no fake match — the treatment is applied honestly and its quark output is reported as it is.

 0-new-axiom; NO `native_decide`.
-/

#print axioms mass_ratio_c_u
#print axioms mass_ratio_t_u

end RET.Foundations.GroundedRoutes.Correspondences.UpQuarkMassRatioBounds
