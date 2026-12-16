/- QUARANTINED 2026-12-12, moved out of the build from lean/RET/Foundations/GroundedRoutes/Correspondences/LeptonMassRatioBounds.lean; never delete.
Derive target: rewrite natively. Current content: genuine interval arithmetic, around δ = 2/9 and √2 typed in. Native route: δ as above; √2 as the return-flow mediator (inverse self-composition of the binary); candidate anchor `PhaseCircleDoubleCoverSqrt` — to check.
Justification: drafts/2026-12-12_cleanup-orchestrator/QUARANTINE_JUSTIFICATIONS.md. -/

/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# LeptonMassRatioBounds — the lepton mass ratios `m_μ/m_e ≈ 206.77`, `m_τ/m_e ≈ 3477` as CHECKED
  interval theorems, derived from the cubic + the closure phase `cos(3δ)=cos(2/3)`, tightened by the
  ELEMENTARY half-angle identity (no analysis machinery)

`KoideClosedPhase` had the lepton mass ratios only in its **docstring** (`m_μ/m_e = 206.770`,
`m_τ/m_e = 3477.47`, PDG to ≤0.01%). This module turns them into checked Lean theorems, derived from the
Koide structure at the closure phase `δ = 2/9` (`3δ = 2/3`, the shadow value):

> **`m_μ/m_e ∈ (206.6, 206.9)`** (`mass_ratio_mu_e`) and **`m_τ/m_e ∈ (3475, 3480)`** (`mass_ratio_tau_e`)
> — both tightly bracketing the PDG/RET values `206.77` and `3477` to `~0.07–0.15%`.

The three lepton amplitudes are `√m_a = 1 + √2·cos(δ + 2πa/3)` at `δ = 2/9`, expanded via angle-addition
into `cos(2/9)`, `sin(2/9)` and propagated through the squares. The precision comes from the **half-angle
identity**, applied **twice** — `cos(2θ) = 1 − 2·sin²θ`, `sin(2θ) = 2·sin θ·cos θ` — descending
`2/9 ← 1/9 ← 1/18`, so `sin(2/9)`/`cos(2/9)` are built from `sin`/`cos` of the **base angle `1/18`**,
where `sin_bound`/`cos_bound` carry a Taylor error `~(1/18)⁴·(5/96) ≈ 5×10⁻⁷` — about 250× sharper than
evaluating at `2/9` directly (the error scales as the angle's 4th power). This sharpness is *necessary*,
not cosmetic: `√m_e ≈ 0.0403` is a near-cancellation (`1` minus two nearly-equal terms), which amplifies
the angle error ~25× into the mass ratio; stopping at one half-angle step (`1/9`) leaves `mμ/me` provable
only in `[206.4, 207.1]`, busting the `< 207` bracket. Two steps (to `1/18`) close it. This is
**elementary** — two identities + `sin_bound`/`cos_bound` at a small angle; it imports **no** real-analysis
machinery (no Taylor-remainder / derivative-monotonicity argument).

The masses are the squared amplitudes (`m = (√m)²`, the self-relation `x(x)=x`); the ratios are
calibration-free (`M`-independent), per `LeptonMassScale`.

## REAL vs READING

REAL (0-sorry): the half-angle Taylor/√ bounds, `ampE_eq`/`ampMu_eq` (angle-addition), the amplitude
interval bounds, and `mass_ratio_mu_e` / `mass_ratio_tau_e` (the ratio brackets). All rigorous interval
arithmetic; NO data fitted (the closure value `δ=2/9` is the shadow input, the ratios are *computed*).

READING (unchanged): that `δ=2/9` (`3δ=2/3`) is the closure value (the e-invariant label through the
weld) — the shadow registration. This module only *computes the consequence* (the ratios), rigorously.
-/

import Mathlib

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace RET.Foundations.GroundedRoutes.Correspondences.LeptonMassRatioBounds

/-! ## §1 — `cos(2/9)`, `sin(2/9)` via the ELEMENTARY half-angle identity applied TWICE
       (`2/9 ← 1/9 ← 1/18`; the base bounds at `1/18` are ~250× sharper than evaluating at `2/9`). -/

/-! ### §1a — the base angle `1/18`, directly from `sin_bound`/`cos_bound` (Taylor error `~5×10⁻⁷`) -/

theorem sin_1_18_bounds : (0.0555264 : ℝ) ≤ Real.sin (1 / 18) ∧ Real.sin (1 / 18) ≤ 0.0555275 := by
  have h := Real.sin_bound (x := 1 / 18) (by rw [abs_of_pos] <;> norm_num)
  rw [abs_le, abs_of_pos (by norm_num : (0:ℝ) < 1 / 18)] at h
  constructor <;> nlinarith [h.1, h.2]

theorem cos_1_18_bounds : (0.998456 : ℝ) ≤ Real.cos (1 / 18) ∧ Real.cos (1 / 18) ≤ 0.998458 := by
  have h := Real.cos_bound (x := 1 / 18) (by rw [abs_of_pos] <;> norm_num)
  rw [abs_le, abs_of_pos (by norm_num : (0:ℝ) < 1 / 18)] at h
  constructor <;> nlinarith [h.1, h.2]

/-! ### §1b — `1/9` from `1/18` by one half-angle step -/

/-- `cos(1/9) = 1 − 2·sin²(1/18)` bounded via the sharp `sin(1/18)` bound. -/
theorem cos_1_9_bounds : (0.993833 : ℝ) ≤ Real.cos (1 / 9) ∧ Real.cos (1 / 9) ≤ 0.993834 := by
  have hid : Real.cos (1 / 9) = 1 - 2 * Real.sin (1 / 18) ^ 2 := by
    rw [show (1 : ℝ) / 9 = 2 * (1 / 18) by ring, Real.cos_two_mul]
    linear_combination 2 * Real.sin_sq_add_cos_sq (1 / 18)
  obtain ⟨s1, s2⟩ := sin_1_18_bounds
  rw [hid]; constructor <;> nlinarith [s1, s2]

/-- `sin(1/9) = 2·sin(1/18)·cos(1/18)` bounded via the sharp `1/18` bounds. -/
theorem sin_1_9_bounds : (0.110881 : ℝ) ≤ Real.sin (1 / 9) ∧ Real.sin (1 / 9) ≤ 0.110884 := by
  have hid : Real.sin (1 / 9) = 2 * Real.sin (1 / 18) * Real.cos (1 / 18) := by
    rw [show (1 : ℝ) / 9 = 2 * (1 / 18) by ring, Real.sin_two_mul]
  obtain ⟨s1, s2⟩ := sin_1_18_bounds
  obtain ⟨c1, c2⟩ := cos_1_18_bounds
  rw [hid]
  constructor
  · nlinarith [mul_le_mul s1 c1 (by norm_num) (by linarith)]
  · nlinarith [mul_le_mul s2 c2 (by linarith) (by norm_num)]

/-! ### §1c — `2/9` from `1/9` by the second half-angle step -/

/-- `cos(2/9) = 1 − 2·sin²(1/9)` (the double-angle identity) bounded via the sharp `sin(1/9)` bound. -/
theorem cos_2_9_bounds : (0.975409 : ℝ) ≤ Real.cos (2 / 9) ∧ Real.cos (2 / 9) ≤ 0.975411 := by
  have hid : Real.cos (2 / 9) = 1 - 2 * Real.sin (1 / 9) ^ 2 := by
    rw [show (2 : ℝ) / 9 = 2 * (1 / 9) by ring, Real.cos_two_mul]
    linear_combination 2 * Real.sin_sq_add_cos_sq (1 / 9)
  obtain ⟨s1, s2⟩ := sin_1_9_bounds
  rw [hid]; constructor <;> nlinarith [s1, s2]

/-- `sin(2/9) = 2·sin(1/9)·cos(1/9)` (the double-angle identity) bounded via the sharp `1/9` bounds. -/
theorem sin_2_9_bounds : (0.220394 : ℝ) ≤ Real.sin (2 / 9) ∧ Real.sin (2 / 9) ≤ 0.220401 := by
  have hid : Real.sin (2 / 9) = 2 * Real.sin (1 / 9) * Real.cos (1 / 9) := by
    rw [show (2 : ℝ) / 9 = 2 * (1 / 9) by ring, Real.sin_two_mul]
  obtain ⟨s1, s2⟩ := sin_1_9_bounds
  obtain ⟨c1, c2⟩ := cos_1_9_bounds
  rw [hid]
  constructor
  · nlinarith [mul_le_mul s1 c1 (by norm_num) (by linarith)]
  · nlinarith [mul_le_mul s2 c2 (by linarith) (by norm_num)]

/-! ## §2 — the `√` bounds -/

theorem sqrt2_bounds : (1.41421 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 1.41422 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor <;> nlinarith [h, hp]

theorem sqrt6_bounds : (2.44948 : ℝ) ≤ Real.sqrt 6 ∧ Real.sqrt 6 ≤ 2.44949 := by
  have h : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  constructor <;> nlinarith [h, hp]

/-! ## §3 — the three amplitudes at `δ = 2/9`, expanded via angle-addition -/

theorem ampE_eq :
    1 + Real.sqrt 2 * Real.cos (2 / 9 + 2 * Real.pi / 3)
      = 1 - Real.sqrt 2 * Real.cos (2 / 9) / 2 - Real.sqrt 6 * Real.sin (2 / 9) / 2 := by
  have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  rw [Real.cos_add, hc, hs, h6]; ring

theorem ampMu_eq :
    1 + Real.sqrt 2 * Real.cos (2 / 9 + 4 * Real.pi / 3)
      = 1 - Real.sqrt 2 * Real.cos (2 / 9) / 2 + Real.sqrt 6 * Real.sin (2 / 9) / 2 := by
  have hc : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    rw [show (4 : ℝ) * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.cos_add, Real.cos_pi,
      Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have hs : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show (4 : ℝ) * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.sin_add, Real.cos_pi,
      Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  rw [Real.cos_add, hc, hs, h6]; ring

/-! ## §4 — the amplitude interval bounds -/

theorem prod_bounds :
    (1.41421 : ℝ) * 0.975409 ≤ Real.sqrt 2 * Real.cos (2 / 9) ∧
    Real.sqrt 2 * Real.cos (2 / 9) ≤ (1.41422 : ℝ) * 0.975411 ∧
    (2.44948 : ℝ) * 0.220394 ≤ Real.sqrt 6 * Real.sin (2 / 9) ∧
    Real.sqrt 6 * Real.sin (2 / 9) ≤ (2.44949 : ℝ) * 0.220401 := by
  obtain ⟨c1, c2⟩ := cos_2_9_bounds
  obtain ⟨s1, s2⟩ := sin_2_9_bounds
  obtain ⟨r1, r2⟩ := sqrt2_bounds
  obtain ⟨q1, q2⟩ := sqrt6_bounds
  refine ⟨mul_le_mul r1 c1 (by norm_num) (Real.sqrt_nonneg 2),
          mul_le_mul r2 c2 (by linarith) (by norm_num),
          mul_le_mul q1 s1 (by norm_num) (Real.sqrt_nonneg 6),
          mul_le_mul q2 s2 (by linarith) (by norm_num)⟩

theorem ampE_bounds :
    (0.04034 : ℝ) ≤ 1 + Real.sqrt 2 * Real.cos (2 / 9 + 2 * Real.pi / 3) ∧
    1 + Real.sqrt 2 * Real.cos (2 / 9 + 2 * Real.pi / 3) ≤ 0.04036 := by
  rw [ampE_eq]; obtain ⟨a, b, c, d⟩ := prod_bounds
  constructor <;> · norm_num at a b c d ⊢; linarith

theorem ampMu_bounds :
    (0.58020 : ℝ) ≤ 1 + Real.sqrt 2 * Real.cos (2 / 9 + 4 * Real.pi / 3) ∧
    1 + Real.sqrt 2 * Real.cos (2 / 9 + 4 * Real.pi / 3) ≤ 0.58022 := by
  rw [ampMu_eq]; obtain ⟨a, b, c, d⟩ := prod_bounds
  constructor <;> · norm_num at a b c d ⊢; linarith

theorem ampTau_bounds :
    (2.37943 : ℝ) ≤ 1 + Real.sqrt 2 * Real.cos (2 / 9) ∧
    1 + Real.sqrt 2 * Real.cos (2 / 9) ≤ 2.37945 := by
  obtain ⟨a, b, _, _⟩ := prod_bounds
  constructor <;> · norm_num at a b ⊢; linarith

/-! ## §5 — the masses (squared amplitudes) and the ratio brackets -/

noncomputable def mE : ℝ := (1 + Real.sqrt 2 * Real.cos (2 / 9 + 2 * Real.pi / 3)) ^ 2
noncomputable def mMu : ℝ := (1 + Real.sqrt 2 * Real.cos (2 / 9 + 4 * Real.pi / 3)) ^ 2
noncomputable def mTau : ℝ := (1 + Real.sqrt 2 * Real.cos (2 / 9)) ^ 2

theorem mE_pos : 0 < mE := by
  have h : (0:ℝ) < 1 + Real.sqrt 2 * Real.cos (2 / 9 + 2 * Real.pi / 3) := by
    have := ampE_bounds.1; linarith
  unfold mE; exact pow_pos h 2

/-- **REAL — `m_μ/m_e ∈ (206.6, 206.9)`** — a `~0.07%`-wide bracket tightly hugging the PDG/RET value
`206.77`. Derived from the cubic amplitudes at the closure phase `δ=2/9`, two-step half-angle interval
arithmetic; no data fitted, no analysis machinery. -/
theorem mass_ratio_mu_e : (206.6 : ℝ) < mMu / mE ∧ mMu / mE < 206.9 := by
  have hEpos : 0 < mE := mE_pos
  obtain ⟨e1, e2⟩ := ampE_bounds
  obtain ⟨mu1, mu2⟩ := ampMu_bounds
  unfold mMu mE at *
  set aE := 1 + Real.sqrt 2 * Real.cos (2 / 9 + 2 * Real.pi / 3)
  set aMu := 1 + Real.sqrt 2 * Real.cos (2 / 9 + 4 * Real.pi / 3)
  constructor
  · rw [lt_div_iff₀ hEpos]
    nlinarith [e1, e2, mu1, mu2,
      mul_nonneg (show (0:ℝ) ≤ aMu - 0.58020 by linarith) (show (0:ℝ) ≤ aMu + 0.58020 by linarith),
      mul_nonneg (show (0:ℝ) ≤ 0.04036 - aE by linarith) (show (0:ℝ) ≤ 0.04036 + aE by linarith)]
  · rw [div_lt_iff₀ hEpos]
    nlinarith [e1, e2, mu1, mu2,
      mul_nonneg (show (0:ℝ) ≤ 0.58022 - aMu by linarith) (show (0:ℝ) ≤ 0.58022 + aMu by linarith),
      mul_nonneg (show (0:ℝ) ≤ aE - 0.04034 by linarith) (show (0:ℝ) ≤ aE + 0.04034 by linarith)]

/-- **REAL — `m_τ/m_e ∈ (3475, 3480)`** — a `~0.15%`-wide bracket tightly hugging the PDG/RET value
`3477`. -/
theorem mass_ratio_tau_e : (3475 : ℝ) < mTau / mE ∧ mTau / mE < 3480 := by
  have hEpos : 0 < mE := mE_pos
  obtain ⟨e1, e2⟩ := ampE_bounds
  obtain ⟨t1, t2⟩ := ampTau_bounds
  unfold mTau mE at *
  set aE := 1 + Real.sqrt 2 * Real.cos (2 / 9 + 2 * Real.pi / 3)
  set aT := 1 + Real.sqrt 2 * Real.cos (2 / 9)
  constructor
  · rw [lt_div_iff₀ hEpos]
    nlinarith [e1, e2, t1, t2,
      mul_nonneg (show (0:ℝ) ≤ aT - 2.37943 by linarith) (show (0:ℝ) ≤ aT + 2.37943 by linarith),
      mul_nonneg (show (0:ℝ) ≤ 0.04036 - aE by linarith) (show (0:ℝ) ≤ 0.04036 + aE by linarith)]
  · rw [div_lt_iff₀ hEpos]
    nlinarith [e1, e2, t1, t2,
      mul_nonneg (show (0:ℝ) ≤ 2.37945 - aT by linarith) (show (0:ℝ) ≤ 2.37945 + aT by linarith),
      mul_nonneg (show (0:ℝ) ≤ aE - 0.04034 by linarith) (show (0:ℝ) ≤ aE + 0.04034 by linarith)]

/-! ## §6 — assembled -/

/-- **REAL (capstone) — the lepton mass ratios as tightly-bracketing checked theorems.** `m_μ/m_e ∈
(206.6, 206.9)` (PDG 206.77) and `m_τ/m_e ∈ (3475, 3480)` (PDG 3477), from the Koide cubic at the closure
phase `δ=2/9`, via the elementary two-step half-angle bound — the docstring numbers as machine-checked
brackets. -/
theorem lepton_mass_ratios_bracketed :
    ((206.6 : ℝ) < mMu / mE ∧ mMu / mE < 206.9) ∧
    ((3475 : ℝ) < mTau / mE ∧ mTau / mE < 3480) :=
  ⟨mass_ratio_mu_e, mass_ratio_tau_e⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry).** The lepton ratios as tight checked brackets: `m_μ/m_e ∈ (206.6,206.9)` (PDG 206.77),
   `m_τ/m_e ∈ (3475,3480)` (PDG 3477), from the cubic at `δ=2/9`. The precision comes from the
   **half-angle identity applied twice** (`2/9 ← 1/9 ← 1/18`: `cos(2θ)=1−2sin²θ`, `sin(2θ)=2sinθcosθ`),
   so `sin/cos(2/9)` are built from `sin_bound`/`cos_bound` at the base angle `1/18` (~250× sharper than
   evaluating at `2/9`) — ELEMENTARY, no analysis machinery (no Taylor-remainder / derivative-monotonicity).
   Two steps are *necessary*: `√m_e ≈ 0.0403` is a near-cancellation that amplifies the angle error ~25×,
   so one step (`1/9`) leaves `mμ/me` only in `[206.4, 207.1]`, busting `< 207`.

2. **No fit, content check.** The closure value `δ=2/9` is the shadow input; the ratios are *computed*
   from it, never adjusted toward data. The capstones are `nlinarith` over derived bounds, not
   `rfl`/`decide` over hardcoded values; the masses are the squared amplitudes (`x(x)=x`). 0-new-axiom; NO `native_decide`.
-/

#print axioms mass_ratio_mu_e
#print axioms mass_ratio_tau_e
#print axioms lepton_mass_ratios_bracketed

end RET.Foundations.GroundedRoutes.Correspondences.LeptonMassRatioBounds
