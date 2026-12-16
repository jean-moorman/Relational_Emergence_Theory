/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# GaugeUnificationFromForcedSlopes — the three forced-slope `αInv` lines and gauge coupling unification.

The native running gives the three gauge couplings' reciprocals `αInv_i = 1/g_i²` as affine lines with the
FORCED slopes `cascadeSlope b₀_i`, `b₀ = (7, 19/6, −41/6)` (`ChiralB0FromForcedReps`, via
`GaugeRunningAffineFromBeta`). This module derives what those forced slopes say about unification — without
fitting a unification scale (the offsets are the calibration; the slopes and their ratios are forced).

## The structure

- **The three slopes are pairwise distinct** (`slopes_pairwise_distinct`): `7 ≠ 19/6 ≠ −41/6`. So any two
  couplings' lines cross at a UNIQUE cascade depth (`lines_cross`) — each pair unifies somewhere.
- **Full three-way unification is a forced condition on the offsets** (`three_meet_iff`): the three lines meet
  at one point iff the two pairwise-crossing depths coincide, i.e.
  `(u₂−u₁)(m₂−m₃) = (u₃−u₂)(m₁−m₂)` — a single relation among the calibration offsets `u_i`, with the slopes
  `m_i` forced.
- **The forced unification invariant** (`unification_slope_ratio`): the slope-difference ratio

  > **`(b₀(SU2) − b₀(SU3)) / (b₀(U1) − b₀(SU2)) = 23/60`**

  is a pure forced rational. At a common scale the coupling-offset-differences must sit in this forced ratio
  `(α₂⁻¹−α₃⁻¹) : (α₁⁻¹−α₂⁻¹) = 23 : 60` for the three to unify — RET's forced unification geometry. (The
  `log φ/π` in each slope cancels, leaving the pure `b₀`-ratio.)

So RET forces the *running* (slopes) and the *unification invariant* (`23/60`); whether the three actually
meet is the condition on the calibration offsets (the low-scale coupling values). The unification scale itself
needs the offsets (the calibration), exactly as Move 4 requires.

## REAL vs READING

REAL (0-sorry): `slope_ne_of_b0_ne` / `slopes_pairwise_distinct` (the forced slopes are pairwise distinct);
`lines_cross` (two distinct-slope lines cross at a unique depth); `three_meet_iff` (the three-way unification
condition on the offsets); `unification_slope_ratio` (`= 23/60`, forced). Elementary affine geometry + the
forced rationals.

READING (cited): that the three lines are the SM gauge couplings' `αInv` (`GaugeRunningAffineFromBeta`); that
the offsets `u_i` are the low-scale coupling values (calibration); that meeting = unification. The
dimensionful unification scale needs the offsets (calibration).
-/

import RET.Foundations.GroundedRoutes.Correspondences.GaugeRunningAffineFromBeta
import Mathlib

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.GaugeUnificationFromForcedSlopes

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
open RET.Foundations.GroundedRoutes.Correspondences.GaugeRunningAffineFromBeta
open RET.Convergence.ChiralB0FromForcedReps

/-! ## §1 — the three forced slopes are pairwise distinct -/

/-- **REAL — distinct `b₀` give distinct slopes** (`cascadeSlope` is injective, since `log φ/π ≠ 0`). -/
theorem slope_ne_of_b0_ne {a b : ℚ} (h : a ≠ b) : cascadeSlope a ≠ cascadeSlope b := by
  rw [cascadeSlope_eq, cascadeSlope_eq, mul_div_assoc, mul_div_assoc]
  intro heq
  have hd : Real.log phi / Real.pi ≠ 0 := by
    have h1 := Real.log_pos one_lt_phi; have h2 := Real.pi_pos; positivity
  exact h (by exact_mod_cast mul_right_cancel₀ hd heq)

/-- **REAL — the three forced gauge slopes are pairwise distinct** (`7 ≠ 19/6 ≠ −41/6`), so each pair of
couplings' lines crosses at a unique cascade depth. -/
theorem slopes_pairwise_distinct :
    cascadeSlope b0SU3 ≠ cascadeSlope b0SU2 ∧
    cascadeSlope b0SU2 ≠ cascadeSlope b0U1 ∧
    cascadeSlope b0SU3 ≠ cascadeSlope b0U1 := by
  refine ⟨slope_ne_of_b0_ne ?_, slope_ne_of_b0_ne ?_, slope_ne_of_b0_ne ?_⟩
  · rw [b0_SU3, b0_SU2]; norm_num
  · rw [b0_SU2, b0_U1]; norm_num
  · rw [b0_SU3, b0_U1]; norm_num

/-! ## §2 — two distinct-slope lines cross at a unique depth (pairwise unification) -/

/-- The depth where two affine lines (slopes `mi ≠ mj`, values `ui, uj` at reference `s0`) cross. -/
noncomputable def crossDepth (ui uj s0 mi mj : ℝ) : ℝ := s0 + (uj - ui) / (mi - mj)

/-- **REAL — two distinct-slope lines meet at `crossDepth`.** Any pair of gauge couplings unifies at a unique
cascade depth (the forced slopes being distinct). -/
theorem lines_cross (ui uj s0 mi mj : ℝ) (h : mi ≠ mj) :
    ui + mi * (crossDepth ui uj s0 mi mj - s0) = uj + mj * (crossDepth ui uj s0 mi mj - s0) := by
  unfold crossDepth
  have hd : mi - mj ≠ 0 := sub_ne_zero.mpr h
  field_simp
  ring

/-! ## §3 — three-way unification: the forced condition on the offsets -/

/-- **REAL — the three lines meet at one point iff the pairwise crossings coincide.** With slopes `m_i`
(forced) and offsets `u_i` (calibration), three-way unification is the single relation
`(u₂−u₁)(m₂−m₃) = (u₃−u₂)(m₁−m₂)`. -/
theorem three_meet_iff (u1 u2 u3 s0 m1 m2 m3 : ℝ) (h12 : m1 ≠ m2) (h23 : m2 ≠ m3) :
    crossDepth u1 u2 s0 m1 m2 = crossDepth u2 u3 s0 m2 m3 ↔
      (u2 - u1) * (m2 - m3) = (u3 - u2) * (m1 - m2) := by
  unfold crossDepth
  rw [add_right_inj, div_eq_div_iff (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h23)]

/-! ## §4 — the forced unification invariant -/

/-- **REAL — the forced unification invariant: the slope-difference ratio is `23/60`.** The `log φ/π` cancels,
leaving the pure forced `b₀`-ratio `(b₀(SU2)−b₀(SU3)) / (b₀(U1)−b₀(SU2)) = (−23/6)/(−10) = 23/60`. At a common
scale the coupling-offset-differences must sit in this ratio for the three to unify. -/
theorem unification_slope_ratio : (b0SU2 - b0SU3) / (b0U1 - b0SU2) = 23 / 60 := by
  rw [b0_SU2, b0_SU3, b0_U1]; norm_num

/-! ## §5 — assembled -/

/-- **REAL (capstone) — gauge unification from the forced slopes.** (1) the three forced slopes are pairwise
distinct, so each pair of couplings crosses at a unique cascade depth (`lines_cross`); (2) full three-way
unification is the forced condition `(u₂−u₁)(m₂−m₃) = (u₃−u₂)(m₁−m₂)` on the calibration offsets; (3) the
forced unification invariant is the slope-difference ratio `23/60`. RET forces the running (slopes) and the
unification geometry (`23/60`); the unification scale needs the offsets (the calibration). -/
theorem gauge_unification_structure :
    (cascadeSlope b0SU3 ≠ cascadeSlope b0SU2 ∧
      cascadeSlope b0SU2 ≠ cascadeSlope b0U1 ∧
      cascadeSlope b0SU3 ≠ cascadeSlope b0U1) ∧
    (∀ ui uj s0 mi mj : ℝ, mi ≠ mj →
      ui + mi * (crossDepth ui uj s0 mi mj - s0) = uj + mj * (crossDepth ui uj s0 mi mj - s0)) ∧
    (b0SU2 - b0SU3) / (b0U1 - b0SU2) = 23 / 60 :=
  ⟨slopes_pairwise_distinct, lines_cross, unification_slope_ratio⟩

#print axioms slopes_pairwise_distinct
#print axioms lines_cross
#print axioms three_meet_iff
#print axioms unification_slope_ratio
#print axioms gauge_unification_structure

end RET.Foundations.GroundedRoutes.Correspondences.GaugeUnificationFromForcedSlopes
