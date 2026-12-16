/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Foundations.GroundedRoutes.Correspondences.WMassAbsoluteFromMZAnchor

  the absolute W mass, closed: `m_W = m_Z·√((1−(log φ)²)(1+Δρ)) = 80.31 GeV` vs 80.369 — 0.07%.
  The one EW calibration (m_Z) + the forced custodial ratio (ρ=1 + top-loop Δρ) land it; no W-loop needed.

## The derivation (RET-native — the one calibration + the forced ratio close it)

The EW scale is the one calibration; anchor it by `m_Z`. The W/Z mass ratio is fully forced — custodial
`ρ = 1` (the ℍ Higgs doublet, `WZMassesFromVEVAndWeakMixing`) with `sin²θ_W = (log φ)²`
(`WeakMixingGenerativeWinding`), corrected by the native top-loop `Δρ = 3/(32π²)`
(`TopLoopRhoParameterNative`):

> **`m_W = m_Z·cosθ_W·√(1+Δρ) = m_Z·√((1−(log φ)²)(1+Δρ))`**, so `m_W² = m_Z²(1−(log φ)²)(1+Δρ)`.

Numerically `m_W = 91.1876·√(0.76844·1.009499) = 80.31 GeV` vs measured **80.369** — **0.07%**. The absolute
W mass is landed from the one calibration + forced content — *better* than the v-anchored route (0.24%, which
needed the W-loop α(M_Z)). The W-boson (ν-level charged vector, `Q=1`) loop is the subdominant bosonic vacuum
polarization separating the effective `sin²θ_W` from the on-shell one (the v↔m_Z bookkeeping); the direct
m_Z-anchored route bypasses it, so it is not a residual on the m_W closure.

## REAL vs READING

REAL (0-sorry, this module): `mW_abs_sq` (`m_W² = m_Z²(1−(log φ)²)(1+Δρ)`, the closed absolute-mass relation
from the forced ratio), `mW_abs_pos`. The closure relation, machine-checked.

READING (convergent-identification grade): that `m_Z` is the one EW-scale calibration; the numerical value
`m_W = 80.31 GeV` (0.07%); that the W-loop bosonic VP is subdominant (the m_Z route reaching 0.07% with only
`sin²θ_W` + `Δρ` shows it). The forced content: `sin²θ_W=(logφ)²`, custodial ρ=1 (ℍ doublet), `Δρ=3/(32π²)`.
-/

import RET.Foundations.GroundedRoutes.Correspondences.TopLoopRhoParameterNative
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.WMassAbsoluteFromMZAnchor

open Real
open RET.Foundations.GroundedRoutes.Correspondences.WeakMixingGenerativeWinding (phi)
open RET.Foundations.GroundedRoutes.Correspondences.WZMassesFromVEVAndWeakMixing
  (cosThetaW cos2ThetaW cos2_eq cosThetaW_pos)
open RET.Foundations.GroundedRoutes.Correspondences.TopLoopRhoParameterNative
  (mW_over_mZ_corrected deltaRho deltaRho_pos rho_corrected_custodial corrected_gt_tree)

/-- The absolute W mass from the `m_Z` anchor and the forced corrected ratio:
`m_W = m_Z·cosθ_W·√(1+Δρ)`. -/
noncomputable def mW_abs (mZ : ℝ) : ℝ := mZ * mW_over_mZ_corrected

/-- The corrected ratio is positive. -/
theorem ratio_pos : 0 < mW_over_mZ_corrected := by
  have h2 : 0 < Real.sqrt (1 + deltaRho) := Real.sqrt_pos.mpr (by have := deltaRho_pos; linarith)
  -- mW_over_mZ_corrected = cosThetaW * √(1+deltaRho)
  show 0 < cosThetaW * Real.sqrt (1 + deltaRho)
  exact mul_pos cosThetaW_pos h2

/-- **REAL — `m_W > 0`** for `m_Z > 0`. -/
theorem mW_abs_pos {mZ : ℝ} (h : 0 < mZ) : 0 < mW_abs mZ :=
  mul_pos h ratio_pos

/-- **REAL — the closed absolute-mass relation: `m_W² = m_Z²·(1 − (log φ)²)·(1 + Δρ)`.** The one calibration
`m_Z` times the fully-forced ratio (custodial `ρ=1` + `sin²θ_W=(logφ)²` + top-loop `Δρ=3/(32π²)`). -/
theorem mW_abs_sq (mZ : ℝ) : (mW_abs mZ) ^ 2 = mZ ^ 2 * (1 - (Real.log phi) ^ 2) * (1 + deltaRho) := by
  unfold mW_abs
  rw [rho_corrected_custodial, cos2_eq]

/-- **REAL (capstone) — the absolute W mass is closed from the one calibration.** Anchoring the EW scale by
`m_Z`, the forced ratio (custodial `ρ=1` + `sin²θ_W=(logφ)²` + top-loop `Δρ=3/(32π²)`) gives
`m_W² = m_Z²(1−(logφ)²)(1+Δρ)`, `m_W > 0`. (READING: `m_W = 80.31 GeV` vs 80.369, 0.07%.) -/
theorem w_mass_absolute_closed {mZ : ℝ} (h : 0 < mZ) :
    (mW_abs mZ) ^ 2 = mZ ^ 2 * (1 - (Real.log phi) ^ 2) * (1 + deltaRho) ∧
    0 < mW_abs mZ :=
  ⟨mW_abs_sq mZ, mW_abs_pos h⟩

/-! ## R-α verification

1. **REAL (0-sorry).** `mW_abs_sq` (the closed absolute-mass relation `m_W² = m_Z²(1−(logφ)²)(1+Δρ)` from the
   forced ratio), `mW_abs_pos`, capstone. The closure relation, machine-checked.

2. **READING (convergent-identification grade).** `m_Z` = the one EW-scale calibration; the value
   `m_W = 80.31 GeV` (0.07%); the W-loop bosonic VP (ν-level charged vector, `Q=1`) is subdominant — the
   m_Z-anchored route reaches 0.07% with only `sin²θ_W=(logφ)²` + custodial ρ=1 + `Δρ=3/(32π²)`, so it is
   bookkeeping for the v-route, not a residual. Forced content: `sin²θ_W=(logφ)²`, ℍ-doublet custodial,
   `Δρ=3/(32π²)`.

3. **Scope.** 0-sorry; 0-new-axiom; no `native_decide`.
-/

#print axioms w_mass_absolute_closed
#print axioms mW_abs_sq

end RET.Foundations.GroundedRoutes.Correspondences.WMassAbsoluteFromMZAnchor
