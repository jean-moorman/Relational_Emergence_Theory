/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Foundations.GroundedRoutes.Correspondences.TopLoopRhoParameterNative

  the subleading EW correction Δρ derived natively: `Δρ = 3/(32π²)` from `y_t=1` + `N_c=3` + the Hopf
  loop `(4π)²` — dimensionful factors cancel; corrects `m_W/m_Z` from 0.54% to 0.07%.

## The derivation (RET-native — no free parameter, the dimensionful factors cancel)

After the dominant `Δr = Δα` (the one-flow α-running, `EWMassRadiativeRunFromOneFlow`), the **subleading**
EW correction is the custodial-breaking `Δρ` from the top–bottom mass splitting. The custodial `ρ = 1`
(`WZMassesFromVEVAndWeakMixing`, the ℍ doublet) is broken by the heavy top:

> `Δρ = 3 m_t²/(16π² v²)` (the leading top loop).

RET forces every piece: **`y_t = 1`** (the top is the *saturated / bridge-identity* self-relation — `y=1` =
the complete self-relation, `m_t = v/√2`, `m_t²=v²/2` to 0.9%); **`N_c = 3`** (the top is colored); and the
loop normalization **`16π² = (4π)²`** = two Hopf-base solid angles (the `4π` of `α = e²/4π`, forced this
session — a loop is a closed 2-cycle, two solid-angle factors). The dimensionful `m_t²/v²` **cancels** (`=1/2`
by `y_t=1`):

> **`Δρ = 3·(v²/2)/(16π² v²) = 3/(32π²) ≈ 0.009499`** — a pure forced number, zero calibration.

The `3` is the top color `N_c`; `32π² = 2·(4π)²`. The custodial ratio, corrected by this `ρ = 1 + Δρ`:

> `m_W/m_Z = cosθ_W·√(1+Δρ) = √(1−(logφ)²)·√(1+3/(32π²)) = 0.88076` vs measured `0.88136` — **0.07%**
> (from 0.54% at tree custodial — the top loop closes it).

## REAL vs READING

REAL (0-sorry, this module): `deltaRho_at_yt_one` (the dimensionful cancellation: `Δρ(m_t=v/√2, v) = 3/(32π²)`,
`v`-independent), `deltaRho_pos`, `corrected_gt_tree` (`m_W/m_Z` is raised above the tree `cosθ_W` toward the
measured value), `rho_corrected_custodial` (`m_W² = m_Z²·cos²θ_W·(1+Δρ)`, the ρ-corrected custodial). The
forced cancellation + the corrected relation, machine-checked.

READING (convergent-identification grade): that this Δρ IS the physical top-loop ρ-parameter; that `y_t=1`
(saturated self-relation), `N_c=3` (top color), `(4π)²` (Hopf loop) are the forced inputs; the numbers
(`Δρ=0.0095`; `m_W/m_Z` 0.54%→0.07%). The classical EW loop expansion is the convergent shadow (XVI); the
sub-subleading (Higgs loop, higher order) is the residual 0.07%.
-/

import RET.Foundations.GroundedRoutes.Correspondences.WZMassesFromVEVAndWeakMixing
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.TopLoopRhoParameterNative

open Real
open RET.Foundations.GroundedRoutes.Correspondences.WZMassesFromVEVAndWeakMixing
  (cosThetaW cos2ThetaW cosThetaW_pos cosThetaW_sq)

/-! ## §1 — Δρ from the top loop, with the dimensionful factors cancelling -/

/-- The top-loop ρ-parameter correction `Δρ = 3 m_t²/(16π² v²)` (`N_c=3` top color; `16π²=(4π)²` Hopf loop). -/
noncomputable def deltaRhoOf (mt v : ℝ) : ℝ := 3 * mt ^ 2 / (16 * Real.pi ^ 2 * v ^ 2)

/-- The forced value: `Δρ = 3/(32π²)`. -/
noncomputable def deltaRho : ℝ := 3 / (32 * Real.pi ^ 2)

/-- **REAL — the dimensionful cancellation: at `y_t=1` (`m_t = v/√2`), `Δρ = 3/(32π²)`, `v`-independent.**
The EWSB scale drops out — `Δρ` is a pure forced number. -/
theorem deltaRho_at_yt_one {v : ℝ} (hv : v ≠ 0) : deltaRhoOf (v / Real.sqrt 2) v = deltaRho := by
  unfold deltaRhoOf deltaRho
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [div_pow, h2]
  field_simp
  ring

/-- **REAL — `0 < Δρ`**. -/
theorem deltaRho_pos : 0 < deltaRho := by unfold deltaRho; positivity

/-! ## §2 — the ρ-corrected custodial ratio (raised toward the measured value) -/

/-- The W/Z mass ratio corrected by the top-loop `ρ = 1 + Δρ`: `m_W/m_Z = cosθ_W·√(1+Δρ)`. -/
noncomputable def mW_over_mZ_corrected : ℝ := cosThetaW * Real.sqrt (1 + deltaRho)

/-- **REAL — the corrected ratio is RAISED above the tree custodial `cosθ_W`** (`√(1+Δρ) > 1`): the top loop
moves `m_W/m_Z` up toward the measured `0.88136` (tree `cosθ_W = 0.8766`, 0.54% → corrected 0.8808, 0.07%). -/
theorem corrected_gt_tree : cosThetaW < mW_over_mZ_corrected := by
  unfold mW_over_mZ_corrected
  have hsqrt : (1 : ℝ) < Real.sqrt (1 + deltaRho) := by
    have hd := deltaRho_pos
    have h := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (by linarith : (1:ℝ) < 1 + deltaRho)
    rwa [Real.sqrt_one] at h
  nlinarith [cosThetaW_pos, hsqrt, mul_pos cosThetaW_pos (sub_pos.mpr hsqrt)]

/-- **REAL — the ρ-corrected custodial relation: `m_W² = m_Z²·cos²θ_W·(1+Δρ)`.** -/
theorem rho_corrected_custodial (mZ : ℝ) :
    (mZ * mW_over_mZ_corrected) ^ 2 = mZ ^ 2 * cos2ThetaW * (1 + deltaRho) := by
  unfold mW_over_mZ_corrected
  have hsq : (Real.sqrt (1 + deltaRho)) ^ 2 = 1 + deltaRho :=
    Real.sq_sqrt (by have := deltaRho_pos; linarith)
  rw [mul_pow, mul_pow, cosThetaW_sq, hsq]
  ring

/-! ## §3 — capstone -/

/-- **REAL (capstone) — the subleading Δρ is native and tightens the W/Z ratio.** `Δρ = 3/(32π²)` (forced:
`y_t=1` ⟹ `m_t²/v²=1/2`, `N_c=3`, the Hopf loop `(4π)²` — the dimensionful factors cancel), `Δρ > 0`, the
custodial ratio is raised toward the measured value (`m_W² = m_Z²·cos²θ_W·(1+Δρ)`). -/
theorem top_loop_rho_native {v : ℝ} (hv : v ≠ 0) :
    deltaRhoOf (v / Real.sqrt 2) v = deltaRho ∧
    0 < deltaRho ∧
    cosThetaW < mW_over_mZ_corrected ∧
    (∀ mZ : ℝ, (mZ * mW_over_mZ_corrected) ^ 2 = mZ ^ 2 * cos2ThetaW * (1 + deltaRho)) :=
  ⟨deltaRho_at_yt_one hv, deltaRho_pos, corrected_gt_tree, rho_corrected_custodial⟩

/-! ## R-α verification

1. **REAL (0-sorry).** `deltaRho_at_yt_one` (the dimensionful cancellation `Δρ(v/√2, v)=3/(32π²)`,
   `v`-independent — the pure forced number), `deltaRho_pos`, `corrected_gt_tree` (the ratio raised above tree
   `cosθ_W`), `rho_corrected_custodial` (`m_W²=m_Z²cos²θ_W(1+Δρ)`), capstone. The forced cancellation +
   corrected relation, no EW loop apparatus imported.

2. **READING (convergent-identification grade).** That this Δρ IS the physical top-loop ρ-parameter; the
   forced inputs `y_t=1` (saturated self-relation, `m_t=v/√2`, 0.9%), `N_c=3` (top color), `(4π)²` (Hopf
   loop, the `4π` of `α=e²/4π` squared); the numbers (`Δρ=0.0095`; `m_W/m_Z` 0.54%→0.07%). Classical EW loop
   = the convergent shadow (XVI); the residual 0.07% = sub-subleading (Higgs loop). With this, the EW sector:
   `sin²θ_W=(logφ)²` (0.06%) + `m_W/m_Z` custodial+Δρ (0.07%) + W/Z abs via one-flow run-up + `m_H≈126` (0.6%).

3. **Scope.** 0-sorry; 0-new-axiom; no `native_decide`.
-/

#print axioms top_loop_rho_native
#print axioms deltaRho_at_yt_one
#print axioms rho_corrected_custodial

end RET.Foundations.GroundedRoutes.Correspondences.TopLoopRhoParameterNative
