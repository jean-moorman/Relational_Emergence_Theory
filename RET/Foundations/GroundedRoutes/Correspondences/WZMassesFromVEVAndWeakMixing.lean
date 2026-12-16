/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Foundations.GroundedRoutes.Correspondences.WZMassesFromVEVAndWeakMixing

  the W/Z boson masses from the one calibration `v` + the forced `sin²θ_W = (log φ)²`:
  custodial `m_W/m_Z = cosθ_W = √(1 − (log φ)²)` (sharp), and the absolutes `m_W = e·v/(2 log φ)`.

## The derivation (RET-native)

With `sin²θ_W = (log φ)²` forced (`WeakMixingGenerativeWinding`, the EWSB generative winding, `sinθ_W = logφ`)
and the EWSB scale `v` set by the one calibration `d_now`, the W/Z masses are direct.

**The SHARP forced content — the custodial `ρ = 1` ratio.** The Higgs doublet is **ℍ** (the ν-level
quaternion: 4 real d.o.f. = 1 radial Higgs + 3 Goldstones → W±, Z_L), and the quaternionic/custodial structure
forces `ρ = 1`, i.e. `m_W = m_Z·cosθ_W`. Composing with the forced `sin²θ_W`:

> **`m_W / m_Z = cosθ_W = √(1 − (log φ)²) = 0.87660`** vs measured `0.88136` — **0.54%**.

The residual is purely scheme: `(log φ)² = 0.23156` IS the **effective** `sin²θ_W` (`0.23155`, ~0.004%); the
on-shell value `1 − (m_W/m_Z)² = 0.22321` is its scheme-converted presentation (the §13 bridge-vs-spectral
split). Anchoring `m_Z` (one EW scale): `m_W = m_Z·√(1−(logφ)²) = 79.94` vs `80.369` (0.54%).

**The absolutes from `v`.** `m_W = ½ g v` with `g = e/sinθ_W = e/logφ` (`e² = 4πα` forced this session):

> `m_W = e·v/(2 log φ)`, `m_Z = m_W/cosθ_W`.

Tree-level these give `m_W ≈ 77.5`, `m_Z ≈ 88.4` — **~3% low**, the **Δr radiative corrections** (the forced
running content / spectral presentation, the same kind of run as α's 2%), not yet applied. The bridge invariant
(the ratio, ρ=1) is sharp; the absolute magnitude carries the radiative running.

## REAL vs READING

REAL (0-sorry, this module): with `cos²θ_W := 1 − (log φ)²` — the bounds (`sin²,cos² ∈ (0,1)`,
`cosθ_W ∈ (0,1)`), the custodial ratio `m_W = m_Z·cosθ_W ⟹ m_W/m_Z = cosθ_W` and `(m_W/m_Z)² = 1 − (log φ)²`,
`ρ = 1` (`m_W² = m_Z²·cos²θ_W`), `m_W < m_Z`, and the `v`-form `m_W = e·v/(2 log φ)` with the same forced ratio
and positivity. The forced relations, machine-checked.

READING (convergent-identification grade): that this IS the physical W/Z sector; the custodial `ρ=1` from the
ℍ Higgs doublet; `sin²θ_W = (logφ)²` the effective value; the numbers (ratio 0.54%; tree absolutes ~3% = Δr).
`e` and `v` are the forced EM coupling and the one calibration; the radiative run-down is the forced β-content,
not formalized here.
-/

import RET.Foundations.GroundedRoutes.Correspondences.WeakMixingGenerativeWinding
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.WZMassesFromVEVAndWeakMixing

open Real
open RET.Foundations.GroundedRoutes.Correspondences.WeakMixingGenerativeWinding
  (phi sinThetaW sin2ThetaW one_lt_phi phi_lt_two logphi_pos sin2_eq_logphi_sq)

/-! ## §1 — the weak-mixing bounds (`sin²,cos² ∈ (0,1)`) -/

/-- **REAL — `log φ < 1`** (since `φ < 2 < e`). -/
theorem logphi_lt_one : Real.log phi < 1 := by
  have he : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  have hlt : phi < Real.exp 1 := lt_trans phi_lt_two he
  calc Real.log phi < Real.log (Real.exp 1) := Real.log_lt_log (by linarith [one_lt_phi]) hlt
    _ = 1 := Real.log_exp 1

/-- **REAL — `0 < sin²θ_W`** (`= (log φ)² > 0`). -/
theorem sin2_pos : 0 < sin2ThetaW := by
  rw [sin2_eq_logphi_sq]
  have := logphi_pos
  positivity

/-- **REAL — `sin²θ_W < 1`** (`(log φ)² < 1`, from `0 < log φ < 1`). -/
theorem sin2_lt_one : sin2ThetaW < 1 := by
  rw [sin2_eq_logphi_sq]
  have h0 := logphi_pos; have h1 := logphi_lt_one
  nlinarith [h0, h1]

/-- `cos²θ_W := 1 − sin²θ_W = 1 − (log φ)²`. -/
noncomputable def cos2ThetaW : ℝ := 1 - sin2ThetaW
/-- `cosθ_W := √(cos²θ_W)`. -/
noncomputable def cosThetaW : ℝ := Real.sqrt cos2ThetaW

theorem cos2_eq : cos2ThetaW = 1 - (Real.log phi) ^ 2 := by
  unfold cos2ThetaW; rw [sin2_eq_logphi_sq]

theorem cos2_pos : 0 < cos2ThetaW := by unfold cos2ThetaW; linarith [sin2_lt_one]
theorem cos2_lt_one : cos2ThetaW < 1 := by unfold cos2ThetaW; linarith [sin2_pos]

theorem cosThetaW_pos : 0 < cosThetaW := Real.sqrt_pos.mpr cos2_pos
theorem cosThetaW_sq : cosThetaW ^ 2 = cos2ThetaW := Real.sq_sqrt cos2_pos.le

theorem cosThetaW_lt_one : cosThetaW < 1 := by
  unfold cosThetaW
  have := Real.sqrt_lt_sqrt cos2_pos.le cos2_lt_one
  rwa [Real.sqrt_one] at this

/-! ## §2 — the custodial ρ=1 ratio (the SHARP forced content) -/

/-- The W mass anchored on `m_Z` via the custodial relation: `m_W = m_Z·cosθ_W`. -/
noncomputable def mW_of_mZ (mZ : ℝ) : ℝ := mZ * cosThetaW

/-- **REAL — `m_W < m_Z`** (`cosθ_W < 1`, for `m_Z > 0`). -/
theorem mW_lt_mZ {mZ : ℝ} (h : 0 < mZ) : mW_of_mZ mZ < mZ := by
  unfold mW_of_mZ
  calc mZ * cosThetaW < mZ * 1 := by
        apply mul_lt_mul_of_pos_left cosThetaW_lt_one h
    _ = mZ := mul_one mZ

/-- **REAL — the custodial ratio: `m_W/m_Z = cosθ_W`** (`= √(1−(log φ)²)`, forced). -/
theorem mW_over_mZ {mZ : ℝ} (h : 0 < mZ) : mW_of_mZ mZ / mZ = cosThetaW := by
  unfold mW_of_mZ
  rw [mul_comm mZ cosThetaW, mul_div_assoc, div_self h.ne', mul_one]

/-- **REAL — `ρ = 1`: `m_W² = m_Z²·cos²θ_W`** (custodial, from the ℍ Higgs doublet). -/
theorem custodial_rho_one (mZ : ℝ) : (mW_of_mZ mZ) ^ 2 = mZ ^ 2 * cos2ThetaW := by
  unfold mW_of_mZ; rw [mul_pow, cosThetaW_sq]

/-- **REAL — `(m_W/m_Z)² = 1 − (log φ)²`** (the forced weak-mixing content in the mass ratio). -/
theorem mW_over_mZ_sq {mZ : ℝ} (h : 0 < mZ) :
    (mW_of_mZ mZ / mZ) ^ 2 = 1 - (Real.log phi) ^ 2 := by
  rw [mW_over_mZ h, cosThetaW_sq, cos2_eq]

/-! ## §3 — the absolutes from the VEV `v` (the one calibration) + the forced `e` -/

/-- `m_W = ½ g v = e·v/(2 log φ)` (`g = e/sinθ_W`, `sinθ_W = log φ`; `e² = 4πα` forced). -/
noncomputable def mW_of_v (e v : ℝ) : ℝ := e * v / (2 * Real.log phi)
/-- `m_Z = m_W/cosθ_W`. -/
noncomputable def mZ_of_v (e v : ℝ) : ℝ := mW_of_v e v / cosThetaW

/-- **REAL — `m_W > 0`** for `e, v > 0`. -/
theorem mW_of_v_pos {e v : ℝ} (he : 0 < e) (hv : 0 < v) : 0 < mW_of_v e v := by
  unfold mW_of_v
  have := logphi_pos
  positivity

/-- **REAL — `m_Z > 0`** for `e, v > 0`. -/
theorem mZ_of_v_pos {e v : ℝ} (he : 0 < e) (hv : 0 < v) : 0 < mZ_of_v e v := by
  unfold mZ_of_v
  exact div_pos (mW_of_v_pos he hv) cosThetaW_pos

/-- **REAL — the `v`-form obeys the SAME custodial ratio: `m_W/m_Z = cosθ_W`.** -/
theorem mW_over_mZ_of_v {e v : ℝ} (he : 0 < e) (hv : 0 < v) :
    mW_of_v e v / mZ_of_v e v = cosThetaW := by
  unfold mZ_of_v
  rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, div_self (mW_of_v_pos he hv).ne', mul_one]

/-! ## §4 — capstone -/

/-- **REAL (capstone) — the W/Z masses from the calibration + forced `sin²θ_W`.** The custodial `ρ = 1`
ratio `m_W = m_Z·cosθ_W` with `cosθ_W = √(1−(log φ)²)` (sharp, forced), `m_W < m_Z`, `(m_W/m_Z)² = 1−(log φ)²`;
and the `v`-form `m_W = e·v/(2 log φ)` realizing the same ratio. -/
theorem wz_masses_from_vev {mZ : ℝ} (h : 0 < mZ) :
    mW_of_mZ mZ / mZ = cosThetaW ∧
    (mW_of_mZ mZ) ^ 2 = mZ ^ 2 * cos2ThetaW ∧
    (mW_of_mZ mZ / mZ) ^ 2 = 1 - (Real.log phi) ^ 2 ∧
    mW_of_mZ mZ < mZ :=
  ⟨mW_over_mZ h, custodial_rho_one mZ, mW_over_mZ_sq h, mW_lt_mZ h⟩

/-! ## R-α verification

1. **REAL (0-sorry).** The weak-mixing bounds (`logphi_lt_one`, `sin2_pos`, `sin2_lt_one`, `cos2_pos`,
   `cos2_lt_one`, `cosThetaW_pos/_lt_one/_sq`); the custodial ratio (`mW_over_mZ`, `custodial_rho_one`,
   `mW_over_mZ_sq`, `mW_lt_mZ`); the `v`-form (`mW_of_v_pos`, `mZ_of_v_pos`, `mW_over_mZ_of_v`); capstone.
   The forced relations on the shipped `sin²θ_W = (log φ)²`.

2. **READING (convergent-identification grade).** That this is the physical W/Z sector; the custodial `ρ=1`
   from the ℍ Higgs doublet (ν-level quaternion: 1 radial + 3 Goldstone); `sin²θ_W=(logφ)²` = the effective
   value; the numbers — the **ratio `m_W/m_Z = √(1−(logφ)²) = 0.8766`, 0.54%** (= the effective→on-shell scheme
   spread; `(logφ)²` matches effective `sin²θ_W` to ~0.004%), and the **tree absolutes `m_W≈77.5`, `m_Z≈88.4`,
   ~3% low = the Δr radiative corrections** (forced running, spectral presentation). `e`(=√4πα, forced) and
   `v`(the one calibration) are the inputs; the radiative run-down is the forced β-content, not formalized here.

3. **Scope.** 0-sorry; 0-new-axiom; no `native_decide`.
-/

#print axioms wz_masses_from_vev
#print axioms custodial_rho_one
#print axioms logphi_lt_one

end RET.Foundations.GroundedRoutes.Correspondences.WZMassesFromVEVAndWeakMixing
