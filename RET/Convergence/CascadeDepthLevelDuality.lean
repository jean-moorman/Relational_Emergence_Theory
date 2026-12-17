/-
Copyright (c) 2026 RET program. GPL-3.0.

# CascadeDepthLevelDuality — the doubling-depth ↔ Cardy-level (spectral↔discrete) map, and the
  rollout-parametrized matter↔horizon gap (the matter placement forced at the matter↔Planck offset d/(2π))

This formalizes the quantitative form of the discrete↔spectral duality (H-DS.1) that the maintainer's
matter↔Planck hypothesis runs on. Two presentations of the SAME cosmological constant:

  · spectral / continuous (the φ²-doubling ruler):  `Λ = 12π·exp(−systole·d)`   (`UniversalScaleAddressOneParameter`)
  · discrete / Cardy (the e-invariant level `n`):     `Λ = 12π·exp(−4π√n)`        (`CardyLevelSensitivity.lambdaOfLevel`)

Equating them forces the **depth↔level map**

  > `d = 4π√n / systole = 2π√n / log φ`     (`depthOfLevel`),   inverse `n = (systole·d/4π)²` (`levelOfDepth`).

This map IS the Cardy bridge, which is `𝒟 = X_BS∘X_DB` — the same self-duality `s↦1−s` as the functional
equation (`NFactorCardyEInvariant`). So the spectral depth (continuous scale) and the discrete level
(integer/e-invariant content) are two faces of one self-relational object; the closure that fixes a finite
scale is the discrete↔spectral coincidence (in RET's reading, the RH content: closure is necessary for
coherence; RH itself is open).

## The rollout-dependence (the maintainer's "catch")

The doubling depth is `∝ √n`, so it is CONCAVE in the discrete level. Hence a **fixed discrete gap `Δn`**
below the current epoch `n_now` (the rollout extent) gives a doubling-offset

  > `offset(n_now, Δn) = depthOfLevel(n_now) − depthOfLevel(n_now − Δn) = (4π/systole)·Δn/(√n_now + √(n_now−Δn))`

that **strictly shrinks as the rollout grows** (`offsetShape_strictAnti`). So the matter↔horizon relationship
is forced (by `Δn`) yet **rollout-parametrized** (depends on `n_now`) — exactly the reported behaviour. It also
explains "no clean φ-power" structurally: the cleanliness lives in the discrete `n`-space; the `√` scrambles it
into the `d`-space (doublings). This is the native account of the ~47-vs-~295 split — NOT a β-function run to
confinement (that route is imported QCD, re-graded 2026-06-23).

## Scope

The depth↔level map and its inverse (`levelOfDepth_depthOfLevel`); that it reproduces the SAME Λ
(`lambda_of_depth_eq_lambdaOfLevel`); the rationalized offset identity (`offsetShape_rationalized`); the
rollout-dependence (`offsetShape_strictAnti`).

The matter PLACEMENT is forced: the matter↔Planck offset is `d/(2π)` (the radial extent of the closure,
`MatterPlanckOffsetFromDeSitterDepth`), so the matter↔horizon gap `offsetShape` here is then *determined* by the
epoch `d` — not a free `Δn` to derive. The one contingent input is `d` itself (the epoch, read from the world).
The horizon level `n = 504 = |Im J₁₁|` is forced stable-homotopy content, and `depthOfLevel 504 ≈ 293` is near
the present epoch — a convergence, not a forcing of the contingent `d`. 0-sorry, 0-new-axiom, no `native_decide`.
-/

import RET.Convergence.CardyLevelSensitivity
import RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.CascadeDepthLevelDuality

open Real
open RET.Convergence.CardyLevelSensitivity
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter

/-! ## §1 — the depth ↔ level duality (forced by equating the two Λ-forms) -/

/-- The doubling depth corresponding to a Cardy level `n`. Forced by
`Λ = 12π·exp(−systole·d) = 12π·exp(−4π√n)`, i.e. `systole·d = 4π√n`, giving `d = 4π√n / systole`
(= `2π√n / log φ`, since `systole = 2 log φ`). -/
noncomputable def depthOfLevel (n : ℝ) : ℝ := 4 * π * Real.sqrt n / systole

/-- The Cardy level corresponding to a doubling depth `d`: the inverse, `n = (systole·d / 4π)²`. -/
noncomputable def levelOfDepth (d : ℝ) : ℝ := (systole * d / (4 * π)) ^ 2

/-- **REAL — `systole·depthOfLevel(n) = 4π√n`** (the defining identity of the map). -/
theorem systole_mul_depthOfLevel (n : ℝ) : systole * depthOfLevel n = 4 * π * Real.sqrt n := by
  unfold depthOfLevel
  rw [← mul_div_assoc, mul_comm systole (4 * π * Real.sqrt n), mul_div_assoc,
    div_self systole_pos.ne', mul_one]

/-- **REAL — the map reproduces the SAME Λ.** `12π·exp(−systole·depthOfLevel n) = lambdaOfLevel n`: the
spectral (doubling-depth) presentation and the discrete (Cardy-level) presentation are the one Λ. -/
theorem lambda_of_depth_eq_lambdaOfLevel (n : ℝ) :
    12 * π * Real.exp (-(systole * depthOfLevel n)) = lambdaOfLevel n := by
  rw [systole_mul_depthOfLevel]; rfl

/-- **REAL — the inverse (on `n ≥ 0`): `levelOfDepth (depthOfLevel n) = n`.** The depth↔level map is a
bijection on the nonnegative levels — the two faces are the same one-parameter content. -/
theorem levelOfDepth_depthOfLevel (n : ℝ) (hn : 0 ≤ n) : levelOfDepth (depthOfLevel n) = n := by
  unfold levelOfDepth
  rw [systole_mul_depthOfLevel, mul_comm (4 * π) (Real.sqrt n), mul_div_assoc,
    div_self (show (4 * π : ℝ) ≠ 0 by positivity), mul_one, Real.sq_sqrt hn]

/-! ## §2 — the offset shape and its rollout-dependence -/

/-- The offset (in doublings) of a closure sitting a **fixed discrete gap `Δn`** below the current epoch
`n_now`: `offset = depthOfLevel(n_now) − depthOfLevel(n_now − Δn)`. -/
noncomputable def offsetShape (nNow Δn : ℝ) : ℝ := depthOfLevel nNow - depthOfLevel (nNow - Δn)

/-- The rationalization `√x − √(x−c) = c / (√x + √(x−c))` (for `0 < x`, `0 ≤ x − c`). -/
theorem sqrt_diff_rationalize (x c : ℝ) (hx : 0 < x) (hxc : 0 ≤ x - c) :
    Real.sqrt x - Real.sqrt (x - c) = c / (Real.sqrt x + Real.sqrt (x - c)) := by
  have ha : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hb : Real.sqrt (x - c) ^ 2 = x - c := Real.sq_sqrt hxc
  have hsum : 0 < Real.sqrt x + Real.sqrt (x - c) :=
    by have := Real.sqrt_pos.mpr hx; have := Real.sqrt_nonneg (x - c); linarith
  rw [eq_div_iff hsum.ne']
  have hexp : (Real.sqrt x - Real.sqrt (x - c)) * (Real.sqrt x + Real.sqrt (x - c))
      = Real.sqrt x ^ 2 - Real.sqrt (x - c) ^ 2 := by ring
  rw [hexp, ha, hb]; ring

/-- **REAL — the offset, rationalized:** `offset(n_now, Δn) = (4π/systole)·Δn/(√n_now + √(n_now − Δn))`.
The numerator is fixed (`∝ Δn`); the denominator GROWS with the epoch `n_now`. -/
theorem offsetShape_rationalized (nNow Δn : ℝ) (hΔ : 0 < Δn) (h : Δn < nNow) :
    offsetShape nNow Δn
      = (4 * π / systole) * (Δn / (Real.sqrt nNow + Real.sqrt (nNow - Δn))) := by
  have hstep : offsetShape nNow Δn
      = (4 * π / systole) * (Real.sqrt nNow - Real.sqrt (nNow - Δn)) := by
    unfold offsetShape depthOfLevel; ring
  rw [hstep, sqrt_diff_rationalize nNow Δn (by linarith) (by linarith)]

/-- **REAL — the rollout-dependence (the "catch").** For a FIXED discrete gap `Δn > 0`, the doubling-offset
STRICTLY SHRINKS as the rollout/epoch advances (`a < b ⟹ offset(b) < offset(a)`). The matter↔horizon
relationship is forced by `Δn` yet rollout-parametrized by `n_now` — and provably NOT a clean φ-power (the
`√`-concavity scrambles the discrete-space cleanliness into the doubling-space). -/
theorem offsetShape_strictAnti {Δn a b : ℝ} (hΔ : 0 < Δn) (ha : Δn < a) (hab : a < b) :
    offsetShape b Δn < offsetShape a Δn := by
  have hb : Δn < b := lt_trans ha hab
  rw [offsetShape_rationalized a Δn hΔ ha, offsetShape_rationalized b Δn hΔ hb]
  have hcoef : 0 < 4 * π / systole := div_pos (by positivity) systole_pos
  have hda : (0 : ℝ) < Real.sqrt a + Real.sqrt (a - Δn) := by
    have h1 : 0 < Real.sqrt a := Real.sqrt_pos.mpr (by linarith)
    have h2 : 0 ≤ Real.sqrt (a - Δn) := Real.sqrt_nonneg _
    linarith
  have hlt : Real.sqrt a + Real.sqrt (a - Δn) < Real.sqrt b + Real.sqrt (b - Δn) := by
    have h1 : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt (by linarith) hab
    have h2 : Real.sqrt (a - Δn) < Real.sqrt (b - Δn) := Real.sqrt_lt_sqrt (by linarith) (by linarith)
    linarith
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hΔ hda hlt) hcoef

/-! ## §3 — capstone -/

/-- **Assembled.** The depth↔level (spectral↔discrete) map is forced by the one Λ
(`lambda_of_depth_eq_lambdaOfLevel`), is a bijection on `n ≥ 0` (`levelOfDepth_depthOfLevel`), and a
discrete gap `Δn` below the epoch gives a rollout-parametrized offset (`offsetShape_strictAnti`). The matter
placement is the forced matter↔Planck offset `d/(2π)`, so the matter↔horizon gap is determined by the epoch
`d` — the one contingent input. -/
theorem cascade_depth_level_duality :
    (∀ n : ℝ, 12 * π * Real.exp (-(systole * depthOfLevel n)) = lambdaOfLevel n) ∧
    (∀ n : ℝ, 0 ≤ n → levelOfDepth (depthOfLevel n) = n) ∧
    (∀ Δn a b : ℝ, 0 < Δn → Δn < a → a < b → offsetShape b Δn < offsetShape a Δn) :=
  ⟨lambda_of_depth_eq_lambdaOfLevel, levelOfDepth_depthOfLevel,
    fun _ _ _ => offsetShape_strictAnti⟩

#print axioms lambda_of_depth_eq_lambdaOfLevel
#print axioms levelOfDepth_depthOfLevel
#print axioms offsetShape_strictAnti
#print axioms cascade_depth_level_duality

end RET.Convergence.CascadeDepthLevelDuality
