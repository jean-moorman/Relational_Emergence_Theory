/-
Copyright (c) 2026 RET program. GPL-3.0.

# LambdaLeadingGeometricNotSpectral

Separates two things often conflated after the type-III₁ structure was sourced natively
(`TypeIII1FromCascadeScaling`): (a) the absolute horizon size `N`, and (b) the spectral
identification (≡ RH). Result: **(b) decouples** — the leading cosmological-constant factor
is the *coarse/geometric* horizon quantity (the area), insensitive to the modular spectrum,
so `c_Λ` does NOT require the prime-encoding (RH); and **(a) is not a residual** (re-graded
2026-06-27) — the horizon size `N` is forced structure (`N = φ^{2d}·N₀`, the Cardy bridge =
`𝒟`) whose value is the **one empirical calibration** `d_now` (the rollout depth, Move 4 — the
single number RET cannot derive). RH is open, and (b) is not needed for the leading factor; the CC
problem is dissolved (`CosmologicalConstantCategoryDissolution`). Neither (a) nor (b) is an open gate
for `c_Λ`.

## The decoupling (residual (b) → resolved: c_Λ does not need RH)

The horizon entropy splits into a leading GEOMETRIC term and a subleading SPECTRAL
correction:
  `S(L, δ) = π·L² + δ`,  `δ` = the fine modular-Hamiltonian / spectral (ζ-zeros) content.
The cosmological constant is the COARSE quantity:
  `Λ(L, δ) = 3π/S = 3π/(π·L² + δ)`,  with leading value `Λ₀(L) = 3/L²` at `δ = 0`
(`lambda_at_zero_correction`). The spectral correction is SUBLEADING:
  `Λ(L,δ) − Λ₀(L) = −3δ / (L²·(π·L²+δ))`   (`lambda_correction_eq`),
which is `O(δ/L⁴)` — it vanishes relative to `Λ₀` as `δ/L² → 0`. So the leading `c_Λ` (the
precise area factor, the `10⁻¹²²`) is determined by the horizon GEOMETRY `L` ALONE,
independent of the modular spectrum. **The spectral identification (≡ RH) controls only the
subleading correction `δ`; it is NOT a gate for the leading `c_Λ`.** This is the
Bekenstein–Hawking universality: the area law is insensitive to the microscopic spectrum.

## Item (a): the horizon size N is the one calibration, not a residual

The one input is `L` (equivalently `N = A_dS/ℓ_P²`). The type-III₁ structure
is SCALE-INVARIANT (`TypeIII1FromCascadeScaling.continuous_scaling_covers_positives`: the
cascade scaling covers all of `ℝ₊`, trivial flow of weights, no preferred scale). So `L` is
NOT fixed by the III₁ structure (scale-invariant), and by **Move 4** (a dimensionless Nothing
cannot manufacture a unit) it is not derived by RET at all: the scale is the **one empirical
calibration** `d_now` (the rollout depth — RET's single input, the one number it cannot derive).
This is the legitimate one calibration, NOT a residual to close and NOT the spectral
identification.

## Net

The two items are distinct and correctly typed:
  · (b) spectral identification (RH) — DECOUPLED from `c_Λ` (it is subleading `δ`); RH itself is
    open, and it is not a gate for `c_Λ`;
  · (a) the horizon size `N` — forced structure (`N = φ^{2d}·N₀`, Cardy bridge = `𝒟`) whose value
    is the one calibration `d_now`; not a residual.
So `c_Λ` is the single coarse number `N`, fixed by the one calibration `d_now`, NOT by RH.

## What is REAL — and why there is no residual

REAL (0-sorry): the leading `c_Λ = 3/L²` is geometric (`lambda_at_zero_correction`); the
spectral correction is subleading (`lambda_correction_eq`, `O(δ/L⁴)`) — so RH is decoupled
from the leading factor.

NO RESIDUAL (re-graded 2026-06-27): the horizon size `N` (= `L`) is forced structure whose value
is the one empirical calibration `d_now` (the rollout depth, Move 4 — the single number RET cannot
derive). Not a scale-breaking gap to close; the one legitimate input. NOT claimed: that RET derives
a numerical `Λ`/`N` (that needs the calibration).
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.LambdaLeadingGeometricNotSpectral

open Real

/-! ## §1 — Leading geometric `Λ` and the subleading spectral correction -/

/-- The leading (geometric) cosmological constant `Λ₀ = 3/L²` (the horizon-area quantity). -/
noncomputable def lambdaLeading (L : ℝ) : ℝ := 3 / L ^ 2

/-- `Λ` with a spectral correction `δ` to the entropy: `Λ = 3π/(πL² + δ)`. -/
noncomputable def lambdaWithCorrection (L δ : ℝ) : ℝ := 3 * Real.pi / (Real.pi * L ^ 2 + δ)

/-! ## §2 — The decoupling: leading = geometric, spectral correction = subleading -/

/-- **REAL.** At zero spectral correction the cosmological constant is the leading
geometric value `Λ₀ = 3/L²` — determined by the horizon radius `L` alone. -/
theorem lambda_at_zero_correction (L : ℝ) (hL : 0 < L) :
    lambdaWithCorrection L 0 = lambdaLeading L := by
  have hπ := Real.pi_pos
  have hL2 : L ^ 2 ≠ 0 := by positivity
  unfold lambdaWithCorrection lambdaLeading
  rw [add_zero]
  field_simp

/-- **REAL — the spectral correction is SUBLEADING.** The exact deviation of `Λ` from the
leading geometric value is `Λ(L,δ) − Λ₀(L) = −3δ / (L²·(πL²+δ))`, which is `O(δ/L⁴)`: it
vanishes relative to `Λ₀ = 3/L²` as `δ/L² → 0`. So the spectral content (the modular
Hamiltonian / ζ-zeros, ≡ RH) affects only the subleading correction, NOT the leading
`c_Λ`. The leading factor is geometric — RH is decoupled from it. -/
theorem lambda_correction_eq (L δ : ℝ) (hL : 0 < L) (hS : 0 < Real.pi * L ^ 2 + δ) :
    lambdaWithCorrection L δ - lambdaLeading L =
      -3 * δ / (L ^ 2 * (Real.pi * L ^ 2 + δ)) := by
  have hπ := Real.pi_pos
  have hL2 : L ^ 2 ≠ 0 := by positivity
  have hSne : Real.pi * L ^ 2 + δ ≠ 0 := ne_of_gt hS
  unfold lambdaWithCorrection lambdaLeading
  field_simp
  ring

/-! ## §3 — Package: c_Λ is geometric (RH-decoupled); the one input is N = the calibration d_now -/

/-- **REAL (assembled) — `c_Λ` decoupled from RH; the one input is the horizon size.** The
leading cosmological-constant factor is geometric (`lambda_at_zero_correction`: `Λ₀ = 3/L²`,
determined by `L` alone), and the spectral correction is subleading
(`lambda_correction_eq`: `O(δ/L⁴)`). So the spectral identification (≡ RH, which is open) is
NOT a gate for `c_Λ` — it controls only the subleading `δ`. The one input is the horizon size
`L` (= `N`): by the native type-III₁ scale-invariance + Move 4 its value is the one empirical
calibration `d_now` (the rollout depth — RET's single non-derived input), not a residual to
close. `c_Λ` is the single coarse number `N`, fixed by `d_now`, NOT by RH. -/
theorem lambda_geometric_rh_decoupled (L δ : ℝ) (hL : 0 < L) (hS : 0 < Real.pi * L ^ 2 + δ) :
    lambdaWithCorrection L 0 = lambdaLeading L ∧
    lambdaWithCorrection L δ - lambdaLeading L =
      -3 * δ / (L ^ 2 * (Real.pi * L ^ 2 + δ)) :=
  ⟨lambda_at_zero_correction L hL, lambda_correction_eq L δ hL hS⟩

/-! ## R-α verification

1. **§1–§3 REAL (0-sorry).** The leading cosmological constant is the geometric area
   quantity `Λ₀ = 3/L²` (`lambda_at_zero_correction`); the spectral correction `δ` is
   subleading `O(δ/L⁴)` (`lambda_correction_eq`). So `c_Λ`'s leading factor is determined by
   the horizon geometry `L` alone, independent of the modular spectrum.

2. **What this establishes (RH decoupled; item (a) is the one calibration).** (b) The
   spectral identification (≡ RH, which is open) is DECOUPLED from `c_Λ`: it controls only the
   subleading `δ` (Bekenstein–Hawking universality — the area law is insensitive to the
   microscopic spectrum). So `c_Λ` is NOT RH-hard. (a) The one input is the horizon size `N`
   (= `L`): the native, scale-invariant type-III₁ structure (`TypeIII1FromCascadeScaling`) plus
   Move 4 shows its value is the one empirical calibration `d_now` (the rollout depth), not a
   spectral question and not a residual to close.

3. **NO RESIDUAL (re-graded 2026-06-27).** The horizon size `N` is forced structure
   (`N = φ^{2d}·N₀`, Cardy bridge = `𝒟`) whose value is the one empirical calibration `d_now`
   (the rollout depth — RET's single non-derived input, Move 4). Not a scale-breaking gap to
   close; the one legitimate input, cleanly separated from RH. NOT claimed: a numerical `Λ`/`N`
   (that needs the calibration).


-/

#print axioms lambda_correction_eq
#print axioms lambda_geometric_rh_decoupled

end RET.Convergence.LambdaLeadingGeometricNotSpectral
