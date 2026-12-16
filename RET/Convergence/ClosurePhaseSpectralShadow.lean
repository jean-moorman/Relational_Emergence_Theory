/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.ClosurePhaseSpectralShadow:
  the forward attempt at the D=3↔D=5 intertwiner via the spectral shadow (Selberg trace formula on
  SL₂(ℤ)\ℍ) — the bare closure phase IS the trinary order-3 ELLIPTIC spectral coefficient

The cross-D intertwiner (`TraceScalingCatMapFamily.CrossDPhaseRealization`) is fractal pointwise (Hölder —
two cat-maps of different entropy are not conjugate), but its SPECTRAL shadow is smooth: on the modular surface
`SL₂(ℤ)\ℍ` the Selberg trace formula puts the **trinary (D=3)** as the order-3 **ELLIPTIC** point (rotation
`2π/3`) and the **golden (D=5)** as a **HYPERBOLIC** geodesic (length `2 log φ`), both contributing to the one
eigenvalue spectrum. Running the forward computation through this shadow yields a genuine result:

- **The bare closure phase is the order-3 elliptic spectral coefficient** (`bare_phase_is_elliptic_coeff`):
  `δ = 2/(3√3) = 2/3^{3/2} = 1/(3·sin(π/3))` — the Selberg elliptic coefficient `1/(m·sin(πk/m))` at `m=3,
  k=1`. The `√3` is `sin(π/3)` — the order-3 elliptic geometry. So the spectral shadow REPRODUCES the bare
  phase as the trinary elliptic-ω datum: it is genuinely a trace-formula object, not an ad-hoc fraction.
- **The golden geodesic is the calibration** (`golden_sinh`): `sinh(log φ) = ½` (the golden identity
  `φ − 1/φ = 1`), so its hyperbolic-term coefficient `1/(2 sinh) = 1`. The golden is the unit-coefficient
  geodesic — the forced generative cascade's natural clock.
- **The trinary geodesic carries `√3` again** (`trinary_sinh`): `sinh(log(2+√3)) = √3`. Same `D=3` field on the
  hyperbolic side.

## The forward attempt's honest endpoint

The spectral shadow reproduces the bare phase EXACTLY as the trinary order-3 elliptic coefficient (the smooth,
within-D value — no fit). The CROSS-D dressing — the correction from the bare elliptic-ω value to the physical
phase realized in the FORCED golden cascade — is the elliptic↔hyperbolic INTERACTION in the trace formula (the
order-3 elliptic term dressed by the golden hyperbolic spectrum). Its ingredients are now explicit (the elliptic
coefficient `1/(3 sin π/3)`, the golden calibration `sinh = ½`, the entropy-ratio bridge
`crossD_entropy_ratio`), but its exact evaluation requires the full elliptic-hyperbolic spectral pairing (the
period of the relevant form over the geodesic / the explicit Selberg coefficients), which is NOT derived here.
The forward computation therefore lands on: **bare δ = elliptic coefficient (proven); the dressing = the genuine
remaining open**, to be evaluated forward and checked against the neutrino's clean residual — never fitted.

## REAL vs READING

REAL (0-sorry): `bare_phase_is_elliptic_coeff` (`2/(3√3) = 1/(3 sin(π/3))`), `golden_sinh` (`sinh(log φ)=½`),
`trinary_sinh` (`sinh(log(2+√3))=√3`). Elementary trig / `sinh`-`exp`-`log` identities + the golden/Pell unit
relations.

READING (the spectral-shadow identification): that `1/(3 sin(π/3))` IS the trinary order-3 elliptic coefficient
of the Selberg trace formula (the `√3 = sin π/3` order-3 geometry); that `sinh(log φ)=½` is the golden
hyperbolic calibration and `sinh(log(2+√3))=√3` the trinary hyperbolic coefficient; that the physical phase is
the bare elliptic-ω datum DRESSED by the golden-hyperbolic spectrum (the cross-D open). The arithmetic is
proven; the trace-formula meaning is the reading, and the dressing's value is NOT computed (and must not be
fitted).
-/

import RET.Convergence.GL2ZMobiusOrbits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.ClosurePhaseSpectralShadow

open RET.Convergence.GL2ZMobiusOrbits (phi phi_unit one_lt_phi)

/-! ## §1 — the bare closure phase IS the order-3 elliptic spectral coefficient -/

/-- **REAL — the bare closure phase is the Selberg order-3 elliptic coefficient.** `δ = 2/(3√3) = 2/3^{3/2}`
equals `1/(3·sin(π/3))` — the elliptic-term coefficient `1/(m sin(πk/m))` at `m=3, k=1` (the trinary's order-3
fixed point). The `√3` is `sin(π/3)`, the order-3 elliptic geometry. -/
theorem bare_phase_is_elliptic_coeff :
    2 / (3 * Real.sqrt 3) = 1 / (3 * Real.sin (Real.pi / 3)) := by
  rw [Real.sin_pi_div_three]
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp

/-! ## §2 — the golden geodesic is the calibration; the trinary carries √3 -/

/-- **REAL — the golden hyperbolic calibration: `sinh(log φ) = ½`.** From the golden identity `φ − 1/φ = 1`
(`φ⁻¹ = φ − 1`), so the golden geodesic's hyperbolic-term coefficient `1/(2 sinh) = 1` — the unit clock of the
forced generative cascade. -/
theorem golden_sinh : Real.sinh (Real.log phi) = 1 / 2 := by
  have hpos : (0 : ℝ) < phi := by linarith [one_lt_phi]
  rw [Real.sinh_eq, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos]
  have hinv : phi⁻¹ = phi - 1 := inv_eq_of_mul_eq_one_right phi_unit
  rw [hinv]; ring

/-- **REAL — the trinary hyperbolic coefficient: `sinh(log(2+√3)) = √3`** (the `D=3` field, again, on the
hyperbolic side; `(2+√3)⁻¹ = 2−√3`). -/
theorem trinary_sinh : Real.sinh (Real.log (2 + Real.sqrt 3)) = Real.sqrt 3 := by
  have hpos : (0 : ℝ) < 2 + Real.sqrt 3 := by positivity
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Real.sinh_eq, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos]
  have hinv : (2 + Real.sqrt 3)⁻¹ = 2 - Real.sqrt 3 :=
    inv_eq_of_mul_eq_one_right (by nlinarith [h3])
  rw [hinv]; ring

/-! ## §3 — the forward result, assembled -/

/-- **REAL (assembled) — the spectral shadow reproduces the bare closure phase as the trinary order-3 elliptic
coefficient, with the golden calibration and the trinary hyperbolic coefficient.** `δ = 1/(3 sin π/3)` (the
order-3 elliptic term); `sinh(log φ) = ½` (golden calibration, coeff 1); `sinh(log(2+√3)) = √3` (trinary
hyperbolic). The cross-D DRESSING (elliptic-ω value realized via the golden hyperbolic spectrum) is the genuine
remaining open — its ingredients are here; its value is NOT computed (must be evaluated forward, never fitted). -/
theorem spectral_shadow_forward :
    2 / (3 * Real.sqrt 3) = 1 / (3 * Real.sin (Real.pi / 3)) ∧
    Real.sinh (Real.log phi) = 1 / 2 ∧
    Real.sinh (Real.log (2 + Real.sqrt 3)) = Real.sqrt 3 :=
  ⟨bare_phase_is_elliptic_coeff, golden_sinh, trinary_sinh⟩

#print axioms bare_phase_is_elliptic_coeff
#print axioms golden_sinh
#print axioms trinary_sinh
#print axioms spectral_shadow_forward

end RET.Convergence.ClosurePhaseSpectralShadow
