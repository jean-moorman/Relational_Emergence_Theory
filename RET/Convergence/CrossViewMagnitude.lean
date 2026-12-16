/-
Copyright (c) 2026 RET program. GPL-3.0.

# CrossViewMagnitude

Upgrading the CROSS-VIEW coupling `X_DB ↔ X_BS` from GLUING (a `Prop := True`
locus-marker: "matter corresponds to gauge") to MAGNITUDE-YIELDING (it produces a
number). This is the `cross-view ∘ integration` composition made concrete — the
structure→realized-dynamics step specialized to magnitudes, NOT a physics postulate.

## The magnitude (and why it is genuinely cross-view ∘ integration)

The cross-view magnitude at a level with integration-generated systole `ρ` is the
per-Hopf-cell factor
  `crossViewMagnitude ρ = 1 − ρ⁻²`.
This is not a rename of the zeta factor — its two ingredients are the two couplings:
  · **the exponent 2 IS the cross-view pairing.** A hyperbolic systole carries the
    reciprocal eigenvalue pair `(ρ, 1/ρ)`: `ρ > 1` is the EXPANDING/discrete
    eigendirection (`X_DB`, matter), `1/ρ < 1` the CONTRACTING/spectral one
    (`X_BS`, field). The `ρ⁻²` pairs them — the same "2" as in
    `geodesicLength = 2 log φ` (length = twice entropy = the reciprocal pair).
  · **`ρ` is the integration-generated systole** (the cascade output,
    `GenerativeRateMinimality` / the Salem template).
So `1 − ρ⁻²` = the cross-view two-fold (discrete↔spectral) pairing of the
integration-generated systole: the cross-view coupling now reads off a NUMBER.

## What is REAL here (0-sorry)
  · `crossViewMagnitude_mem_Ioo` — for `ρ > 1` the magnitude is a genuine
    dimensionless number in `(0,1)` (coupling-shaped: bounded, dimensionless).
  · `crossViewMagnitude_mono` — monotone in the systole `ρ`: the per-cell
    magnitudes inherit the forced systole ordering (the SM-hierarchy ordering).
  · `crossViewMagnitude_phi` — the gravity-level instance is `1/φ` (the `c₀` factor
    of the SCALE-BRIDGE product `g`).
  · `crossViewMagnitude_two_factors` — the magnitude factors through the
    reciprocal pair: `1 − ρ⁻² = (1 − ρ⁻¹)(1 + ρ⁻¹)`, exhibiting the two coupled
    views explicitly.

## What this does NOT claim (the open calibration, honest)
That this number IS a physical coupling (`e²`, etc.) is NOT asserted — that needs
the forced map's remaining data (which observable / at which de Sitter-horizon
scale / in which scheme), the genuinely-physical calibration. The cross-view
coupling now yields a structural magnitude; identifying it with a measured coupling
stays the open frontier. `g = ∏ crossViewMagnitude ρ_k ≈ 0.0934` vs `e² ≈ 0.0917`
remains noted, never claimed.
-/

import Mathlib.Tactic
import RET.Convergence.GL2ZMobiusOrbits

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.CrossViewMagnitude

open RET.Convergence.GL2ZMobiusOrbits

/-! ## §1 — The cross-view magnitude functional -/

/-- The **cross-view coupling magnitude** at a level with integration-generated
systole `ρ`: the per-Hopf-cell factor `1 − ρ⁻²`. The exponent 2 is the cross-view
discrete↔spectral pairing (the reciprocal eigenvalue pair `(ρ, 1/ρ)`); `ρ` is
integration's output. The cross-view coupling, formerly a `Prop := True` gluing
marker, now yields this NUMBER. -/
noncomputable def crossViewMagnitude (rho : ℝ) : ℝ := 1 - 1 / rho ^ 2

/-! ## §2 — It is a genuine dimensionless number in (0,1) -/

/-- **REAL.** For a hyperbolic systole `ρ > 1`, the cross-view magnitude is a
genuine dimensionless number strictly between 0 and 1 — bounded and coupling-shaped
(unlike the unbounded `O(1)` entropy `2 log ρ`). -/
theorem crossViewMagnitude_mem_Ioo (rho : ℝ) (h : 1 < rho) :
    crossViewMagnitude rho ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < rho := by linarith
  have hsq : (1 : ℝ) < rho ^ 2 := by nlinarith
  constructor
  · -- 0 < 1 - 1/ρ²
    unfold crossViewMagnitude
    have : 1 / rho ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; exact hsq
    linarith
  · -- 1 - 1/ρ² < 1
    unfold crossViewMagnitude
    have : 0 < 1 / rho ^ 2 := by positivity
    linarith

/-! ## §3 — Monotone in the systole (inherits the forced ordering) -/

/-- **REAL.** The cross-view magnitude is monotone increasing in the systole `ρ`:
larger systole ⇒ larger magnitude. So the per-cell magnitudes inherit the forced
ordering of the four systoles (the SM-hierarchy ordering). -/
theorem crossViewMagnitude_mono (r1 r2 : ℝ) (h1 : 0 < r1) (hle : r1 ≤ r2) :
    crossViewMagnitude r1 ≤ crossViewMagnitude r2 := by
  unfold crossViewMagnitude
  have h2 : (0 : ℝ) < r2 := by linarith
  have : 1 / r2 ^ 2 ≤ 1 / r1 ^ 2 := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  linarith

/-! ## §4 — The reciprocal-pair factorization (the two coupled views, explicit) -/

/-- **REAL.** The magnitude factors through the reciprocal pair `(ρ, 1/ρ)` — the
two coupled views made explicit: `1 − ρ⁻² = (1 − ρ⁻¹)(1 + ρ⁻¹)`. The two factors
are the discrete (`X_DB`, expanding `ρ`) and spectral (`X_BS`, contracting `1/ρ`)
contributions to the cross-view coupling. -/
theorem crossViewMagnitude_two_factors (rho : ℝ) (h : rho ≠ 0) :
    crossViewMagnitude rho = (1 - 1 / rho) * (1 + 1 / rho) := by
  unfold crossViewMagnitude
  rw [show (1 : ℝ) / rho ^ 2 = (1 / rho) ^ 2 from by rw [div_pow, one_pow]]
  ring

/-! ## §5 — The gravity-level instance: `crossViewMagnitude φ = 1/φ` -/

/-- **REAL.** At the gravity level (systole `φ`, the `M_φ` Pisot), the cross-view
magnitude is `1/φ` — the `c₀` factor of the SCALE-BRIDGE product `g`
(`ScaleBridgeMultiViewZeta.c0_factor_eq_inv_phi`). -/
theorem crossViewMagnitude_phi : crossViewMagnitude phi = 1 / phi := by
  have hpos : (0 : ℝ) < phi := by linarith [one_lt_phi]
  have hne : phi ≠ 0 := ne_of_gt hpos
  unfold crossViewMagnitude
  field_simp
  linear_combination phi_sq

/-! ## §6 — The upgrade, assembled -/

/-- **REAL (assembled).** The cross-view coupling is now magnitude-yielding: for a
hyperbolic systole `ρ > 1` it produces a dimensionless number in `(0,1)`
(`crossViewMagnitude_mem_Ioo`), monotone in `ρ` (`crossViewMagnitude_mono`),
factoring through the discrete↔spectral reciprocal pair
(`crossViewMagnitude_two_factors`). The gravity instance is `1/φ`. This is the
`cross-view ∘ integration` composition concretely: the cross-view two-fold pairing
of the integration-generated systole, yielding a number — NOT (yet) a physical
coupling. -/
theorem crossView_is_magnitude_yielding (rho : ℝ) (h : 1 < rho) :
    crossViewMagnitude rho ∈ Set.Ioo (0 : ℝ) 1 ∧
    crossViewMagnitude rho = (1 - 1 / rho) * (1 + 1 / rho) :=
  ⟨crossViewMagnitude_mem_Ioo rho h, crossViewMagnitude_two_factors rho (by positivity)⟩

/-! ## R-α verification

1. **§1–§6 REAL (0-sorry).** The cross-view coupling upgraded from a `Prop := True`
   gluing marker to the magnitude functional `crossViewMagnitude ρ = 1 − ρ⁻²`:
   genuine dimensionless number in `(0,1)` (`crossViewMagnitude_mem_Ioo`), monotone
   in the systole (`crossViewMagnitude_mono`, inheriting the forced ordering),
   factoring through the discrete↔spectral reciprocal pair
   (`crossViewMagnitude_two_factors`), gravity instance `1/φ`
   (`crossViewMagnitude_phi`).

2. **Why this is `cross-view ∘ integration`, not a rename.** The exponent 2 is the
   cross-view pairing (the reciprocal pair `(ρ,1/ρ)` = expanding/discrete `X_DB`
   and contracting/spectral `X_BS` eigendirections — the same "2" as
   `geodesicLength = 2 log φ`); `ρ` is the integration-generated systole. The
   magnitude is the cross-view two-fold pairing of integration's output.

3. **What is NOT claimed (the open physical calibration).** That this structural
   magnitude IS a physical coupling (`e²` etc.) is NOT asserted — that needs the
   forced map's remaining data: which observable, at which de Sitter-horizon scale
   (the forced `4π`), in which scheme. The cross-view coupling now yields a
   magnitude; the identification with a measured coupling is the open frontier.
   `g = ∏_k crossViewMagnitude ρ_k ≈ 0.0934` vs `e² ≈ 0.0917`: noted, never claimed.

-/

#print axioms crossViewMagnitude_mem_Ioo
#print axioms crossView_is_magnitude_yielding

end RET.Convergence.CrossViewMagnitude
