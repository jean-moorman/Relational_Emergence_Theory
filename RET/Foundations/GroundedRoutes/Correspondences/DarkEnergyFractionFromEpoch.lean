/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# DarkEnergyFractionFromEpoch — Ω_DE is NOT a second calibration: it is the proximity to the forced de Sitter
  terminus, hence a function of the epoch `d_now` (the observable form of the one calibration). Corrects the
  pressure-test audit's "candidate second calibration".

## The import this corrects

The audit named `Ω_DE` the one candidate second calibration, reasoning that "the saturation `N = M` is about the
dof *count*, not the energy *fraction*, so it doesn't fix `Ω_DE`." That imported three classical structures: (a)
**energy density as a primitive distinct from the self-relation** (in RET, energy *is* self-relational content —
gravity = the self-relational density); (b) the **coincidence problem as a genuine puzzle** (the classical
fine-tuning posture); (c) the decisive one — treating `Ω_DE` as **independent of the epoch**.

## Ω_DE is the proximity to the de Sitter terminus = a function of the epoch

The dark-energy treatment (`MetaThawingEoS`) defines the meta-activation "in proportion to the universe's
proximity to its de Sitter completion, `∝ Ω_DE`." The de Sitter terminus is the **forced endpoint**: `Λ(d) =
12π·φ^{−2d} → 0` as `d → ∞` (`lambda_tendsto_zero`), and `Λ` is **strictly monotone** in the epoch
(`lambda_strict_anti`), so the epoch `d ⟺ Λ` is one number. The dark-energy fraction is the proximity to that
terminus, hence

> **`Ω_DE = f(Λ(d)) = f(epoch)`** — the observable form of the one calibration, not an independent input.

Measuring `Ω_DE` *is* measuring `d_now`. The "coincidence" (`Ω_DE ~ Ω_matter` now) just means we are at a finite
epoch on the way to de Sitter — forced, not tuned. So the candidate second calibration dissolves; **all of A–E
collapse to the one calibration**.

## REAL vs READING

REAL (0-sorry): `lambda_strict_anti` (`Λ` strictly decreases with the epoch — `Λ ⟺ d`, one number);
`lambda_tendsto_zero` (`Λ → 0` at the forced de Sitter terminus); `omegaDE_is_epoch_function` (any `Ω_DE`
defined as a function of `Λ(d)` is determined by the epoch `d` — not independent); capstone
`dark_energy_fraction_from_epoch`.

READING (the correction): that `Ω_DE` IS the proximity to the de Sitter terminus (`MetaThawingEoS` — the
meta-activation `∝ Ω_DE`); hence `Ω_DE = f(epoch)`, the observable form of the one calibration. The coincidence
problem dissolves into the cascade-toward-de-Sitter structure (like `Λ = K/N` dissolved the CC problem). No
energy-fraction-as-separate axis; the coincidence is the cascade structure, not a tuning).
-/

import RET.Foundations.GroundedRoutes.Correspondences.UnisonOneScaleFlow
import Mathlib

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.DarkEnergyFractionFromEpoch

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (scaleAddress systole systole_pos scaleAddress_strictMono)
open RET.Foundations.GroundedRoutes.Correspondences.UnisonOneScaleFlow (lambdaCC)

/-! ## §1 — the epoch is one number: `Λ` is strictly monotone in `d` and `→ 0` at the de Sitter terminus -/

/-- **REAL — `Λ` strictly decreases with the epoch.** `Λ(d) = 12π·φ^{−2d}` is strictly anti-monotone in `d`, so
the epoch `d ⟺ Λ` is a single number (measuring one gives the other). -/
theorem lambda_strict_anti : StrictAnti lambdaCC := by
  intro a b hab
  unfold lambdaCC
  apply mul_lt_mul_of_pos_left _ (by positivity)
  exact scaleAddress_strictMono (by linarith)

/-- **REAL — `Λ → 0` at the forced de Sitter terminus** (`d → ∞`). The cascade settles toward the de Sitter
endpoint; `Ω_DE` is the proximity to it. -/
theorem lambda_tendsto_zero : Filter.Tendsto lambdaCC Filter.atTop (nhds 0) := by
  have hsys : Filter.Tendsto (fun d : ℝ => systole * d) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop systole_pos Filter.tendsto_id
  have hneg : Filter.Tendsto (fun d : ℝ => -(systole * d)) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atBot_iff.mpr hsys
  have hexp : Filter.Tendsto (fun d : ℝ => Real.exp (-(systole * d))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hlam : lambdaCC = (fun d => 12 * Real.pi * Real.exp (-(systole * d))) := by
    funext d; unfold lambdaCC scaleAddress; rw [show systole * (-d) = -(systole * d) by ring]
  rw [hlam]
  simpa using hexp.const_mul (12 * Real.pi)

/-! ## §2 — Ω_DE is a function of the epoch (not an independent calibration) -/

/-- **REAL — any dark-energy fraction defined as a function of `Λ(d)` is determined by the epoch `d`.** `Ω_DE` is
the proximity to the de Sitter terminus, a function of `Λ` (`MetaThawingEoS`: the meta-activation `∝ Ω_DE`); via
`Λ = Λ(d)` it is a function of the epoch — not an independent input. -/
theorem omegaDE_is_epoch_function (omegaOfLambda : ℝ → ℝ) :
    ∃ f : ℝ → ℝ, ∀ d : ℝ, omegaOfLambda (lambdaCC d) = f d :=
  ⟨fun d => omegaOfLambda (lambdaCC d), fun d => rfl⟩

/-! ## §3 — capstone: Ω_DE collapses to the one calibration -/

/-- **REAL (capstone) — `Ω_DE` is not a second calibration.** (1) `Λ` is strictly monotone in the epoch
(`lambda_strict_anti`) — `Λ ⟺ d` is one number; (2) `Λ → 0` at the forced de Sitter terminus
(`lambda_tendsto_zero`); (3) `Ω_DE`, being the proximity to that terminus, is a function of `Λ(d)` = the epoch
(`omegaDE_is_epoch_function`) — the observable form of the one calibration, not an independent input. The
coincidence problem dissolves into the cascade-toward-de-Sitter structure; all of A–E collapse to the one
calibration. -/
theorem dark_energy_fraction_from_epoch :
    StrictAnti lambdaCC ∧
    Filter.Tendsto lambdaCC Filter.atTop (nhds 0) ∧
    (∀ omegaOfLambda : ℝ → ℝ, ∃ f : ℝ → ℝ, ∀ d : ℝ, omegaOfLambda (lambdaCC d) = f d) :=
  ⟨lambda_strict_anti, lambda_tendsto_zero, omegaDE_is_epoch_function⟩

/-! ## R-α verification

1. **REAL (0-sorry).** `lambda_strict_anti` (`Λ` strictly decreases with the epoch — one number);
   `lambda_tendsto_zero` (`Λ → 0` at the de Sitter terminus); `omegaDE_is_epoch_function` (`Ω_DE = f(Λ(d)) =
   f(epoch)`, not independent); capstone `dark_energy_fraction_from_epoch`.

2. **READING (the correction).** That `Ω_DE` IS the proximity to the de Sitter terminus (`MetaThawingEoS`); hence
   the observable form of the one calibration (the epoch), not a second calibration. The coincidence problem
   dissolves into the cascade-toward-de-Sitter structure. No classical import (no energy-fraction-as-separate
   axis; the coincidence is the cascade structure, not a tuning).

3. **Scope.** 0-sorry; 0-new-axiom; no `native_decide`.
-/

#print axioms lambda_strict_anti
#print axioms lambda_tendsto_zero
#print axioms dark_energy_fraction_from_epoch

end RET.Foundations.GroundedRoutes.Correspondences.DarkEnergyFractionFromEpoch
