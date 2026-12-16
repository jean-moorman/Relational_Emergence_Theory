/-
Copyright (c) 2026 RET program. GPL-3.0.

# DarkEnergyEoSFromDepthRunning — RET's dark-energy equation of state from the depth-running of Λ
  (the μ(t) / DESI confrontation)

If the doubling depth `d` advances with cosmic expansion (the μ(t) reading), the running law
`Λ(d) = 12π·φ^(−2d)` (`LambdaDepthRunning`) makes dark energy DYNAMICAL. Via the standard continuity equation
`1 + w = −(1/3)·d(ln ρ_DE)/d(ln a)` (the cosmological SHADOW — imported, not native), with `ρ_DE ∝ Λ ∝ φ^(−2d)`:

  `1 + w = (2/3)·(log φ)·(dd/d ln a)`.

For a constant deepening rate `r = dd/d ln a` (depth linear in e-folds), `w = −1 + (2/3)·r·log φ`
(`eosOfRate`). Two RET-forced consequences confronting DESI DR2:

  * **SIGN (forced):** `d` increasing (the universe deepens, `r > 0`) ⟹ `w > −1` — **THAWING** (`eos_thawing`),
    matching DESI's headline `w₀ > −1`, and with NO phantom regime (`w < −1` would violate the null energy
    condition; RET stays healthy, unlike the literal CPL phantom-crossing fit).
  * **VALUE at the natural rate `r = 1`** (one doubling per e-fold): `w₀ = −1 + (2/3)log φ ∈ (−1, −2/3) ≈ −0.679`
    (`eos_unit_rate_in_band`) — right in the DESI DR2 band (Union3 `w₀ = −0.667`; DESY5 `−0.752`; Pantheon+
    `−0.838`), at the Union3 edge.

FORCED: the coefficient `(2/3)log φ` and the thawing sign. OPEN (the genuine μ(t) residual): the depth-advance
law `d(a)` — its precise form gives the exact `w₀, wₐ`. A constant rate gives `wCDM` (`wₐ = 0`); DESI's `wₐ < 0`
needs the deepening to accelerate at Λ-onset (plausible, unshipped). The continuity equation is the imported
shadow; RET supplies `Λ(d)` and the coefficient.

GRADE — REAL (0-sorry, standard trio, no `native_decide`): `eosOfRate`; `eos_continuity_form` (the
continuity-equation form, algebraic); `eos_thawing` (`r>0 ⟹ w>−1`); `eos_unit_rate_in_band`
(`w(r=1) ∈ (−1,−2/3)`, the DESI band edge). The `d(a)` law is the named open residual (NOT fabricated).
Confrontation/shadow module;
-/

import RET.Convergence.LambdaDepthRunning
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.DarkEnergyEoSFromDepthRunning

open Real
open RET.Convergence.UnisonAndNDepth (phi)
open RET.Convergence.LambdaDepthRunning (phi_pos log_phi_pos)

/-- The dark-energy equation of state for a constant depth-advance rate `r = dd/d ln a`, from the running law
`ρ_DE ∝ φ^(−2d)` + the continuity equation: `w = −1 + (2/3)·r·log φ`. -/
noncomputable def eosOfRate (r : ℝ) : ℝ := -1 + (2 / 3) * r * Real.log phi

/-- **REAL — the continuity-equation form.** `1 + w = (2/3)·log φ·r = −(1/3)·(slope of ln ρ_DE)`, where the
log-density slope `d(ln ρ_DE)/d(ln a) = −2 r log φ` (from `ρ_DE ∝ φ^(−2(d₀ + r·ln a))`). -/
theorem eos_continuity_form (r : ℝ) :
    eosOfRate r = -1 - (1 / 3) * (-(2 * r * Real.log phi)) := by
  unfold eosOfRate; ring

/-- **REAL — THAWING (the forced sign).** A deepening universe (`r > 0`) gives `w > −1`: quintessence-like,
never phantom. Matches DESI DR2's `w₀ > −1` and avoids the null-energy-condition-violating phantom regime. -/
theorem eos_thawing {r : ℝ} (hr : 0 < r) : -1 < eosOfRate r := by
  unfold eosOfRate
  nlinarith [log_phi_pos, hr, mul_pos hr log_phi_pos]

/-- `log φ < 1/2` (from `φ² = φ+1 = (3+√5)/2 < e`). -/
theorem log_phi_lt_half : Real.log phi < 1 / 2 := by
  have hp : phi = (1 + Real.sqrt 5) / 2 := rfl
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 < 2.2361 := by nlinarith [h5sq, Real.sqrt_nonneg (5:ℝ)]
  have hpe : phi ^ 2 = (3 + Real.sqrt 5) / 2 := by rw [hp]; linear_combination (1/4 : ℝ) * h5sq
  have hsq : phi ^ 2 < Real.exp 1 := by rw [hpe]; nlinarith [Real.exp_one_gt_d9, h5]
  have hlt1 : Real.log (phi ^ 2) < 1 := (Real.log_lt_iff_lt_exp (pow_pos phi_pos 2)).mpr hsq
  rw [Real.log_pow] at hlt1
  push_cast at hlt1
  linarith

/-- **REAL — the natural-rate value, in the DESI band.** At one doubling per e-fold (`r = 1`),
`w₀ = −1 + (2/3)log φ ∈ (−1, −2/3)` — `≈ −0.679`, at the edge of the DESI DR2 `w₀` band (Union3 `−0.667`). -/
theorem eos_unit_rate_in_band : eosOfRate 1 ∈ Set.Ioo (-1 : ℝ) (-2 / 3) := by
  refine ⟨?_, ?_⟩
  · unfold eosOfRate; nlinarith [log_phi_pos]
  · unfold eosOfRate; nlinarith [log_phi_lt_half]

/-- **REAL (assembled).** RET's depth-running dark energy: `w = −1 + (2/3)·r·log φ`; deepening (`r>0`) ⟹
thawing (`w>−1`), matching DESI `w₀>−1`; at the natural rate `r=1`, `w₀ ∈ (−1,−2/3) ≈ −0.68`, in the DESI band.
The depth-advance law `d(a)` (hence exact `w₀,wₐ`) is the open μ(t) residual. -/
theorem dark_energy_eos_from_depth :
    (∀ r : ℝ, 0 < r → -1 < eosOfRate r) ∧ eosOfRate 1 ∈ Set.Ioo (-1 : ℝ) (-2 / 3) :=
  ⟨fun _ hr => eos_thawing hr, eos_unit_rate_in_band⟩

#print axioms eos_thawing
#print axioms log_phi_lt_half
#print axioms eos_unit_rate_in_band
#print axioms dark_energy_eos_from_depth

end RET.Convergence.DarkEnergyEoSFromDepthRunning
