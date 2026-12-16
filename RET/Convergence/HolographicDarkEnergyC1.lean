/-
Copyright (c) 2026 RET program. GPL-3.0.

# HolographicDarkEnergyC1 — deriving d(a): RET's depth-running IS holographic dark energy with c = 1

Deriving how the doubling depth `d` advances with expansion, from first principles (NOT targeting DESI):

The cell count `N = φ^(2d)` (`LambdaDepthRunning`) is the AMBIENT's holographic screen — the de Sitter
**future event horizon** dof (the dissolution: "cosmological future = de Sitter horizon"). In Planck units the
event-horizon dof is `N = 4π L_e²`, and `Λ = 12π/N = 3/L_e²`, so

  `ρ_DE = M_p²·Λ = 3 M_p² / L_e²`   — **holographic dark energy** (Li 2004) with the coefficient **c = 1 FORCED**
  (standard HDE leaves `c` free; RET fixes `c² = 1` from `N = 4πL_e²`, `Λ = 12π/N`).

So `d = log_φ(√(4π)·L_e)`: the depth is how many factors of `φ` the event horizon has grown. The
depth-advance rate and its evolution then FALL OUT of the event-horizon kinematics (`H L_e = 1/√Ω_DE`,
`d ln L_e/d ln a = 1 − 1/(H L_e)`) + continuity (`1+w = (2/3) d ln L_e/d ln a`):

  `dd/d ln a = (1 − √Ω_DE)/log φ`   (decelerates to 0 as `Ω_DE → 1` — the deepening FREEZES at de Sitter),
  **`w_DE = −1/3 − (2/3)√Ω_DE`**   (`wHDE`).

This module formalizes the forced EoS and its consequences. NOT chosen: the rate, the evolution — they are the
event-horizon dynamics. The continuity equation + Friedmann are the imported cosmological shadow.

## Confronting DESI DR2 (honest)

  * **w₀ ≈ −0.89** (at `Ω_DE ≈ 0.685`): `wHDE_today_band`, `w₀ ∈ (−0.89,−0.88)`. **w₀ > −1** robustly
    (`wHDE_gt_neg_one`, `Ω<1`): dynamical dark energy, never phantom — agreeing with DESI's headline (DE is
    not a pure `Λ`) AGAINST ΛCDM (`w=−1`, DESI-disfavored at 2.8–4.2σ).
  * **FREEZING** (`wHDE_freezing`, `w` decreasing as `Ω_DE` grows): `w` runs −1/3 (early) → −0.89 (today) → −1
    (future). This is the OPPOSITE evolution direction to DESI's preferred thawing (`w_a < 0`). So RET-HDE
    sits between ΛCDM and the DESI-central fit: it predicts dynamical `w₀>−1` (with DESI vs ΛCDM), but the
    detailed trajectory differs (freezing, not thawing); `w₀≈−0.89` is ~1σ from Pantheon+ (−0.838), ~2.5σ
    from DESY5/Union3. A genuine, parameter-free, falsifiable prediction — derived, not fit.

## GRADE — REAL (0-sorry, standard trio, no `native_decide`)

`wHDE`; `wHDE_gt_neg_one` (no phantom, `Ω<1`); `wHDE_lt_neg_third` (`Ω>0`); `wHDE_freezing` (decreasing in
`Ω`); `wHDE_today_band` (`w₀ ∈ (−0.89,−0.88)` at `Ω=0.685`). The `c=1` forcing and the depth↔event-horizon
identification are RET-native (docstring); the continuity/Friedmann input is the imported shadow. Confrontation
module;
-/

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.HolographicDarkEnergyC1

open Real

/-- RET's dark-energy equation of state (holographic DE, event-horizon cutoff, `c=1`):
`w_DE(Ω_DE) = −1/3 − (2/3)√Ω_DE`. -/
noncomputable def wHDE (Ω : ℝ) : ℝ := -1/3 - (2/3) * Real.sqrt Ω

/-- **REAL — no phantom: `w > −1` for `Ω < 1`.** Dynamical dark energy that never crosses into the
null-energy-condition-violating phantom regime. (At `Ω_DE = 1`, the infinite future, `w = −1`.) -/
theorem wHDE_gt_neg_one {Ω : ℝ} (h0 : 0 ≤ Ω) (h1 : Ω < 1) : -1 < wHDE Ω := by
  have hs : Real.sqrt Ω < 1 := by
    have := Real.sqrt_lt_sqrt h0 h1
    rwa [Real.sqrt_one] at this
  unfold wHDE; linarith

/-- **REAL — `w < −1/3` for `Ω > 0`.** Below the acceleration threshold (the event-horizon cutoff is the one
holographic cutoff that accelerates). -/
theorem wHDE_lt_neg_third {Ω : ℝ} (h : 0 < Ω) : wHDE Ω < -1/3 := by
  have hs : 0 < Real.sqrt Ω := Real.sqrt_pos.mpr h
  unfold wHDE; linarith

/-- **REAL — FREEZING.** `w` decreases as `Ω_DE` grows (i.e. with cosmic time): the deepening slows as the
horizon saturates, so `w` runs DOWN toward `−1`. This is the opposite evolution to DESI's thawing (`w_a<0`). -/
theorem wHDE_freezing {Ω₁ Ω₂ : ℝ} (h0 : 0 ≤ Ω₁) (h : Ω₁ < Ω₂) : wHDE Ω₂ < wHDE Ω₁ := by
  have hs : Real.sqrt Ω₁ < Real.sqrt Ω₂ := Real.sqrt_lt_sqrt h0 h
  unfold wHDE; linarith

/-- **REAL — today's value, in band.** At `Ω_DE ≈ 0.685` (Planck), `w₀ = −1/3 − (2/3)√0.685 ∈ (−0.89, −0.88)`
(`≈ −0.885`). Compare DESI DR2 `w₀`: Pantheon+ `−0.838` (~1σ), DESY5 `−0.752` / Union3 `−0.667` (~2.5σ);
between ΛCDM (`−1`) and the DESI central fit, on the `w₀ > −1` (dynamical) side DESI favors over ΛCDM. -/
theorem wHDE_today_band : wHDE 0.685 ∈ Set.Ioo (-0.89 : ℝ) (-0.88) := by
  have hlo : (0.827 : ℝ) < Real.sqrt 0.685 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 0.685 by norm_num), Real.sqrt_nonneg (0.685:ℝ)]
  have hhi : Real.sqrt 0.685 < 0.828 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 0.685 by norm_num), Real.sqrt_nonneg (0.685:ℝ)]
  rw [Set.mem_Ioo]
  unfold wHDE
  constructor <;> linarith

/-- **REAL (assembled).** RET's depth-running dark energy is holographic DE with `c=1`:
`w_DE = −1/3 − (2/3)√Ω_DE`, dynamical and never phantom (`w>−1` for `Ω<1`), FREEZING (`w` decreasing in `Ω`),
with today's `w₀ ∈ (−0.89,−0.88)`. Derived from the event-horizon depth-tracking, not fit. -/
theorem holographic_dark_energy_c1 :
    (∀ Ω : ℝ, 0 ≤ Ω → Ω < 1 → -1 < wHDE Ω)
    ∧ (∀ Ω₁ Ω₂ : ℝ, 0 ≤ Ω₁ → Ω₁ < Ω₂ → wHDE Ω₂ < wHDE Ω₁)
    ∧ wHDE 0.685 ∈ Set.Ioo (-0.89 : ℝ) (-0.88) :=
  ⟨fun _ h0 h1 => wHDE_gt_neg_one h0 h1, fun _ _ h0 h => wHDE_freezing h0 h, wHDE_today_band⟩

#print axioms wHDE_gt_neg_one
#print axioms wHDE_freezing
#print axioms wHDE_today_band
#print axioms holographic_dark_energy_c1

end RET.Convergence.HolographicDarkEnergyC1
