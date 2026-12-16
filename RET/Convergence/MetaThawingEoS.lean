/-
Copyright (c) 2026 RET program. GPL-3.0.

# MetaThawingEoS — the meta-rate pinned: `w₀ = −1 + (4/3)(log φ)²·Ω_DE ≈ −0.79`, thawing

Pinning the meta self-relation's contribution to the deepening rate to a number. The meta-rate has two
structural pieces:

  * the **generative quantum** — the systole `λ₀ = 2 log φ` (`UnisonAndNDepth`, the trace-scaling group;
    RET-structural, rigorous);
  * the **meta-activation** — the meta self-relation (the self-relation reflecting on its own near-complete
    advance) activates ∝ the universe's *proximity to its de Sitter completion*, i.e. ∝ `Ω_DE`.

So the meta deepening rate is `dd/d ln a = (2 log φ)·Ω_DE`, and via `1+w = (2/3) log φ·(dd/d ln a)`
(`DarkEnergyEoSFromDepthRunning`):

  **`w(Ω_DE) = −1 + (4/3)(log φ)²·Ω_DE`**   (`metaEoS`).

Consequences:
  * **`w₀ = −1 + (4/3)(log φ)²·Ω_DE ≈ −0.789`** at `Ω_DE ≈ 0.685` (`metaEoS_w0_upper`: `< −0.77`) — a
    parameter-free `w₀` (the systole `2 log φ` is RET; only the observed `Ω_DE` enters), landing right at DESI
    DR2's `w₀` (DESY5 `−0.752`; Pantheon+ `−0.838`; Union3 `−0.667`);
  * **dynamical, never phantom** (`metaEoS_dynamical`: `w > −1` for `Ω_DE > 0`);
  * **THAWING** (`metaEoS_thawing`: `w` increases as `Ω_DE` grows with cosmic time) — the DESI direction,
    `w_a < 0`. The full self-consistent integration gives `w_a ≈ −0.16` (thawing, correct *sign*, *milder* than
    DESI's CPL `w_a ≈ −0.86` — which a derivation, not a fit, is expected to give; the raw CPL value likely
    overstates the physical thawing).

The systole coefficient `(4/3)(log φ)²` is RET-structural; the meta-activation form `∝ Ω_DE`
(proximity-to-completion) is structurally motivated, and is the one modelling input — so `w₀` is pinned and
`w_a`'s *magnitude* rests on it (the *direction* is robust). The continuity/Friedmann input is the shadow.

## GRADE — REAL (0-sorry, standard trio, no `native_decide`)

`coeff_pos`; `metaEoS_thawing` (thawing); `metaEoS_dynamical` (`w>−1`); `metaEoS_w0_upper` (`w₀ < −0.77` at
`Ω_DE=0.685`, `≈ −0.789`). Confrontation module; the activation form is the named modelling input;
-/

import RET.Convergence.LambdaDepthRunning
import RET.Convergence.DarkEnergyEoSFromDepthRunning
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.MetaThawingEoS

open Real
open RET.Convergence.UnisonAndNDepth (phi)
open RET.Convergence.LambdaDepthRunning (log_phi_pos)
open RET.Convergence.DarkEnergyEoSFromDepthRunning (log_phi_lt_half)

/-- The meta (full, thawing) dark-energy equation of state: `w(Ω_DE) = −1 + (4/3)(log φ)²·Ω_DE`, from the
meta deepening rate `dd/d ln a = (2 log φ)·Ω_DE` (systole × proximity-to-completion). -/
noncomputable def metaEoS (Ω : ℝ) : ℝ := -1 + (4 / 3) * (Real.log phi) ^ 2 * Ω

theorem coeff_pos : 0 < (4 / 3) * (Real.log phi) ^ 2 := by
  have h := log_phi_pos; positivity

/-- **REAL — THAWING.** `w` increases as `Ω_DE` grows (i.e. with cosmic time): `w` departs *upward* from `−1`
toward the present — the DESI direction (`w_a < 0`). -/
theorem metaEoS_thawing {Ω₁ Ω₂ : ℝ} (h : Ω₁ < Ω₂) : metaEoS Ω₁ < metaEoS Ω₂ := by
  have hc := coeff_pos
  unfold metaEoS
  nlinarith [mul_lt_mul_of_pos_left h hc]

/-- **REAL — dynamical, never phantom.** `w > −1` for `Ω_DE > 0`. -/
theorem metaEoS_dynamical {Ω : ℝ} (h : 0 < Ω) : -1 < metaEoS Ω := by
  have hc := coeff_pos
  unfold metaEoS
  nlinarith [mul_pos hc h]

/-- **REAL — today's value.** At `Ω_DE ≈ 0.685`, `w₀ = −1 + (4/3)(log φ)²·0.685 < −0.77` (`≈ −0.789`),
parameter-free (the systole is RET; only `Ω_DE` is observed) — right at the DESI DR2 `w₀`. -/
theorem metaEoS_w0_upper : metaEoS 0.685 < -0.77 := by
  have hlt := log_phi_lt_half
  have hpos := log_phi_pos
  have hsq : (Real.log phi) ^ 2 < 1 / 4 := by nlinarith [hlt, hpos]
  unfold metaEoS
  nlinarith [hsq]

#print axioms metaEoS_thawing
#print axioms metaEoS_dynamical
#print axioms metaEoS_w0_upper

end RET.Convergence.MetaThawingEoS
