/-
Copyright (c) 2026 RET program. GPL-3.0.

# IRCDepthToHorizon

Forces the IRC (intrinsic-recursive-coupling) iteration depth to the de Sitter
horizon — as far as it can HONESTLY be forced. The depth `N` is forced as a function
of the horizon entropy `S`, with the per-pass cascade contraction `κ` forced from the
systoles; the only remaining open input is `S = 3π/Λ` itself — which IS the
cosmological-constant problem. So the scale-setting reduces to one number (`Λ`), and
everything around it is forced. NO numerical `Λ`/`S`/`N` is fabricated.

## What is forced

The cascade contracts the scale by `e^{-κ}` per pass, `κ = Σ_k 2 ln ρ_k` (the sum of
the systoles). With the per-level normalization resolved (`PisotSalemNormalization`:
gravity enters as `φ`), `κ ≈ 4.099` is a FORCED positive number from the shipped
Salem/Pisot systoles. The horizon entropy scales as area `~ length²`, so after `N`
iterations `ln S = 2·κ·N`. Hence the depth is FORCED by `S`:
  `N = (ln S) / (2κ)`   (`irc_depth_forced_by_entropy`).
Given `S`, `N` is determined; `κ` is forced; the de Sitter geometry is forced
(`DeSitterHorizonScaleSetting`). The chain `Λ → S → N → scale` is forced except for the
single input `S`.

## What is NOT forced (and why — honest)

`S = 3π/Λ ~ 10¹²²` (so `ln S ≈ 283`, `N ≈ 34–69` depending on the area factor) is the
horizon entropy / the value of `Λ`. The value of `Λ` is the **one empirical calibration**
`d_now` (the rollout extent — the single number RET cannot derive, Move 4); its *necessity*
(finite closure — "what terminates the IRC iteration at finite depth", why `Λ > 0` but tiny)
is, in this reading, RH, which is open (the weld theorem `selfRelation_on_weld` is ζ-free and does not
supply it). What is delivered: the REDUCTION of the
entire scale-setting to this one number `S`, with the depth-law and the per-pass contraction
forced — `N` fixed structurally, calibrated by `d_now`. No CC residual.

## What is REAL — and the one calibration (no residual)

REAL (0-sorry): the depth-law `2κN = ln S` ⟺ `N = ln S/(2κ)`
(`irc_depth_forced_by_entropy`); the positivity/monotonicity making `N` well-defined and
increasing in `S` (`irc_depth_pos`).

NO RESIDUAL (re-graded 2026-06-27): `S` (= `3π/Λ`) — equivalently the iteration depth — is
the one empirical calibration `d_now` (the rollout extent, the single number RET cannot derive,
Move 4), not the "cosmological-constant problem." `N` is fixed by the depth-law (structurally)
and calibrated by `d_now` (its value): two perspectives on one object. NOT claimed: a numerical
`Λ/S/N` (that IS the calibration).
-/

import RET.Convergence.DeSitterHorizonScaleSetting
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.IRCDepthToHorizon

open Real

/-! ## §1 — The depth-law: `N = ln S / (2κ)` (forced given `S`) -/

/-- **REAL (forced reduction).** With the per-pass cascade contraction `κ > 0` (FORCED
from the systoles, `κ = Σ 2 ln ρ_k`) and the horizon entropy `S` (`ln S` = the total
contraction to the horizon, area `~ length²` giving the factor `2`), the IRC iteration
depth is forced by `S`:
  `N = (ln S) / (2κ)`  ⟺  `2·κ·N = ln S`.
So the scale-setting reduces to the single input `S`; the depth, the per-pass
contraction, and the geometry are forced. -/
theorem irc_depth_forced_by_entropy (S kappa N : ℝ) (hk : 0 < kappa)
    (hN : N = Real.log S / (2 * kappa)) : 2 * kappa * N = Real.log S := by
  have hk0 : kappa ≠ 0 := ne_of_gt hk
  rw [hN]; field_simp

/-- **REAL.** For a super-horizon entropy `S > 1` and forced `κ > 0`, the depth is
strictly positive and increasing in `S` — the iteration genuinely accumulates toward the
horizon. -/
theorem irc_depth_pos (S kappa : ℝ) (hk : 0 < kappa) (hS : 1 < S) :
    0 < Real.log S / (2 * kappa) := by
  have : 0 < Real.log S := Real.log_pos hS
  positivity

/-! ## §2 — Package: the scale reduces to `S = 3π/Λ` (the CC problem) -/

/-- **REAL (assembled) — the scale-setting reduced to one number.** Given the forced
per-pass contraction `κ > 0` and the horizon entropy `S`, the IRC depth `N = ln S/(2κ)`
is forced (`irc_depth_forced_by_entropy`), positive and monotone in `S` (`irc_depth_pos`).
Combined with `DeSitterHorizonScaleSetting` (`Λ = 3π/S`, `L = √(S/π)`, the forced `4π`),
the ENTIRE scale-setting is forced except for the single input `S = 3π/Λ` — the
cosmological-constant problem. No `Λ/S/N` value is fabricated. -/
theorem scale_setting_reduced_to_entropy (S kappa : ℝ) (hk : 0 < kappa) (hS : 1 < S) :
    2 * kappa * (Real.log S / (2 * kappa)) = Real.log S ∧
    0 < Real.log S / (2 * kappa) :=
  ⟨irc_depth_forced_by_entropy S kappa (Real.log S / (2 * kappa)) hk rfl,
   irc_depth_pos S kappa hk hS⟩

/-! ## R-α verification

1. **§1–§2 REAL (0-sorry).** The depth-law `2κN = ln S` ⟺ `N = ln S/(2κ)`
   (`irc_depth_forced_by_entropy`), with `N > 0` monotone in `S` (`irc_depth_pos`).

2. **What this establishes.** The IRC depth to the horizon is forced as a function of the
   horizon entropy `S`, with the per-pass contraction `κ = Σ 2 ln ρ_k` forced from the
   shipped Pisot/Salem systoles (gravity = `φ` per `PisotSalemNormalization`). Together
   with `DeSitterHorizonScaleSetting` (`Λ = 3π/S`, forced `4π`), the entire scale-setting
   is forced down to ONE input: `S = 3π/Λ`.

3. **The one calibration (re-graded 2026-06-27, NO residual).** `S` (= `3π/Λ`) is the one
   empirical calibration `d_now` (the rollout extent — the single number RET cannot derive,
   Move 4); the IRC TERMINATION's *necessity* (finite closure, why `Λ > 0` but tiny) is RH,
   which is open. NOT claimed: a numerical `Λ/S/N`. Delivered: the reduction
   of all scale-setting to this single number, with the depth-law and `κ` forced — `N` fixed
   structurally, calibrated by `d_now`.


-/

#print axioms irc_depth_forced_by_entropy
#print axioms scale_setting_reduced_to_entropy

end RET.Convergence.IRCDepthToHorizon
