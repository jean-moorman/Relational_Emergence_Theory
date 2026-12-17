/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHArchimedeanPhaseClock

**N(T) residual 2 — the density-of-states phase clock of the archimedean factor `Γ_ℝ`.**

The main term of the Riemann–von Mangoldt count is the **phase of the archimedean factor** `Γ_ℝ`
along the vertical line (the Riemann–Siegel theta `θ(T) = arg Γ_ℝ(½+iT)`), whose growth rate is the
density of zeros. This module ships the **polar-phase companion** of `RHGammaVerticalDecay`: where
that module read the *magnitude* `|Γ_ℝ|` off the recurrence `Γ_ℝ(s+2) = Γ_ℝ(s)·s/2/π`
(`Gammaℝ_add_two`), this one reads the *unit phase* off the SAME recurrence. Magnitude and phase are
the two polar components of one recurrence.

  * **`unitPhase z := z/‖z‖`** ∈ U(1) — the phase, branch-cut-free (no `arg`/`log`).
  * **`unitPhase_Gammaℝ_rec`** — the **density clock**: `unitPhase(Γ_ℝ(s+2)) = unitPhase(Γ_ℝ s)·unitPhase s`
    (`Re s > 0`). The positive real factor `1/(2π)` drops out; the phase advances by the *point's*
    unit phase per shift. This is the exact phase-increment law (the discrete tick of the
    density-of-states clock), the genuine reach of recurrence-phase telescoping.
  * **`unitPhase_pi_cpow`** — the `π^{-s/2}` factor contributes the **exact** linear phase
    `e^{i·(−(Im s/2)·log π)}` — the `−(T/2)log π` piece of `θ(T)`, native and closed-form.
  * **`unitPhase_Gammaℝ_decomp`** — `unitPhase(Γ_ℝ s) = unitPhase(π^{-s/2})·unitPhase(Γ(s/2))`,
    isolating the residual to the **pure `Γ(s/2)` phase**.

**Honest scope (partial, with sharp relocation).** Unlike `RHGammaVerticalDecay` (where the
σ-recurrence + a uniform bound fully closed the *magnitude* residual, because integrability needs only
a bound), the *phase* `T log T` asymptotic is NOT a finite recurrence telescope: the σ-recurrence
advances the real part, while `θ(T)` grows in the `T` (imaginary) direction, so the closed form
`θ(T) ~ (T/2)log(T/2π) − T/2 − π/8` is Euler–Maclaurin/complex-Stirling proper (absent from mathlib4
HEAD). What ships here: the **exact phase clock** (increment law) and the **exact `log π` linear
term**; the residual is sharpened to the `T`-asymptotic of the **`Γ(s/2)` unit-phase winding** alone.

## REAL vs RESIDUAL (honest grade)

REAL (0-sorry, new): `unitPhase_mul`, `unitPhase_ofReal_pos_mul`, `unitPhase_div_ofReal_pos`,
`unitPhase_exp`, `unitPhase_Gammaℝ_rec` (the density clock), `unitPhase_pi_cpow` (the exact `log π`
term), `unitPhase_Gammaℝ_decomp`. RESIDUAL (named, not `sorry`): the `T`-asymptotic of the `Γ(s/2)`
unit-phase winding (`Im log Γ ~ (T/2)log(T/2) − T/2`, complex Stirling). Does NOT prove RH (this is the
counting density, not the Weil-positivity sign).

**Status (2026-12):** this module builds analytic machinery (Γ, Mellin, Stirling, Hadamard) used on the routes to RH. RH is open. RET constructs the setting natively: the weld (`WeldTheorem`), ζ as the product over the indecomposable self-covers (`TheLoopsSelfRelationsAreThePrimes`), and the unique reading equal to `completedRiemannZeta` (`TheSpectralPoleReadingIsUnique`). the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved.
-/

import RET.Convergence.RHGammaVerticalDecay
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHArchimedeanPhaseClock

open Real Complex

/-! ## The unit phase `z/‖z‖ ∈ U(1)` (branch-cut-free) -/

/-- The **unit phase** of `z`: `z/‖z‖` (∈ U(1) for `z ≠ 0`). The phase circle coordinate, with no
`arg`/`log` branch cut. -/
noncomputable def unitPhase (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

/-- The phase is multiplicative: `unitPhase(a·b) = unitPhase a · unitPhase b`. -/
theorem unitPhase_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    unitPhase (a * b) = unitPhase a * unitPhase b := by
  unfold unitPhase
  rw [norm_mul]
  push_cast
  rw [div_mul_div_comm]

/-- A positive real factor does not change the phase: `unitPhase(↑r·z) = unitPhase z` for `r > 0`. -/
theorem unitPhase_ofReal_pos_mul {r : ℝ} (hr : 0 < r) (z : ℂ) :
    unitPhase ((r : ℂ) * z) = unitPhase z := by
  unfold unitPhase
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  push_cast
  rw [mul_div_mul_left _ _ (by exact_mod_cast ne_of_gt hr)]

/-- Dividing by a positive real does not change the phase. -/
theorem unitPhase_div_ofReal_pos {r : ℝ} (hr : 0 < r) (z : ℂ) :
    unitPhase (z / (r : ℂ)) = unitPhase z := by
  have : z / (r : ℂ) = ((r⁻¹ : ℝ) : ℂ) * z := by
    rw [Complex.ofReal_inv]; ring
  rw [this, unitPhase_ofReal_pos_mul (inv_pos.mpr hr)]

/-- The phase of an exponential is the imaginary-part rotation: `unitPhase(e^w) = e^{i·Im w}`. -/
theorem unitPhase_exp (w : ℂ) : unitPhase (Complex.exp w) = Complex.exp ((w.im : ℂ) * Complex.I) := by
  have hsub : w - (w.re : ℂ) = (w.im : ℂ) * Complex.I := by
    apply Complex.ext <;>
      simp [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  unfold unitPhase
  rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub, hsub]

/-! ## The density clock: the `Γ_ℝ` phase recurrence -/

/-- **REAL — the density-of-states phase clock.** From `Γ_ℝ(s+2) = Γ_ℝ(s)·s/2/π` the positive real
factor `1/(2π)` drops out of the phase, so the unit phase advances by the *point's* phase per shift:
`unitPhase(Γ_ℝ(s+2)) = unitPhase(Γ_ℝ s) · unitPhase s` (for `Re s > 0`). The exact phase-increment
law — the polar companion of `RHGammaVerticalDecay`'s magnitude bound from the same recurrence. -/
theorem unitPhase_Gammaℝ_rec {s : ℂ} (hs : 0 < s.re) :
    unitPhase (Gammaℝ (s + 2)) = unitPhase (Gammaℝ s) * unitPhase s := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hΓ : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  rw [Gammaℝ_add_two hs0, div_div,
    show (2 * (π : ℂ)) = (((2 * π : ℝ)) : ℂ) by push_cast; ring,
    unitPhase_div_ofReal_pos (by positivity), unitPhase_mul hΓ hs0]

/-! ## The exact `log π` linear term, and the decomposition isolating the residual -/

/-- **REAL — the exact `π^{-s/2}` phase.** `unitPhase(π^{-s/2}) = e^{i·(−(Im s/2)·log π)}` — the
closed-form `−(T/2)log π` linear term of the Riemann–Siegel main term. -/
theorem unitPhase_pi_cpow (s : ℂ) :
    unitPhase ((π : ℂ) ^ (-s / 2)) = Complex.exp (((-s / 2).im * Real.log π : ℝ) * Complex.I) := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Complex.cpow_def_of_ne_zero hpi, unitPhase_exp]
  congr 2
  rw [← Complex.ofReal_log Real.pi_pos.le]
  simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **REAL — the archimedean phase splits**: `unitPhase(Γ_ℝ s) = unitPhase(π^{-s/2})·unitPhase(Γ(s/2))`
(`Re s > 0`). The `π^{-s/2}` factor is exact (`unitPhase_pi_cpow`); the residual is the pure `Γ(s/2)`
unit phase, whose `T`-winding asymptotic is the Stirling main term. -/
theorem unitPhase_Gammaℝ_decomp {s : ℂ} (hs : 0 < s.re) :
    unitPhase (Gammaℝ s) = unitPhase ((π : ℂ) ^ (-s / 2)) * unitPhase (Complex.Gamma (s / 2)) := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hcpow : ((π : ℂ) ^ (-s / 2)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hpi]; exact Complex.exp_ne_zero _
  have hre_eq : (s / 2).re = s.re / 2 := by
    rw [Complex.div_re]
    simp only [Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_ofNat]
    ring
  have hsdiv : (0:ℝ) < (s / 2).re := by rw [hre_eq]; linarith
  have hΓ : Complex.Gamma (s / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro m hcontra
    rw [hcontra] at hsdiv
    simp only [Complex.neg_re, Complex.natCast_re] at hsdiv
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  rw [Gammaℝ_def, unitPhase_mul hcpow hΓ]

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `unitPhase` + `unitPhase_mul`/`_ofReal_pos_mul`/`_div_ofReal_pos`
   (the branch-free phase algebra); `unitPhase_exp` (`e^w` has phase `e^{i Im w}`);
   `unitPhase_Gammaℝ_rec` (the density-of-states phase clock — the polar companion of
   `RHGammaVerticalDecay`'s magnitude bound, from the same `Gammaℝ_add_two`); `unitPhase_pi_cpow`
   (the exact `−(T/2)log π` linear term); `unitPhase_Gammaℝ_decomp` (the split isolating the residual
   to the pure `Γ(s/2)` phase).

2. **What this establishes (reframe-first, honest-partial).** The archimedean phase = the Riemann–Siegel
   main term carrier; its exact increment law (the clock) and its exact `log π` linear term are native.
   This is the magnitude/phase polar split of one recurrence: `RHGammaVerticalDecay` took `|Γ_ℝ|`
   (→ inversion control), this takes `arg Γ_ℝ` (→ counting density).

3. **RESIDUAL (named, not `sorry`).** The `T`-asymptotic of the `Γ(s/2)` unit-phase winding —
   `Im log Γ(¼+iT/2) ~ (T/2)log(T/2) − T/2` (complex Stirling / Euler–Maclaurin). NOT a finite
   recurrence telescope (the σ-recurrence advances `Re`, the asymptotic lives in `T`); absent from
   mathlib4 HEAD. This is the counting density, NOT the Weil-positivity sign. Does NOT prove RH.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms unitPhase_Gammaℝ_rec
#print axioms unitPhase_pi_cpow
#print axioms unitPhase_Gammaℝ_decomp

end RET.Convergence.RHArchimedeanPhaseClock
