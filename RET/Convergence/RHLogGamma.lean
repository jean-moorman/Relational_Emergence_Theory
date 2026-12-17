/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHLogGamma

**Complex `logGamma` — the continuous logarithm of Γ, assembled natively from the cover + the polar
lifts.**

A continuous complex `logGamma` is the lift of `Γ` (nonvanishing on `Re > 0`) through the universal
cover `exp : ℂ → ℂˣ`. It is the missing object behind the complex-Stirling residual. This module
ships it in two genuinely-native pieces:

  * **Principal local branch** (Mathlib `clog`): `logGamma s := log(Γ s)`, with `exp∘logGamma = Γ`
    (`exp_logGamma`), polar parts `Re = log‖Γ‖` / `Im = arg Γ` (`logGamma_re/_im`), and — where Γ
    avoids the slit — holomorphic with **derivative the digamma** `logDeriv Γ` (`hasDerivAt_logGamma`).
    This is a genuine logarithm of Γ, but its `Im` is the *principal* `arg` (which jumps as Γ winds).

  * **Continuous branch from the polar lifts** (RET `IsPhaseLift` + `cover_π`): the genuine continuous
    `logGamma` is `log‖Γ‖ + i·L` where `L` is a *continuous arg-lift* (not the principal `arg`).
    `exp_continuousLog`: for ANY continuous phase-lift `L` of `f` (`IsPhaseLift f L`,
    `RHZeroCountingWinding`), `exp(log‖f‖ + i·L) = f` — so `continuousLog f L` is a continuous
    logarithm of `f`, and `continuous_continuousLog` shows it is continuous. Its two polar components
    are exactly RET's shipped objects: the **log-modulus** (recurrence `logNorm_Gammaℝ_rec`) and the
    **continuous phase-lift** (`IsPhaseLift`, the `ℝ→U(1)` cover `cover_π`).

So the continuous `logGamma` = log-modulus + continuous-arg-lift, both native to RET's cover machinery.

## Honest accounting

Shipped (0-sorry, native): the principal local `logGamma` (`exp∘=Γ`, polar parts, holomorphy +
digamma derivative) and the continuous-branch assembly (`exp(log‖f‖ + i·L) = f` for any continuous
phase-lift, + continuity). RESIDUAL (named, bounded): the EXISTENCE of the global continuous phase-lift
`L` of `Γ` on `Re > 0` — i.e. **path-lifting along the covering map `cover_π`** (RET ships `cover_π`
as a genuine covering map; Mathlib has `IsCoveringMap`). That existence theorem is the one remaining
step; the assembly that turns it into a continuous `logGamma` is shipped here.

## REAL vs RESIDUAL (honest grade)

REAL (0-sorry, new): `gamma_ne_zero_of_re_pos`, `logGamma` + `exp_logGamma`, `logGamma_re/_im`,
`hasDerivAt_logGamma`/`differentiableAt_logGamma` (deriv = digamma), `continuousLog` +
`exp_continuousLog` + `continuous_continuousLog` (the continuous branch from a phase-lift). RESIDUAL
(named): existence of the global continuous phase-lift = path-lifting along `cover_π`. Does NOT prove
RH (this is the explicit-formula machine's infrastructure, not the Weil-positivity sign).

**Status (2026-12):** this module builds analytic machinery (Γ, Mellin, Stirling, Hadamard) used on the routes to RH. RH is open. RET constructs the setting natively: the weld (`WeldTheorem`), ζ as the product over the indecomposable self-covers (`TheLoopsSelfRelationsAreThePrimes`), and the unique reading equal to `completedRiemannZeta` (`TheSpectralPoleReadingIsUnique`). the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved.
-/

import RET.Convergence.RHZeroCountingWinding
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHLogGamma

open Complex
open RET.Convergence.RHZeroCountingWinding (IsPhaseLift)

/-! ## The principal local `logGamma` (Mathlib `clog`) -/

/-- `Γ s ≠ 0` for `Re s > 0`. -/
theorem gamma_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : Complex.Gamma s ≠ 0 :=
  Gamma_ne_zero (fun m => by
    intro h; rw [h] at hs; simp at hs; nlinarith [hs, Nat.cast_nonneg (α := ℝ) m])

/-- The **principal `logGamma`**: `log(Γ s)`. -/
noncomputable def logGamma (s : ℂ) : ℂ := Complex.log (Complex.Gamma s)

/-- **REAL — `logGamma` is a logarithm of Γ**: `exp(logGamma s) = Γ s` for `Re s > 0`. -/
theorem exp_logGamma {s : ℂ} (hs : 0 < s.re) : Complex.exp (logGamma s) = Complex.Gamma s :=
  Complex.exp_log (gamma_ne_zero_of_re_pos hs)

/-- **REAL — polar parts.** `Re logGamma = log‖Γ‖` (the modulus, with shipped recurrence). -/
theorem logGamma_re (s : ℂ) : (logGamma s).re = Real.log ‖Complex.Gamma s‖ :=
  Complex.log_re _

/-- **REAL — polar parts.** `Im logGamma = arg Γ` (the PRINCIPAL arg — jumps as Γ winds; the
continuous branch replaces this with a continuous lift, below). -/
theorem logGamma_im (s : ℂ) : (logGamma s).im = Complex.arg (Complex.Gamma s) :=
  Complex.log_im _

/-- **REAL — holomorphy + the digamma.** Where `Γ s` avoids the slit, `logGamma` is holomorphic with
derivative the **digamma** `logDeriv Γ = Γ'/Γ` (= RET's `logDeriv Γ_ℝ` object). -/
theorem hasDerivAt_logGamma {s : ℂ} (hpole : ∀ m : ℕ, s ≠ -m)
    (hslit : Complex.Gamma s ∈ Complex.slitPlane) :
    HasDerivAt logGamma (logDeriv Complex.Gamma s) s := by
  have hΓ : HasDerivAt Complex.Gamma (deriv Complex.Gamma s) s :=
    (differentiableAt_Gamma s hpole).hasDerivAt
  simpa only [logGamma, logDeriv] using hΓ.clog hslit

theorem differentiableAt_logGamma {s : ℂ} (hpole : ∀ m : ℕ, s ≠ -m)
    (hslit : Complex.Gamma s ∈ Complex.slitPlane) : DifferentiableAt ℂ logGamma s :=
  (hasDerivAt_logGamma hpole hslit).differentiableAt

/-! ## The continuous branch, assembled from a phase-lift (RET `IsPhaseLift` + `cover_π`) -/

/-- The **continuous logarithm** of `f` built from a continuous arg-lift `L`: `log‖f‖ + i·L`. -/
noncomputable def continuousLog (f : ℝ → ℂ) (L : ℝ → ℝ) : ℝ → ℂ :=
  fun t => (Real.log ‖f t‖ : ℂ) + Complex.I * (L t : ℂ)

/-- **REAL — the continuous branch IS a logarithm.** For any continuous phase-lift `L` of `f`
(`IsPhaseLift`), `exp(continuousLog f L t) = f t` (where `f t ≠ 0`). The continuous `logGamma` is
`log‖Γ‖ + i·(continuous arg-lift)` — the log-modulus (shipped recurrence) plus the continuous lift
(`IsPhaseLift`, `cover_π`), NOT the principal `arg`. -/
theorem exp_continuousLog {f : ℝ → ℂ} {L : ℝ → ℝ} (hL : IsPhaseLift f L) {t : ℝ} (ht : f t ≠ 0) :
    Complex.exp (continuousLog f L t) = f t := by
  unfold continuousLog
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr ht)]
  exact (hL.2 t).symm

/-- **REAL — the continuous branch is continuous.** -/
theorem continuous_continuousLog {f : ℝ → ℂ} {L : ℝ → ℝ} (hf : Continuous f)
    (hfne : ∀ t, f t ≠ 0) (hL : IsPhaseLift f L) : Continuous (continuousLog f L) := by
  have h1 : Continuous (fun t => (Real.log ‖f t‖ : ℂ)) :=
    Complex.continuous_ofReal.comp (hf.norm.log (fun t => (norm_pos_iff.mpr (hfne t)).ne'))
  have h2 : Continuous (fun t => Complex.I * (L t : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp hL.1)
  exact h1.add h2

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** The principal local `logGamma = log∘Γ`: `exp_logGamma` (it is a logarithm
   of Γ on `Re > 0`), `logGamma_re/_im` (polar parts), `hasDerivAt_logGamma`/`differentiableAt_logGamma`
   (holomorphic where Γ avoids the slit, derivative = the digamma `logDeriv Γ`). The continuous branch:
   `continuousLog f L = log‖f‖ + i·L`, `exp_continuousLog` (it is a logarithm of `f` for any continuous
   phase-lift `L`), `continuous_continuousLog`.

2. **What this establishes (reframe-first).** Complex `logGamma` is the lift of Γ along the `exp`
   cover; its two polar parts are RET-native — the log-modulus (`logNorm_Gammaℝ_rec`) and the
   continuous arg-lift (`IsPhaseLift`, the `ℝ→U(1)` cover `cover_π`). The continuous branch is
   assembled here from any phase-lift; the principal branch (Mathlib `clog`) gives the local
   holomorphic version + the digamma derivative.

3. **RESIDUAL (named, bounded).** Existence of the global continuous phase-lift `L` of `Γ` on `Re > 0`
   — path-lifting along the covering map `cover_π` (RET ships `cover_π`; Mathlib has `IsCoveringMap`).
   The assembly turning that lift into a continuous `logGamma` is shipped here. This is explicit-formula
   infrastructure, NOT the Weil-positivity sign. Does NOT prove RH.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms exp_logGamma
#print axioms hasDerivAt_logGamma
#print axioms exp_continuousLog
#print axioms continuous_continuousLog

end RET.Convergence.RHLogGamma
