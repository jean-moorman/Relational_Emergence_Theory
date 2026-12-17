/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHContinuousArgLift

**Closing the `logGamma` existence residual — the continuous phase-lift, via path-lifting along the
`exp` cover.**

`RHLogGamma` reduced the continuous `logGamma` to one missing piece: the EXISTENCE of a global
continuous arg-lift `L` of `Γ` (`IsPhaseLift`), i.e. **lifting the path `t ↦ Γ(σ+it)` along the
universal cover `exp : ℂ → ℂˣ`** (`cover_π`). This module closes it, in general form and natively.

**The construction is the path-lift, realized analytically.** For a differentiable nonvanishing
`f : ℝ → ℂ`, integrate the logarithmic derivative: `g(t) = ∫₀ᵗ f'/f`. Then `f·exp(−g)` has derivative
`0` everywhere (`f'exp(−g) − f·(f'/f)exp(−g) = 0`), hence is constant `= f(0)`, so

  `f(t) = f(0)·exp(g(t))`,

and `L(t) = Im g(t) + arg f(0)` is a CONTINUOUS lift: `f(t) = ‖f(t)‖·exp(i·L(t))` (`exists_phaseLift`).
Integrating `f'/f` is exactly lifting the path along `exp` — the analytic incarnation of `cover_π`
path-lifting (FTC + "deriv 0 ⟹ constant", both Mathlib-native).

Composed with `RHLogGamma.continuousLog`/`exp_continuousLog`, this gives a genuine **continuous
logGamma** `log‖Γ‖ + i·L` with `exp∘ = Γ` — the residual is closed for every differentiable
nonvanishing function, Γ included.

## REAL vs RESIDUAL (honest grade)

REAL (0-sorry, new): **`exists_phaseLift`** — every differentiable nonvanishing `f : ℝ → ℂ` has a
continuous phase-lift (the path-lift along `exp`, via `∫ f'/f`). This CLOSES the `RHLogGamma`
existence residual: combined with `continuousLog`, the continuous `logGamma` exists. RESIDUAL: none
for this leg (the lift exists). Does NOT prove RH (explicit-formula infrastructure, not the
Weil-positivity sign).

**Status (2026-12):** this module builds analytic machinery (Γ, Mellin, Stirling, Hadamard) used on the routes to RH. RH is open. RET constructs the setting natively: the weld (`WeldTheorem`), ζ as the product over the indecomposable self-covers (`TheLoopsSelfRelationsAreThePrimes`), and the unique reading equal to `completedRiemannZeta` (`TheSpectralPoleReadingIsUnique`). the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved.
-/

import RET.Convergence.RHZeroCountingWinding
import RET.Convergence.RHLogGamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHContinuousArgLift

open Complex MeasureTheory intervalIntegral
open RET.Convergence.RHZeroCountingWinding (IsPhaseLift)

/-- **REAL — the continuous phase-lift exists (path-lift along `exp`).** Every differentiable
nonvanishing `f : ℝ → ℂ` (with continuous derivative) has a continuous arg-lift `L` with
`f t = ‖f t‖ · exp(i·L t)` (`IsPhaseLift`). The lift is `L = Im(∫₀ᵗ f'/f) + arg f(0)`: integrating
the logarithmic derivative lifts the path along the `exp` cover. Closes the `RHLogGamma` existence
residual. -/
theorem exists_phaseLift {f f' : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf'c : Continuous f') (hfc : Continuous f)
    (hfne : ∀ t, f t ≠ 0) :
    ∃ L : ℝ → ℝ, IsPhaseLift f L := by
  have hcc : Continuous (fun u => f' u / f u) := hf'c.div hfc hfne
  set g : ℝ → ℂ := fun t => ∫ u in (0 : ℝ)..t, f' u / f u with hgdef
  have hgd : ∀ t, HasDerivAt g (f' t / f t) t := by
    intro t
    rw [hgdef]
    exact integral_hasDerivAt_right (hcc.intervalIntegrable 0 t)
      (hcc.stronglyMeasurableAtFilter _ _) hcc.continuousAt
  have hgcont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hgd t).continuousAt
  -- f · exp(−g) has derivative 0 everywhere ⟹ constant = f 0
  have hh0 : ∀ t, HasDerivAt (fun t => f t * Complex.exp (-(g t))) 0 t := by
    intro t
    have d2 : HasDerivAt (fun t => Complex.exp (-(g t)))
        (Complex.exp (-(g t)) * (-(f' t / f t))) t := ((hgd t).neg).cexp
    have dm := (hf t).mul d2
    have hft := hfne t
    convert dm using 1
    field_simp
    ring
  have hdiff : Differentiable ℝ (fun t => f t * Complex.exp (-(g t))) :=
    fun t => (hh0 t).differentiableAt
  have hkey : ∀ t, f t = f 0 * Complex.exp (g t) := by
    intro t
    have hc : f t * Complex.exp (-(g t)) = f 0 * Complex.exp (-(g 0)) :=
      is_const_of_deriv_eq_zero hdiff (fun x => (hh0 x).deriv) t 0
    have hg0 : g 0 = 0 := by rw [hgdef]; simp
    rw [hg0, neg_zero, Complex.exp_zero, mul_one] at hc
    have h2 : f t * Complex.exp (-(g t)) * Complex.exp (g t) = f 0 * Complex.exp (g t) := by rw [hc]
    rwa [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one] at h2
  refine ⟨fun t => (g t).im + (f 0).arg, (Complex.continuous_im.comp hgcont).add continuous_const,
    fun t => ?_⟩
  have ha : (‖f 0‖ : ℂ) * Complex.exp (Complex.I * ↑(f 0).arg) = f 0 := by
    rw [mul_comm Complex.I (↑(f 0).arg : ℂ)]; exact Complex.norm_mul_exp_arg_mul_I (f 0)
  have hG : (↑(Real.exp (g t).re) : ℂ) * Complex.exp (Complex.I * ↑(g t).im) = Complex.exp (g t) := by
    conv_rhs => rw [← Complex.re_add_im (g t)]
    rw [Complex.exp_add]
    congr 1
    · exact Complex.ofReal_exp (g t).re
    · rw [mul_comm]
  rw [hkey t]
  symm
  calc (↑‖f 0 * Complex.exp (g t)‖ : ℂ) * Complex.exp (Complex.I * ↑((g t).im + (f 0).arg))
      = (↑(‖f 0‖ * Real.exp (g t).re) : ℂ) *
          Complex.exp (Complex.I * ↑((g t).im + (f 0).arg)) := by
        rw [norm_mul, Complex.norm_exp]
    _ = ((‖f 0‖ : ℂ) * ↑(Real.exp (g t).re)) *
          (Complex.exp (Complex.I * ↑(g t).im) * Complex.exp (Complex.I * ↑(f 0).arg)) := by
        push_cast; rw [mul_add, Complex.exp_add]
    _ = ((‖f 0‖ : ℂ) * Complex.exp (Complex.I * ↑(f 0).arg)) *
          ((↑(Real.exp (g t).re) : ℂ) * Complex.exp (Complex.I * ↑(g t).im)) := by ring
    _ = f 0 * Complex.exp (g t) := by rw [ha, hG]

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `exists_phaseLift`: every differentiable nonvanishing `f : ℝ → ℂ` (with
   continuous `f'`) has a continuous phase-lift `L` (`IsPhaseLift f L`), constructed as
   `L = Im(∫₀ᵗ f'/f) + arg f(0)`. Proof: FTC gives `g' = f'/f`; `f·exp(−g)` has derivative `0`
   (`HasDerivAt` product/chain + `f≠0`), hence is constant `= f(0)` (`is_const_of_deriv_eq_zero`),
   so `f = f(0)·exp(g)`; polar form (`norm_mul_exp_arg_mul_I`) gives the lift.

2. **What this establishes (reframe-first).** Integrating the logarithmic derivative `∫ f'/f` IS
   path-lifting along the universal cover `exp : ℂ → ℂˣ` (`cover_π`) — the analytic incarnation, built
   from Mathlib-native FTC + "deriv 0 ⟹ constant". Composed with `RHLogGamma.continuousLog`/
   `exp_continuousLog`, the continuous `logGamma` exists for every differentiable nonvanishing
   function, Γ(σ+it) (`Re > 0`) included. The `RHLogGamma` existence residual is CLOSED.

3. **RESIDUAL.** None for this leg. (The Γ instance follows by `differentiableAt_Gamma` + chain rule +
   `gamma_ne_zero_of_re_pos`.) This is explicit-formula infrastructure, NOT the Weil-positivity sign.
   Does NOT prove RH.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms exists_phaseLift

end RET.Convergence.RHContinuousArgLift
