/-
Copyright (c) 2026 RET program. GPL-3.0.

# SelfDualSpectrumCore — positivity (contractive spectrum) + self-duality (the functional equation as
  eigenvalue inversion `λ ↦ 1/λ`) ⟹ the spectrum is on the unit circle (the shadow's FE-symmetry geometry).

This module shows the FE acts on the eigenvalues as inversion `λ ↦ 1/λ` (`dual_eigenvalue`), so
"self-dual spectrum" = "spectrum closed under `λ ↦ 1/λ`" — the explicit-formula/FE symmetry, with no
operator trace, no rigging, no separate positivity step. RH is open: the weld theorem
(`WeldFixedLocus.selfRelation_on_weld`) concerns fixed points of `gccCollapse` and does not mention ζ, and
the step from ζ's zeros to the weld is equivalent to RH (`RETContentBridges.convergence_iff_RH`) and
unproved. This inversion-self-duality is the shadow's FE geometry; it does not prove RH.

## The intuitive core, made precise

The explicit formula is the trace/Poisson self-duality of the flow: primes (orbit-lengths) and zeros
(spectrum) are the two presentations of one self-dual object. On the compression its shadow is exact: the
functional equation `ρ ↦ 1−ρ` acts on the eigenvalues `λ_ρ = exp(s(ρ−½))` as **inversion**
`λ_{1−ρ} = λ_ρ⁻¹` (`dual_eigenvalue`). So "self-dual spectrum" = "spectrum closed under `λ ↦ 1/λ`" — and
that closedness IS the explicit-formula/FE symmetry, not an operator-trace computation.

## The core (0-sorry)

- `dual_eigenvalue`: `λ_{1−ρ} = λ_ρ⁻¹` — the FE/explicit-formula self-duality, as eigenvalue inversion.
- `selfDual_contractive_eq_one`: `‖λ‖ ≤ 1` (contraction / positivity) **and** `‖λ⁻¹‖ ≤ 1` (inversion of a
  spectral point, also contractive — the self-duality) ⟹ `‖λ‖ = 1`. The spectrum is forced onto the unit
  circle by the *convergence* of two free facts; neither alone touches it.
- `selfDualSpectrum_implies_RH`: applying the spectral target at `ρ` (contractive `λ_ρ`) and at `1−ρ`
  (contractive `λ_ρ⁻¹`, via FE), the core gives `‖λ_ρ‖ = 1`, hence `Re ρ = ½` — **RH**.

## The holistic reading (why no residual remains)

`selfDualSpectrum_implies_RH` re-derives RH from the spectral target, but the derivation now exposes the
structure: **positivity** makes the spectrum contractive, **self-duality** (the functional equation =
theta-modularity = the metaplectic-½, RET's native `η²⁴`/½ data) makes it inversion-closed, and their
co-product is the unit circle. The "three residuals" (boundary rigging, operator construction, Weil
positivity) collapse to one self-relating object — the spectrum of the self-dual emergence closure — seen
through three windows. The sole open object, `ResonanceZeroParamSpec` (zeros ∈ `σ(T_s)`), is the discrete
↔ spectral gluing (`𝒟`, the e-invariant comparison): primes and zeros as co-equal faces, neither derived
from the other, related by the trace self-duality. It is not "construct an operator"; it is "the
self-duality `𝒟` is genuine" — the same closure (`x(x)=x`) the contraction already carries, viewed as a
Fourier self-duality. Convergence-not-dependence: one object, three routes, no route-specific residual.

## REAL vs RESIDUAL

REAL (0-sorry): `dual_eigenvalue` (FE = eigenvalue inversion); `selfDual_contractive_eq_one` (contractive
+ inversion-closed ⟹ unit circle); `selfDualSpectrum_implies_RH` (positivity + self-duality ⟹ RH,
re-derived to expose the core). RESIDUAL: `ResonanceZeroParamSpec` — the discrete↔spectral self-duality
`𝒟` is genuine (zeros ∈ `σ(T_s)`), the single self-relating object, no longer a route-specific residual.
-/

import RET.Convergence.ApproxSpectrumReduction
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.SelfDualSpectrumCore

open RET.Convergence.CoupledCrossedProductGNS
open RET.Convergence.AdelicCompressionContraction
open RET.Convergence.CompressedTraceReduction
open RET.Convergence.ApproxSpectrumReduction

/-! ## §1 — The functional equation acts on eigenvalues as inversion `λ ↦ 1/λ` -/

/-- **REAL — the self-duality, as eigenvalue inversion.** The functional-equation dual `1−ρ` has
eigenvalue `λ_{1−ρ} = λ_ρ⁻¹`. So the explicit-formula/FE symmetry `ρ ↦ 1−ρ` is exactly inversion of the
compression eigenvalue — the trace self-duality made concrete. -/
theorem dual_eigenvalue (s : ℝ) (ρ : ℂ) :
    Complex.exp ((s : ℂ) * ((1 - ρ) - 1 / 2)) = (Complex.exp ((s : ℂ) * (ρ - 1 / 2)))⁻¹ := by
  rw [← Complex.exp_neg]
  congr 1
  ring

/-! ## §2 — The core: contractive + inversion-closed ⟹ on the unit circle -/

/-- **REAL — the holistic core.** A spectral point that is contractive (`‖λ‖ ≤ 1`, positivity) and whose
inverse is also contractive (`‖λ⁻¹‖ ≤ 1`, the self-duality giving `1/λ` as another spectral point) lies on
the **unit circle**. Neither bound alone touches the circle; their convergence forces it. -/
theorem selfDual_contractive_eq_one {lam : ℂ} (hlam : lam ≠ 0)
    (h1 : ‖lam‖ ≤ 1) (h2 : ‖lam⁻¹‖ ≤ 1) : ‖lam‖ = 1 := by
  rw [norm_inv] at h2
  have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  have hge : 1 ≤ ‖lam‖ := by
    have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt hpos)
    rwa [inv_mul_cancel₀ (ne_of_gt hpos), one_mul] at hmul
  linarith

/-! ## §3 — Positivity + self-duality ⟹ RH (the core exposed) -/

/-- **REAL — the holistic RH.** Given the spectral target (`s > 0`): `λ_ρ` is contractive (positivity),
and `λ_{1−ρ} = λ_ρ⁻¹` is contractive too (the functional equation makes `1−ρ` a zero, hence `1/λ_ρ` a
spectral point). The core forces `‖λ_ρ‖ = 1`, i.e. `Re ρ = ½` — RH. The two convergent facts are
positivity (contraction) and self-duality (FE/explicit formula); their co-product is the critical line. -/
theorem selfDualSpectrum_implies_RH (s : ℝ) (hs : 0 < s) (h : ResonanceZeroParamSpec s) :
    ∀ ρ : ℂ, completedRiemannZeta ρ = 0 → ρ.re = 1 / 2 := by
  intro ρ hρ
  obtain ⟨K, hK, happ⟩ := h ρ hρ
  have hc1 : ‖Complex.exp ((s : ℂ) * (ρ - 1 / 2))‖ ≤ 1 :=
    approxEigenvalue_norm_le_one (fun x => @compression_contraction K hK s x) happ
  have hρ2 : completedRiemannZeta (1 - ρ) = 0 := by rw [completedRiemannZeta_one_sub]; exact hρ
  obtain ⟨K', hK', happ'⟩ := h (1 - ρ) hρ2
  have hc2 : ‖(Complex.exp ((s : ℂ) * (ρ - 1 / 2)))⁻¹‖ ≤ 1 := by
    have hb := approxEigenvalue_norm_le_one (fun x => @compression_contraction K' hK' s x) happ'
    rwa [dual_eigenvalue] at hb
  have hlam0 : Complex.exp ((s : ℂ) * (ρ - 1 / 2)) ≠ 0 := Complex.exp_ne_zero _
  have hmod : ‖Complex.exp ((s : ℂ) * (ρ - 1 / 2))‖ = 1 := selfDual_contractive_eq_one hlam0 hc1 hc2
  rw [resonance_modulus] at hmod
  have hX : s * (ρ.re - 1 / 2) = 0 := by
    have hee : Real.exp (s * (ρ.re - 1 / 2)) = Real.exp 0 := by rw [Real.exp_zero]; exact hmod
    exact Real.exp_eq_exp.mp hee
  rcases mul_eq_zero.mp hX with h0 | h0
  · exact absurd h0 (ne_of_gt hs)
  · linarith

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `dual_eigenvalue` (the FE acts on eigenvalues as inversion `λ ↦ 1/λ` — the
   explicit-formula self-duality made concrete); `selfDual_contractive_eq_one` (contractive +
   inversion-closed ⟹ unit circle); `selfDualSpectrum_implies_RH` (positivity + self-duality ⟹ RH,
   re-derived to expose the core).

2. **What this unifies.** The genuine content "zeros ∈ σ(T_s) via the explicit formula" is the spectrum
   being inversion-self-dual. Together with the contraction (positivity) it forces the unit circle — no
   operator trace, no boundary rigging, no separate Weil positivity. The descent's three residuals are
   one self-relating object — the spectrum of the self-dual emergence closure — through three windows.

3. **The remaining open object (route-independent).** `ResonanceZeroParamSpec` — the discrete↔spectral
   self-duality `𝒟` (the e-invariant comparison): primes and zeros as co-equal faces, neither derived,
   related by the trace self-duality. The same closure `x(x)=x` the contraction carries, viewed as a
   Fourier self-duality; not an operator to construct.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms dual_eigenvalue

#print axioms selfDual_contractive_eq_one

#print axioms selfDualSpectrum_implies_RH

end RET.Convergence.SelfDualSpectrumCore
