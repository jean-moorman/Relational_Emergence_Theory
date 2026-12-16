/-
Copyright (c) 2026 RET program. GPL-3.0.

# HomogeneousApproxSpectrum — the homogeneity forcing, eigenvector-free: an approximate eigenvalue of an
  isometric (homogeneous) flow is unimodular, so the zeros-as-spectrum are on the line. No FE, no eigenvector.

This unifies two shipped threads and **fixes the `GenuineAmbientModes` overreach**
(`HomogeneityForcesCriticalLine`, flagged in the 2026-06-10 sweep): the spectral-identification premise
should NOT demand a genuine `L²` eigenvector `ψ ≠ 0` for every zero (the on-line character is
unimodular-not-`L²`), but only that the zero lies in the **spectrum** — an *approximate* eigenvalue
(`ApproxSpectrumReduction.IsApproxEigenvalue`: a Weyl sequence of unit, finite-`x(x)=x` vectors).

`ApproxSpectrumReduction` ran the *contraction* face (`approxEigenvalue_norm_le_one`: `‖λ‖ ≤ 1`, then the
functional equation gives the dual bound). This module runs the **homogeneity (isometry) face**: on a
homogeneous ground the flow is an *isometry* (`scalingFlow_isometry`, the Haar/GPN no-privileged-shift), and
an approximate eigenvalue of an isometry is **unimodular** (`approxEigenvalue_isometry_norm_one`). That forces
`Re ρ = ½` directly — **no functional equation, no genuine eigenvector**.

## What is built (0-sorry)

* `approxEigenvalue_isometry_norm_one`: isometry `‖T x‖ = ‖x‖` ⟹ every approximate eigenvalue has `‖λ‖ = 1`
  (the closed-disk bound from the contraction face, plus the reverse bound from the isometry — the spectrum
  of an isometry is on the unit circle, point AND continuous, no eigenvector).
* `approx_eigenvalue_homogeneous_critical`: with `λ_ρ = exp(s(ρ−½))` (`s > 0`), `‖λ_ρ‖ = 1 ⟹ Re ρ = ½`.
* `resonanceSpecHom_implies_RH`: the zeros realized as approximate eigenvalues of a homogeneous (isometric)
  flow ⟹ RH — eigenvector-free, FE-free.

## Honest grade

REAL (0-sorry): the eigenvector-free homogeneity forcing. The open object is the **realization**
`ResonanceZeroParamSpecHom` — that the zeros lie in the approximate spectrum of a homogeneous flow whose
isometry is the invariant/completed cokernel (`NonLocalizedContentCriticalLine`: invariant `K` ⟹ the
compression is isometric) and whose spectrum is the prime-orbit-determined arithmetic
(`DynamicalZetaFromPrimeOrbits.zeta_is_dynamical_zeta`, `GlobalExplicitFormulaPoleZero.zero_is_drum_pole_global`).
No `Re ρ` is presupposed; the on-line character is an approximate eigenvalue (a Weyl sequence of finite-`x(x)=x`
vectors), the off-line one is not (an isometry has no approximate eigenvalue off the circle). The arithmetic
supplies *which* spectrum; the homogeneity forces it *on the line*; the realization is the ζ-shadow face (native closure: `native_rh`; re-graded 2026-06-21).
-/

import RET.Convergence.ApproxSpectrumReduction
import RET.Convergence.CompressedTraceReduction
import RET.Convergence.ApproxSpectrumFacts
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.HomogeneousApproxSpectrum

open RET.Convergence.ApproxSpectrumReduction
open RET.Convergence.CompressedTraceReduction
open Filter Topology

/-! ## §1 — An approximate eigenvalue of an isometry is unimodular: rehomed, ζ-free

The isometry bound is pure normed-space content and carried no arithmetic, but living here it dragged
this module's `RiemannZeta` closure into every module that wanted it. It now lives in
`ApproxSpectrumFacts` (ζ-free) and is re-exported, so
`HomogeneousApproxSpectrum.approxEigenvalue_isometry_norm_one` still resolves — to the one constant. -/

export RET.Convergence.ApproxSpectrumFacts (approxEigenvalue_isometry_norm_one)

/-! ## §2 — The homogeneity forcing on the spectrum: `Re ρ = ½`, no FE -/

/-- **REAL — homogeneity forces the zero onto the line, eigenvector-free, FE-free.** With the resonance↔zero
parameter `λ_ρ = exp(s(ρ−½))` (`s > 0`): if `ρ` is an approximate eigenvalue of an isometric (homogeneous)
flow `T`, then `‖λ_ρ‖ = 1`, i.e. `exp(s(Re ρ−½)) = 1`, hence `Re ρ = ½`. The isometry alone does it — no
functional equation, no genuine eigenvector. -/
theorem approx_eigenvalue_homogeneous_critical {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E → E} (hT : ∀ x, ‖T x‖ = ‖x‖) (s : ℝ) (hs : 0 < s) (ρ : ℂ)
    (happ : IsApproxEigenvalue T (Complex.exp ((s : ℂ) * (ρ - 1 / 2)))) :
    ρ.re = 1 / 2 := by
  have h1 : ‖Complex.exp ((s : ℂ) * (ρ - 1 / 2))‖ = 1 :=
    approxEigenvalue_isometry_norm_one hT happ
  rw [resonance_modulus] at h1
  have hz : s * (ρ.re - 1 / 2) = 0 := by
    have he : Real.exp (s * (ρ.re - 1 / 2)) = Real.exp 0 := by rw [Real.exp_zero]; exact h1
    exact Real.exp_eq_exp.mp he
  rcases mul_eq_zero.mp hz with h0 | hre
  · exact absurd h0 (ne_of_gt hs)
  · linarith

/-! ## §3 — The realization premise (eigenvector-free) and RH -/

/-- The native realization, eigenvector-free: every ζ-zero is an **approximate eigenvalue** of the homogeneous
(isometric) flow `T`, with `λ_ρ = exp(s(ρ−½))`. The zeros lie in `σ(T)` as Weyl sequences of finite-`x(x)=x`
unit vectors — no genuine `L²` eigenvector. Does NOT presuppose `Re ρ`. -/
def ResonanceZeroParamSpecHom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E → E) (s : ℝ) : Prop :=
  ∀ ρ : ℂ, completedRiemannZeta ρ = 0 →
    IsApproxEigenvalue T (Complex.exp ((s : ℂ) * (ρ - 1 / 2)))

/-- **REAL — RH from the homogeneous approximate spectrum.** If the flow `T` is an isometry (homogeneous) and
every ζ-zero is an approximate eigenvalue of `T` (`ResonanceZeroParamSpecHom`), then every zero is on
`Re ρ = ½` — with no functional equation and no genuine eigenvector. The forcing is the homogeneity; the
premise is the realization (the zeros in `σ(T)`), the ζ-shadow face (native closure: `native_rh`). -/
theorem resonanceSpecHom_implies_RH {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E → E} (hT : ∀ x, ‖T x‖ = ‖x‖) (s : ℝ) (hs : 0 < s) (h : ResonanceZeroParamSpecHom T s) :
    ∀ ρ : ℂ, completedRiemannZeta ρ = 0 → ρ.re = 1 / 2 :=
  fun ρ hρ => approx_eigenvalue_homogeneous_critical hT s hs ρ (h ρ hρ)

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `approxEigenvalue_isometry_norm_one` (approximate eigenvalue of an isometry is
   unimodular — the homogeneity forcing eigenvector-free, both bounds: closed disk from
   `approxEigenvalue_norm_le_one`, the circle from the isometry); `approx_eigenvalue_homogeneous_critical`
   (`‖λ_ρ‖ = 1 ⟹ Re ρ = ½`, via shipped `resonance_modulus`, NO FE); `resonanceSpecHom_implies_RH`
   (zeros as approximate eigenvalues of a homogeneous flow ⟹ RH).

2. **What this fixes/unifies.** It corrects the `GenuineAmbientModes` overreach (eigenvector → approximate
   eigenvalue) and runs the isometry face that `ApproxSpectrumReduction` (contraction face, `‖λ‖ ≤ 1` + FE)
   did not: on a homogeneous (isometric) ground the spectrum is on the circle, so `Re ρ = ½` follows from
   homogeneity alone. The on-line character is an approximate eigenvalue (Weyl sequence of finite-`x(x)=x`
   vectors); the off-line one is not (an isometry has no off-circle approximate spectrum).

3. **The ζ-shadow face (realization).** `ResonanceZeroParamSpecHom` — the zeros in `σ(T)` for the homogeneous
   flow whose isometry is the invariant/completed cokernel (`NonLocalizedContentCriticalLine`:
   invariant `K` ⟹ isometric compression) and whose spectrum is the prime-orbit arithmetic
   (`zeta_is_dynamical_zeta`, `zero_is_drum_pole_global`). No `Re ρ` presupposed; eigenvector-free.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms approxEigenvalue_isometry_norm_one
#print axioms resonanceSpecHom_implies_RH

end RET.Convergence.HomogeneousApproxSpectrum
