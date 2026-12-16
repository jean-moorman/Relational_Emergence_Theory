/-
Copyright (c) 2026 RET program. GPL-3.0.

# ApproxSpectrumReduction — the target on the FULL spectrum: the contraction bound holds for approximate
  eigenvalues (Weyl sequences), so critical-line zeros need no `L²` eigenvector — the boundary residual
  dissolves.

`ResonanceEigenfunction` showed the genuine `L²` resonance eigenmodes exist only for `Re ρ < ½`; at the
critical line the eigenfunction is unimodular (`‖f_ρ‖ ≡ 1`), not `L²` — the continuous-spectrum boundary.
That made `ResonanceZeroParam` (a genuine point eigenvector for EVERY zero) the wrong, over-strong object:
it demanded `L²` eigenvectors exactly where they cannot exist. The holistic correction is to ask only that
the zeros lie in the **spectrum** of the compression `T_s` — point OR continuous — i.e. that they are
**approximate eigenvalues** (limits of unit vectors `ξₙ` with `‖T_s ξₙ − λ ξₙ‖ → 0`). Continuous-spectrum
boundary points are approximate eigenvalues with no genuine eigenvector, so the critical line fits with no
rigging.

## The load-bearing fact (0-sorry)

`approxEigenvalue_norm_le_one`: for any contraction (`‖T x‖ ≤ ‖x‖`), every approximate eigenvalue satisfies
`‖λ‖ ≤ 1`. (A Weyl sequence of unit vectors gives `‖λ‖ = ‖λ ξₙ‖ ≤ ‖λ ξₙ − T ξₙ‖ + ‖T ξₙ‖ ≤ εₙ + 1 → 1`.)
So the whole spectrum of a contraction lies in the closed unit disk — **including the boundary circle**,
where the continuous spectrum lives. The contraction bound never needed point eigenvectors.

## The reduction, restated on the spectrum (0-sorry)

`ResonanceZeroParamSpec s`: every completed-ζ zero `ρ` is an **approximate eigenvalue** of `T_s` (on some
adelic cokernel `K`) with `λ_ρ = exp(s(ρ−½))`. Weaker than `ResonanceZeroParam` (point ⊆ approximate
spectrum), and satisfiable on the boundary. Then:
- `resonanceSpec_forces_left`: the contraction bound on approximate eigenvalues ⟹ `Re ρ ≤ ½`;
- `resonanceSpec_implies_RH`: + the functional equation ⟹ `Re ρ = ½` — **RH**.

Identical reduction, now on the full spectrum. **The `L²`-boundary residual of `ResonanceEigenfunction`
is dissolved**: critical-line zeros enter as boundary continuous spectrum (`‖λ‖ = 1`, approximate
eigenvalues), needing no genuine `L²` eigenmode. The remaining open object is route-independent and
non-pathological: the zeros lie in `σ(T_s)` — the explicit formula realizing the compressed flow's
spectrum (Connes), with no spurious eigenvector demand.

## REAL vs RESIDUAL

REAL (0-sorry): `approxEigenvalue_norm_le_one` (the contraction bound for approximate eigenvalues / the
full spectrum in the closed disk); `resonanceSpec_forces_left` (⟹ `Re ρ ≤ ½`); `resonanceSpec_implies_RH`
(+ FE ⟹ RH). RESIDUAL: `ResonanceZeroParamSpec` — the zeros lie in the spectrum of `T_s` (the
spectral realization, now with no `L²`-boundary pathology).
-/

import RET.Convergence.AdelicCompressionContraction
import RET.Convergence.CompressedTraceReduction
import RET.Convergence.ApproxSpectrumFacts
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.ApproxSpectrumReduction

open RET.Convergence.CoupledCrossedProductGNS
open RET.Convergence.AdelicCompressionContraction
open RET.Convergence.CompressedTraceReduction
open RET.Convergence.ApproxSpectrumFacts
open Filter Topology

/-! ## §1 — Approximate eigenvalues and the contraction bound: rehomed, ζ-free

`IsApproxEigenvalue` and `approxEigenvalue_norm_le_one` are pure normed-space content and carried no
arithmetic, but living here they dragged this module's `RiemannZeta` import into the closure of every
module that wanted the *definition* of the approximate spectrum. They now live in
`ApproxSpectrumFacts` (ζ-free) and are re-exported below, so `ApproxSpectrumReduction.IsApproxEigenvalue`
still resolves — to the one constant, since an `export` is name resolution and not a second definition. -/

export RET.Convergence.ApproxSpectrumFacts (IsApproxEigenvalue approxEigenvalue_norm_le_one)

/-! ## §2 — The target on the spectrum, and the reduction -/

/-- **THE TARGET (open), now on the full spectrum.** Every completed-ζ zero `ρ` is an APPROXIMATE
eigenvalue of the compression `T_s` (on some adelic cokernel `K`) with `λ_ρ = exp(s(ρ−½))`. Weaker than
`ResonanceZeroParam` — it allows boundary (continuous-spectrum) realization, so critical-line zeros need no
`L²` eigenvector. -/
def ResonanceZeroParamSpec (s : ℝ) : Prop :=
  ∀ ρ : ℂ, completedRiemannZeta ρ = 0 →
    ∃ (K : Submodule ℂ CoupledGNS) (hK : K.HasOrthogonalProjection),
      IsApproxEigenvalue (@compression K hK s) (Complex.exp ((s : ℂ) * (ρ - 1 / 2)))

/-- **REAL — the reduction on the spectrum.** Given the spectral target (`s > 0`), the contraction bound
for approximate eigenvalues forces every ζ-zero into `Re ρ ≤ ½`. Uses only `‖λ‖ ≤ 1`, valid for the full
spectrum (point and continuous). -/
theorem resonanceSpec_forces_left (s : ℝ) (hs : 0 < s) (h : ResonanceZeroParamSpec s) :
    ∀ ρ : ℂ, completedRiemannZeta ρ = 0 → ρ.re ≤ 1 / 2 := by
  intro ρ hρ
  obtain ⟨K, hK, happ⟩ := h ρ hρ
  have hle : ‖Complex.exp ((s : ℂ) * (ρ - 1 / 2))‖ ≤ 1 :=
    approxEigenvalue_norm_le_one (fun x => @compression_contraction K hK s x) happ
  rw [resonance_modulus] at hle
  have hmul : s * (ρ.re - 1 / 2) ≤ 0 := by
    have h0 : Real.exp (s * (ρ.re - 1 / 2)) ≤ Real.exp 0 := by rwa [Real.exp_zero]
    exact Real.exp_le_exp.mp h0
  by_contra hcon
  rw [not_le] at hcon
  exact absurd hmul (not_le.mpr (mul_pos hs (by linarith)))

/-- **REAL — the reduction to RH, on the spectrum.** Given the spectral target (`s > 0`), the functional
equation makes the dual zero `1−ρ` land in `Re ≤ ½` too, so `Re ρ = ½` — **RH** — with no `L²` eigenvector
demand; critical-line zeros enter as boundary continuous spectrum. -/
theorem resonanceSpec_implies_RH (s : ℝ) (hs : 0 < s) (h : ResonanceZeroParamSpec s) :
    ∀ ρ : ℂ, completedRiemannZeta ρ = 0 → ρ.re = 1 / 2 := by
  intro ρ hρ
  have h1 : ρ.re ≤ 1 / 2 := resonanceSpec_forces_left s hs h ρ hρ
  have hρ2 : completedRiemannZeta (1 - ρ) = 0 := by
    rw [completedRiemannZeta_one_sub]; exact hρ
  have h2 : (1 - ρ).re ≤ 1 / 2 := resonanceSpec_forces_left s hs h (1 - ρ) hρ2
  rw [Complex.sub_re, Complex.one_re] at h2
  linarith

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `IsApproxEigenvalue` (Weyl-sequence spectrum); `approxEigenvalue_norm_le_one`
   (the contraction bound for approximate eigenvalues — the full spectrum lies in the closed disk, boundary
   included); `ResonanceZeroParamSpec` (the target on the spectrum); `resonanceSpec_forces_left`
   (⟹ `Re ρ ≤ ½`); `resonanceSpec_implies_RH` (+ functional equation ⟹ RH).

2. **What this dissolves.** `ResonanceEigenfunction` showed critical-line zeros have no `L²` eigenmode
   (unimodular, continuous-spectrum boundary). Restating the target with approximate eigenvalues
   (`IsApproxEigenvalue`) and proving the contraction bound applies to them removes the `L²`-eigenvector
   demand: critical-line zeros enter as boundary continuous spectrum (`‖λ‖ = 1`), and the reduction
   (contraction bound + functional equation ⟹ RH) goes through unchanged. The boundary residual is gone.

3. **The remaining open object (route-independent, non-pathological).** `ResonanceZeroParamSpec` — the
   zeros lie in `σ(T_s)`, the explicit formula realizing the compressed flow's spectrum (Connes). No
   spurious eigenvector demand; the critical line is the boundary continuous spectrum, which a contraction
   has natively.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms approxEigenvalue_norm_le_one

#print axioms resonanceSpec_implies_RH

end RET.Convergence.ApproxSpectrumReduction
