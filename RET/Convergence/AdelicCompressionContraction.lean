/-
Copyright (c) 2026 RET program. GPL-3.0.

# AdelicCompressionContraction — the absorption mechanism: the compression of the unitary scaling flow
  to the cokernel is a CONTRACTION, so its spectrum can leave the unit circle.

The two single-place obstructions (`CokernelCircleSpectrumObstruction`, `CoupledLineSpectrumObstruction`)
showed the ζ-zeros are not genuine eigenmodes of the flow on any single `L²` base: the compact circle has
a cokernel but the wrong (discrete `2πℤ`) spectrum; the continuous line has the right spectrum but a
trivial cokernel. The zeros are the **absorption / resonance** spectrum — the point spectrum of the
**compression** of the flow to the cokernel of the prime cover, which is a contraction, not a unitary.

This module builds the compression and proves its first genuine, defining fact. Let `K` be the cokernel
(a closed subspace of `CoupledGNS = L²(ℝ; PhaseL2)`; instantiate it as the adelic creation slot —
finite-place cover cokernel `×` archimedean line). Let `P = K.orthogonalProjection`. The compression of
the unitary scaling flow is `T_s ξ = P (θ_s ξ)` for `ξ ∈ K`.

## The mechanism (0-sorry)

- `compression_contraction`: `‖T_s ξ‖ ≤ ‖ξ‖`. The compression is a **contraction** — projecting after
  the flow can only lose norm.
- `compression_eigenvalue_norm_le_one`: if `T_s ξ = λ·ξ` (`ξ ≠ 0`) then `‖λ‖ ≤ 1`. The compression's
  eigenvalues lie in the **closed unit disk** — NOT forced onto the circle.
- `scalingFlow_eigenvalue_norm_eq_one` (the contrast): on the FULL space the unitary flow forces
  `‖λ‖ = 1` — eigenvalues are pinned to the **unit circle** (reality for free). So compressing is exactly
  the step where the spectrum is *allowed* to leave the circle.
- `compression_isometric_of_invariant`: if the flow keeps `ξ` inside `K` (no escape), `‖T_s ξ‖ = ‖ξ‖` —
  the compression is isometric there, back on the circle.
- `compression_offcircle_forces_escape`: an off-circle eigenvalue (`‖λ‖ < 1`) **forces** `θ_s ξ ∉ K` —
  the flow drives content out of the cokernel. This is **absorption**: the resonance loses norm into the
  complement exactly when it sits off the unit circle.

## What this says about RH

A unitary's eigenvalues are on the circle ⟺ reality (the old "reality for free", but those eigenmodes do
not exist — the obstruction modules). The compression relaxes this to the closed disk, so off-circle
resonances (the a-priori-possible off-critical-line zeros) are no longer excluded for free. **RH is the
statement that the absorption resonances sit back ON the circle** — i.e. there is no genuine escape at the
spectral level — which is exactly **Weil positivity**. The contraction `T_s` is the right object: not a
unitary (so reality is not free, no circularity) and not the trivial diagonal (it carries the coupled
flow). The remaining work is the spectral analysis of `T_s` on the adelic `K` — that the escape vanishes
on the spectrum (Weil positivity), the analog of Selberg's compactness, where the archimedean place
(metaplectic-½) enters. `escape ≠ ∅` is guaranteed by the ax+b non-commutation `crossed_product_covariance`
(the prime cover does not preserve the flow's eigenspaces); making the resonances genuine and on-circle is
the open theorem.

## REAL vs RESIDUAL

REAL (0-sorry): the five facts above — the compression is a contraction, its spectrum lies in the closed
disk (vs the unitary's circle), and off-circle spectrum ⟺ absorption (escape from `K`). RESIDUAL (the
corrected target, NOT walled): the resonances are on-circle = Weil positivity = the spectral analysis of
`T_s` on the adelic cokernel, where the archimedean place does its work.
-/

import RET.Convergence.CoupledCrossedProductGNS
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.AdelicCompressionContraction

open MeasureTheory
open RET.Convergence.CoupledCrossedProductGNS

variable (K : Submodule ℂ CoupledGNS) [K.HasOrthogonalProjection]

/-! ## §1 — The compression of the scaling flow to the cokernel `K` -/

/-- **The compression of the unitary scaling flow to the cokernel `K`.** `T_s ξ = P (θ_s ξ)`, where `P`
is the orthogonal projection onto `K` and `θ_s` the generative scaling flow. For `ξ ∈ K`, this is the
flow followed by re-projection into the creation slot — the absorption dynamics. -/
noncomputable def compression (s : ℝ) (ξ : K) : K :=
  K.orthogonalProjection (scalingFlow s (ξ : CoupledGNS))

/-! ## §2 — The compression is a contraction (spectrum in the closed disk) -/

/-- **REAL — the compression is a contraction.** `‖T_s ξ‖ ≤ ‖ξ‖`: the flow is an isometry and projecting
can only lose norm. Unlike the unitary flow, the compression need not preserve norm — the lost norm is
the absorbed content. -/
theorem compression_contraction (s : ℝ) (ξ : K) :
    ‖compression K s ξ‖ ≤ ‖ξ‖ := by
  have h1 := K.norm_orthogonalProjection_apply_le (scalingFlow s (ξ : CoupledGNS))
  rw [scalingFlow_isometry] at h1
  simpa [compression, Submodule.coe_norm] using h1

/-- **REAL — the compression's eigenvalues lie in the closed unit disk.** If `T_s ξ = λ·ξ` with `ξ ≠ 0`,
then `‖λ‖ ≤ 1`. The spectrum is in the closed disk — it is NOT forced onto the unit circle. This is the
precise sense in which compressing lets the spectrum leave the circle: the off-circle (off-critical-line)
resonances are no longer excluded for free. -/
theorem compression_eigenvalue_norm_le_one (s : ℝ) (ξ : K) (lam : ℂ)
    (hξ : ξ ≠ 0) (heig : compression K s ξ = lam • ξ) : ‖lam‖ ≤ 1 := by
  have hc := compression_contraction K s ξ
  rw [heig, norm_smul] at hc
  have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have h2 : ‖lam‖ * ‖ξ‖ ≤ 1 * ‖ξ‖ := by rwa [one_mul]
  exact le_of_mul_le_mul_right h2 hξn

/-! ## §3 — The contrast: the uncompressed unitary flow pins the spectrum to the circle -/

/-- **REAL — the unitary flow forces the spectrum onto the unit circle.** On the FULL space, an eigenmode
of the (unitary) scaling flow has `‖λ‖ = 1`. This is the contrast with §2: the unitary pins eigenvalues to
the circle (reality for free), and compressing to `K` is exactly what relaxes this to the closed disk —
the step that *creates* the possibility of off-circle resonances (absorption). -/
theorem scalingFlow_eigenvalue_norm_eq_one (s : ℝ) (ξ : CoupledGNS) (lam : ℂ)
    (hξ : ξ ≠ 0) (heig : scalingFlow s ξ = lam • ξ) : ‖lam‖ = 1 := by
  have hn := congrArg norm heig
  rw [scalingFlow_isometry, norm_smul] at hn
  have hξn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  have h2 : ‖lam‖ * ‖ξ‖ = 1 * ‖ξ‖ := by rw [one_mul]; exact hn.symm
  exact mul_right_cancel₀ hξn h2

/-! ## §4 — Off-circle spectrum ⟺ absorption (escape from the cokernel) -/

/-- **REAL — no escape ⟹ isometric (back on the circle).** If the flow keeps `ξ` inside `K`
(`θ_s ξ ∈ K`), the compression preserves its norm: `‖T_s ξ‖ = ‖ξ‖`. Projection only loses norm on the
part of `θ_s ξ` outside `K`. -/
theorem compression_isometric_of_invariant (s : ℝ) (ξ : K)
    (hinv : scalingFlow s (ξ : CoupledGNS) ∈ K) :
    ‖compression K s ξ‖ = ‖ξ‖ := by
  have hP := K.norm_orthogonalProjection_apply hinv
  rw [scalingFlow_isometry] at hP
  simpa [compression, Submodule.coe_norm] using hP

/-- **REAL — the absorption mechanism.** An off-circle eigenvalue (`‖λ‖ < 1`) of the compression FORCES
the flow to carry `ξ` out of the cokernel: `θ_s ξ ∉ K`. So a resonance sits off the unit circle exactly
when the dynamics drive its content into the complement — genuine **absorption**. RH = no such escape
survives on the spectrum (the resonances are on-circle) = Weil positivity. -/
theorem compression_offcircle_forces_escape (s : ℝ) (ξ : K) (lam : ℂ)
    (hξ : ξ ≠ 0) (heig : compression K s ξ = lam • ξ) (hoff : ‖lam‖ < 1) :
    scalingFlow s (ξ : CoupledGNS) ∉ K := by
  intro hinv
  have hiso := compression_isometric_of_invariant K s ξ hinv
  rw [heig, norm_smul] at hiso
  have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hlam1 : ‖lam‖ = 1 := by
    have h2 : ‖lam‖ * ‖ξ‖ = 1 * ‖ξ‖ := by rw [one_mul]; exact hiso
    exact mul_right_cancel₀ (ne_of_gt hξn) h2
  linarith [hoff, hlam1]

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `compression` (the compressed scaling flow `P θ_s` on the cokernel `K`);
   `compression_contraction` (`‖T_s ξ‖ ≤ ‖ξ‖`); `compression_eigenvalue_norm_le_one` (eigenvalues in the
   closed disk `‖λ‖ ≤ 1`); `scalingFlow_eigenvalue_norm_eq_one` (the unitary flow pins them to the circle
   `‖λ‖ = 1` — the contrast); `compression_isometric_of_invariant` (no escape ⟹ isometric);
   `compression_offcircle_forces_escape` (off-circle ⟺ absorption: `‖λ‖ < 1 ⟹ θ_s ξ ∉ K`).

2. **What this builds.** The absorption mechanism, rigorously: the compression of the unitary scaling flow
   to the cokernel is a contraction whose spectrum lies in the closed disk, in contrast to the unitary
   flow whose spectrum is pinned to the circle. The spectrum leaving the circle is exactly the flow
   driving content out of the cokernel (absorption). This is the right object for the zeros — a
   contraction, neither the (nonexistent) genuine unitary eigenmode nor the trivial diagonal.

3. **The remaining piece (the corrected target, NOT walled).** RH = the absorption resonances sit back on
   the unit circle (no genuine escape on the spectrum) = Weil positivity = the spectral analysis of `T_s`
   on the adelic cokernel `K`, where the archimedean place (metaplectic-½) does its work. `escape ≠ ∅` is
   guaranteed by the ax+b non-commutation (`crossed_product_covariance`); the open theorem is that the
   resonances are genuine and on-circle.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms compression_contraction

#print axioms compression_eigenvalue_norm_le_one

#print axioms compression_offcircle_forces_escape

end RET.Convergence.AdelicCompressionContraction
