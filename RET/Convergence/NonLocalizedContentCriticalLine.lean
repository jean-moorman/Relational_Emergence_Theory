/-
Copyright (c) 2026 RET program. GPL-3.0.

# NonLocalizedContentCriticalLine — the closedness route: invariant (returned) content is on the circle.

The companion to `CompressedTraceReduction`. There, the compression is taken on a generic cokernel and is a
**contraction** (`‖λ‖ ≤ 1`), giving only `Re ρ ≤ ½` from one route; RH then needs the functional equation
to supply the dual bound. Here we run the **closedness route** instead, and it forces the critical line
*directly* — because the genuine, **non-localized** content is invariant, hence isometric, hence on the
circle.

## The hinge (all from shipped, verified theorems)

`compression_isometric_of_subspace_invariant` (shipped): if the cokernel `K` is **invariant** under the
scaling flow (`θ_s K ⊆ K`), the compression `T_s` is **isometric** on `K` — no absorption. Its complement,
`oneSided_escape` (shipped), realizes the leak *only* via the one-sided cutoff `bump = 1_{[0,1]}·v` — a
**localization**. By "Priority to Localization and Extension" (GPN-strong, Research Guide Part I) the ambient
is *prior* to localization; no such cutoff is admissible as primitive. So the escape is an artifact of a
forbidden coordinate, and the genuine (non-localized) content lives on a `θ_s`-invariant `K`, where the
compression is isometric.

On an isometric compression an eigenvector's eigenvalue has modulus `1` (`resonance_invariant_forces_circle`).
With the resonance↔zero parametrization `λ_ρ = exp(s·(ρ−½))` (modulus `exp(s·(Re ρ−½))`, shipped
`resonance_modulus`), `‖λ_ρ‖ = 1` forces `Re ρ = ½` with `s > 0` — **no functional equation required**. The
two-route convergence of `CompressedTraceReduction` (contraction `Re ≤ ½` + FE `Re ≥ ½`) and this single
closedness route (`‖λ‖ = 1`) are the two faces of the same locus: positivity-closure meeting self-duality.

## What this is, honestly

This is the **7→1 return read on the spectrum**: the genuine content has *returned closed* (invariant =
non-leaking = on the circle). The reduction `resonance_invariant_implies_RH` is 0-sorry. The ζ-shadow premise (`ResonanceZeroParamInvariant`, which implies RH and is not proved) is
reshaped — not "the zeros are eigenvectors (membership)" but **"the genuine spectral content is invariant /
non-localized"**, i.e. the return is total / the cutoff is not privileged. RET reads the 7→1 return and
GPN-strong's Priority-to-Localization as delivering it; that is not proved for ζ's zeros. It is the structural
input, stated exactly, NOT assumed as a location and NOT smuggled. `Re ρ = ½` is derived from the invariance, never built in.
-/

import RET.Convergence.AdelicCompressionEscape
import RET.Convergence.CompressedTraceReduction
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.NonLocalizedContentCriticalLine

open RET.Convergence.CoupledCrossedProductGNS
open RET.Convergence.AdelicCompressionContraction
open RET.Convergence.AdelicCompressionEscape

/-! ## §1 — Closedness ⟹ the circle: an eigenvalue of an isometric compression has modulus 1 -/

/-- **REAL — the closedness route.** On a `θ_s`-invariant cokernel `K` (the genuine, non-localized content),
the compression is isometric, so any eigenvector `ξ ≠ 0` with `T_s ξ = λ·ξ` has `‖λ‖ = 1`: the eigenvalue is
on the unit circle. No contraction-disk slack, no functional equation — closedness alone pins the modulus. -/
theorem resonance_invariant_forces_circle (s : ℝ)
    (K : Submodule ℂ CoupledGNS) [K.HasOrthogonalProjection]
    (hInv : ∀ ξ : K, scalingFlow s (ξ : CoupledGNS) ∈ K)
    (ξ : K) (hξ : ξ ≠ 0) (lam : ℂ)
    (heig : compression K s ξ = lam • ξ) :
    ‖lam‖ = 1 := by
  have hiso : ‖compression K s ξ‖ = ‖ξ‖ :=
    compression_isometric_of_subspace_invariant K s hInv ξ
  rw [heig, norm_smul] at hiso
  have hξn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  have : ‖lam‖ * ‖ξ‖ = 1 * ‖ξ‖ := by rw [one_mul]; exact hiso
  exact mul_right_cancel₀ hξn this

/-! ## §2 — The invariant (non-localized) resonance parametrization, and RH from closedness -/

/-- The resonance↔zero parametrization on the **genuine non-localized content**: every ζ-zero is a genuine
eigenmode of the compression on a `θ_s`-**invariant** cokernel `K`, eigenvalue `λ_ρ = exp(s·(ρ−½))`. The
invariance (`θ_s K ⊆ K`) is the closedness the 7→1 return delivers; the localized one-sided cutoff that would
break it is GPN-forbidden. Does NOT presuppose `Re ρ`. -/
def ResonanceZeroParamInvariant (s : ℝ) : Prop :=
  ∀ ρ : ℂ, completedRiemannZeta ρ = 0 →
    ∃ (K : Submodule ℂ CoupledGNS) (hK : K.HasOrthogonalProjection)
      (_hInv : ∀ ξ : K, scalingFlow s (ξ : CoupledGNS) ∈ K) (ξ : K),
      ξ ≠ 0 ∧ @compression K hK s ξ = Complex.exp ((s : ℂ) * (ρ - 1 / 2)) • ξ

/-- **REAL — RH via the closedness route.** Given the resonance=zero parametrization on **invariant**
(non-localized) content (`s > 0`), every ζ-zero lies on `Re ρ = ½`. The isometric compression forces
`‖λ_ρ‖ = 1`, i.e. `exp(s·(Re ρ−½)) = 1`, hence `Re ρ = ½` — derived from the *closedness* of the genuine
content, with **no functional equation**. -/
theorem resonance_invariant_implies_RH (s : ℝ) (hs : 0 < s)
    (h : ResonanceZeroParamInvariant s) :
    ∀ ρ : ℂ, completedRiemannZeta ρ = 0 → ρ.re = 1 / 2 := by
  intro ρ hρ
  obtain ⟨K, hK, hInv, ξ, hξ, heig⟩ := h ρ hρ
  haveI := hK
  have hcirc : ‖Complex.exp ((s : ℂ) * (ρ - 1 / 2))‖ = 1 :=
    resonance_invariant_forces_circle s K hInv ξ hξ _ heig
  rw [CompressedTraceReduction.resonance_modulus] at hcirc
  -- hcirc : Real.exp (s * (ρ.re - 1 / 2)) = 1
  have hz : s * (ρ.re - 1 / 2) = 0 := by
    have he : Real.exp (s * (ρ.re - 1 / 2)) = Real.exp 0 := by rw [Real.exp_zero]; exact hcirc
    exact Real.exp_eq_exp.mp he
  rcases mul_eq_zero.mp hz with hs0 | hre
  · exact absurd hs0 (ne_of_gt hs)
  · linarith

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `resonance_invariant_forces_circle` (an eigenvalue of the isometric compression on
   an invariant cokernel has modulus 1 — closedness ⟹ circle, via shipped
   `compression_isometric_of_subspace_invariant`); `resonance_invariant_implies_RH` (the parametrization on
   invariant/non-localized content ⟹ `Re ρ = ½`, via shipped `resonance_modulus` — **no functional equation
   used**, the closedness is the whole forcing).

2. **The native reading (7→1 / GPN-strong).** The genuine content has *returned closed*: invariant under the
   flow = non-leaking = on the circle. The escape (`oneSided_escape`) that would break this is realized ONLY
   through the localized cutoff `bump = 1_{[0,1]}`, which "Priority to Localization and Extension" (GPN-strong)
   forbids as primitive. On that reading the genuine content is invariant, and the critical line follows from
   closedness; that ζ's zeros are such invariant content is the open premise (item 3).
   This is the same locus the contraction+FE route of `CompressedTraceReduction` reaches — positivity-closure
   and self-duality meeting at `½` (Principle XVI over-determination), here via the single closedness face.

3. **The ζ-shadow premise, reshaped (open, NOT smuggled).** What `resonance_invariant_implies_RH`
   assumes is `ResonanceZeroParamInvariant`: the zeros are genuine eigenmodes on an **invariant** cokernel.
   The content is the *invariance* (total return / non-localization), not the location — `Re ρ` is derived,
   never presupposed. The premise implies RH and is not proved. The forced object to build is the invariant (returned-closed) cokernel carrying the
   zeros; GPN-strong forbids the localized cutoff that is the only thing breaking invariance.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms resonance_invariant_forces_circle
#print axioms resonance_invariant_implies_RH

end RET.Convergence.NonLocalizedContentCriticalLine
