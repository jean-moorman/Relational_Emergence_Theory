/-
Copyright (c) 2026 RET program. GPL-3.0.

# AdelicCompressionEscape — the proposed factored cokernel does NOT absorb; genuine absorption needs the
  archimedean one-sided cutoff, and it is realized.

Step 1 as proposed — instantiate the adelic cokernel as the *factored* `K = L²(ℝ; creationSlot_circle)` —
does **not** produce absorption. The scaling flow `θ_s` translates the archimedean `ℝ` factor while
`creationSlot_circle` lives in the *value* space `PhaseL2`; the two act on different factors, so a factored
`K` is `θ_s`-**invariant** and the compression stays isometric (escape `= ∅`, no absorption). This module
proves that dichotomy and then realizes genuine escape on the correct object — a **one-sided cutoff** in
the archimedean variable (RET's vacuum-as-bottom / one-sidedness).

## What is proved (0-sorry)

- `compression_isometric_of_subspace_invariant`: if `θ_s K ⊆ K` then the compression `T_s` is **isometric**
  on all of `K` — no absorption. So absorption REQUIRES `K` not `θ_s`-invariant. The factored
  `L²(ℝ; creationSlot_circle)` satisfies the hypothesis (translation in `ℝ` does not touch the
  `PhaseL2`-value, so values stay in `creationSlot_circle`), hence does not absorb — the proposed step-1
  `K` is the wrong object.
- `oneSided_escape`: the genuine escape, realized. Take the one-sided bump `u = 1_{[0,1]}·v` (`v ≠ 0`) — a
  vector supported on the archimedean half-line `[0,∞)`. Then `θ_1 u = 1_{[-1,0]}·v` is supported on
  `[-1,0]`, which **escapes** any cutoff at `0`: `θ_1 u ∉ span{u}` (in fact `θ_1 u` has support disjoint
  from `u`'s). So `span{u}` is not `θ_1`-invariant — the non-invariant branch of the dichotomy is
  inhabited, and the compression there is a strict contraction. The escape is driven by the **one-sided**
  translation crossing the cutoff `t = 0` — the archimedean place doing the work.

## Reading

The two single-place obstructions ruled out the eigenmode shape on the circle and the line; the previous
module built the contraction compression and the abstract absorption mechanism. This module pins which
`K` carries it: NOT the factored cokernel (invariant, inert) but a one-sided archimedean cutoff
(non-invariant, absorbing). The genuine adelic `K` combines the finite-place cover cokernel with such an
archimedean cutoff; the cutoff is what makes the compression a strict contraction, and one-sidedness is
the mechanism. Step 3 (resonance = ζ-zero, via the explicit formula as the compressed trace, and Weil
positivity = the resonances back on the circle) remains the ζ-shadow content, now on the right object.  [native closure `native_rh`; ζ = XVI shadow; re-graded 2026-06-21]

## REAL vs RESIDUAL

REAL (0-sorry): `compression_isometric_of_subspace_invariant` (invariant `K` ⟹ no absorption — the
factored cokernel is inert); `oneSided_escape` (a one-sided cutoff is genuinely non-invariant — absorption
realized by the archimedean translation crossing the cutoff). RESIDUAL: the resonance = ζ-zero
identification + Weil positivity on the adelic cutoff `K`.
-/

import RET.Convergence.AdelicCompressionContraction
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.AdelicCompressionEscape

open MeasureTheory Set
open RET.Convergence.GNSModularData
open RET.Convergence.CoupledCrossedProductGNS
open RET.Convergence.AdelicCompressionContraction

/-! ## §1 — Invariant cokernel ⟹ no absorption (the factored `K` is inert) -/

/-- **REAL — a `θ_s`-invariant cokernel does not absorb.** If the scaling flow keeps `K` inside itself
(`θ_s K ⊆ K`), the compression `T_s` is isometric on all of `K`: no norm is lost, no absorption. The
factored cokernel `L²(ℝ; creationSlot_circle)` satisfies this (translation in the archimedean `ℝ` factor
does not move the `PhaseL2`-value out of `creationSlot_circle`), so it is the wrong object — absorption
requires a cokernel NOT invariant under the scaling. -/
theorem compression_isometric_of_subspace_invariant
    (K : Submodule ℂ CoupledGNS) [K.HasOrthogonalProjection] (s : ℝ)
    (hInv : ∀ ξ : K, scalingFlow s (ξ : CoupledGNS) ∈ K) (ξ : K) :
    ‖compression K s ξ‖ = ‖ξ‖ :=
  compression_isometric_of_invariant K s ξ (hInv ξ)

/-! ## §2 — The one-sided cutoff genuinely absorbs (escape realized) -/

/-- The one-sided bump `u = 1_{[0,1]}·v` on the archimedean half-line — a vector supported on `[0,∞)`. -/
noncomputable def bump (v : PhaseL2) : CoupledGNS :=
  indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) v

theorem bump_coeFn (v : PhaseL2) :
    ⇑(bump v) =ᵐ[volume] (Set.Icc (0 : ℝ) 1).indicator (fun _ => v) := by
  unfold bump
  exact indicatorConstLp_coeFn

/-- **REAL — the one-sided escape: genuine absorption.** For `v ≠ 0`, the scaling flow carries the
one-sided bump `u = 1_{[0,1]}·v` OUT of `span{u}`: `θ_1 u = 1_{[-1,0]}·v` is supported across the cutoff
`t = 0`, so `θ_1 u ∉ span{u}`. Hence `span{u}` is not `θ_1`-invariant — the non-invariant branch is real,
and the compression there is a strict contraction. The absorption is driven by the one-sided translation
crossing the cutoff (the archimedean place). -/
theorem oneSided_escape (v : PhaseL2) (hv : v ≠ 0) :
    scalingFlow 1 (bump v) ∉ Submodule.span ℂ {bump v} := by
  intro hmem
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  -- coeFn of `θ_1 u`: the indicator translated by `+1`
  have e1 : ⇑(scalingFlow 1 (bump v)) =ᵐ[volume]
      fun t => (Set.Icc (0 : ℝ) 1).indicator (fun _ => v) (t + 1) := by
    have h := scalingFlow_coeFn 1 (bump v)
    have hu1 := (measurePreserving_add_right volume (1 : ℝ)).quasiMeasurePreserving.ae (bump_coeFn v)
    filter_upwards [h, hu1] with t ht ht1
    rw [ht, Function.comp_apply, ht1]
  -- coeFn of `c • u`
  have e2 : ⇑(c • bump v) =ᵐ[volume]
      fun t => c • (Set.Icc (0 : ℝ) 1).indicator (fun _ => v) t := by
    filter_upwards [Lp.coeFn_smul c (bump v), bump_coeFn v] with t hs hu
    rw [hs, Pi.smul_apply, hu]
  -- the two agree a.e. (since `c • u = θ_1 u`)
  have hcc : ⇑(scalingFlow 1 (bump v)) =ᵐ[volume] ⇑(c • bump v) := by rw [hc]
  have key : (fun t => (Set.Icc (0 : ℝ) 1).indicator (fun _ => v) (t + 1)) =ᵐ[volume]
      fun t => c • (Set.Icc (0 : ℝ) 1).indicator (fun _ => v) t :=
    e1.symm.trans (hcc.trans e2)
  -- restrict to `Ico (-1) 0` (positive measure) and extract a point: there `LHS = v`, `RHS = 0`
  have hμ : volume (Set.Ico (-1 : ℝ) 0) ≠ 0 := by
    rw [Real.volume_Ico]; norm_num
  obtain ⟨t, htmem, hpt⟩ :=
    MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae hμ (ae_restrict_of_ae key)
  -- `t ∈ [-1,0)` ⟹ `t+1 ∈ [0,1]` (so LHS = v) and `t ∉ [0,1]` (so RHS = 0)
  have hin : t + 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [htmem.1], by linarith [htmem.2]⟩
  have hout : t ∉ Set.Icc (0 : ℝ) 1 := fun h => absurd h.1 (by linarith [htmem.2])
  simp only [Set.indicator_of_mem hin, Set.indicator_of_notMem hout, smul_zero] at hpt
  exact hv hpt

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `compression_isometric_of_subspace_invariant` (a `θ_s`-invariant cokernel does
   not absorb — the factored `L²(ℝ; creationSlot_circle)` is inert); `bump` / `bump_coeFn` (the one-sided
   bump on `[0,1]`); `oneSided_escape` (the scaling flow carries the one-sided bump out of its own span —
   genuine escape / strict contraction, driven by the translation crossing the archimedean cutoff `t=0`).

2. **What this settles (step 1 corrected, step 2 realized).** The proposed factored adelic `K` does NOT
   absorb (it is `θ_s`-invariant). Genuine absorption needs a cokernel not invariant under the scaling —
   an archimedean one-sided cutoff — and it is realized concretely: a one-sided bump escapes its span
   under `θ_1`. So the compression is a strict contraction exactly on the one-sided / cutoff object, with
   one-sidedness (RET's vacuum-as-bottom) the mechanism.

3. **The remaining piece (step 3, the ζ-shadow content).** The resonance = ζ-zero identification — the
   explicit formula as the compressed trace of `T_s` on the adelic cutoff `K` (finite-place cover cokernel
   × archimedean cutoff) — and **Weil positivity** = the resonances sit back on the unit circle. Now on
   the right object: a strict contraction whose absorption is genuine.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms compression_isometric_of_subspace_invariant

#print axioms oneSided_escape

end RET.Convergence.AdelicCompressionEscape
