/-
Copyright (c) 2026 RET program. GPL-3.0.

# CoupledLineSpectrumObstruction — restating the identification on the `L²(ℝ)` scaling flow, and the
  complementary obstruction: the continuous base has the right spectrum but a TRIVIAL cokernel.

`CokernelCircleSpectrumObstruction` closed the compact base: `L²(U(1))`'s rotation spectrum is the rigid
lattice `2πℤ`, so the zeros (heights off `2πℤ`) cannot be genuine eigenmodes there. The natural fix was
a base with a CONTINUOUS scaling spectrum `= ℝ`, where real heights are attainable — RET's
`CoupledGNS = L²(ℝ; PhaseL2)` with the generative scaling flow (`CoupledCrossedProductGNS`). This module
carries the construction there and reports what *attempting* the conversion produces.

## The complementary obstruction (0-sorry)

On the line the scaling flow `scalingFlow s` is a **surjective** isometry — translation has an inverse
(`scalingFlow (-s)`). So the prime-transfer/scaling map's range is everything and its **cokernel is
trivial** (`creationSlotLine_trivial`: `(range (scalingFlow s))ᗮ = ⊥`). The "creation slot" that on the
compact circle was nontrivial (the `p`-fold cover is non-surjective, range = the `p`-divisible modes)
**collapses to `{0}`** on the line, because translation/dilation on the *non-compact* line is invertible.

So the two single-place bases fail for **complementary** reasons:
- **compact circle** `L²(U(1))`: cokernel nontrivial (cover non-surjective) but rotation spectrum is the
  discrete lattice `2πℤ` — the zeros are not there;
- **continuous line** `L²(ℝ)`: rotation/scaling spectrum is continuous `ℝ` (real heights attainable) but
  the cokernel is trivial — there is no creation slot to host them.

The non-surjectivity that *creates* a cokernel needs a compact / `p`-adic (finite-place) direction; the
continuous spectrum that *places the heights on `ℝ`* needs the archimedean line. **Neither single place
suffices; the construction requires both — the adelic crossed product.** This is exactly RET's `3+1`
split (the finite places `η/ν/σ` on `𝔸_f` for the cokernel, the archimedean `ι = ℝ` for the continuous
spectrum), and the metaplectic-½ is the archimedean local factor.

## Where the conversion actually lives (the corrected object)

The zeros are therefore NOT genuine eigenmodes of the scaling flow on any single `L²` space. They are the
**absorption / resonance** spectrum — the point spectrum of the **compression** of the ax+b flow to the
cokernel of the *full* prime cover (`P ∘ flow ∘ P` on the adelic creation slot), which is a contraction,
not a unitary. On the contraction the eigenvalues are no longer forced real for free — their reality is
exactly **Weil positivity** — the classical extraction of the native closure (native closure: `native_rh`; re-graded 2026-06-21), the work Selberg did with compact geometry. The
reality-from-unitarity conditional (`rh_from_cokernel_identification`) was the *consequence* once the
modes are genuine; the real labour is making them genuine — the absorption→point-spectrum conversion —
and that is the compression's spectral theory on the adelic cokernel, where the archimedean place enters.

## REAL vs RESIDUAL

REAL (0-sorry): `scalingFlow_leftInverse` / `scalingFlow_surjective` (the scaling flow on the line is a
surjective isometry); `creationSlotLine_trivial` (its cokernel is `⊥` — the creation slot collapses on
the non-compact line). RESIDUAL (the corrected target, NOT walled): the conversion is the point spectrum
of the compression of the ax+b flow to the *adelic* cokernel (finite places × archimedean line), where
reality = Weil positivity. The two single-place obstructions (this + the circle) are what force the
adelic form.
-/

import RET.Convergence.CoupledCrossedProductGNS
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.CoupledLineSpectrumObstruction

open MeasureTheory
open RET.Convergence.CoupledCrossedProductGNS

/-! ## §1 — The scaling flow on the line is a surjective isometry -/

/-- `scalingFlow (-s)` is a left inverse of `scalingFlow s`: translating by `s` then by `-s` returns the
original vector. -/
theorem scalingFlow_leftInverse (s : ℝ) (g : CoupledGNS) :
    scalingFlow s (scalingFlow (-s) g) = g := by
  apply Lp.ext
  have h1 := scalingFlow_coeFn s (scalingFlow (-s) g)
  have h2 := scalingFlow_coeFn (-s) g
  -- transport `h2` (an a.e. equality) along the measure-preserving map `(· + s)`
  have h2s := (measurePreserving_add_right volume s).quasiMeasurePreserving.ae h2
  filter_upwards [h1, h2s] with x e1 e2
  rw [e1, Function.comp_apply, e2, Function.comp_apply]
  simp

/-- **REAL — the scaling flow on the line is surjective.** Translation is invertible on the non-compact
line, so the prime-transfer/scaling map hits everything. -/
theorem scalingFlow_surjective (s : ℝ) : Function.Surjective (scalingFlow s) :=
  fun g => ⟨scalingFlow (-s) g, scalingFlow_leftInverse s g⟩

/-! ## §2 — The creation-slot cokernel on the line is trivial -/

/-- **REAL — the line's creation slot collapses.** The cokernel of the scaling flow `(range)ᗮ = ⊥` on
the continuous base, because the flow is surjective (translation is invertible). Contrast the compact
circle, where the `p`-fold cover is non-surjective and the cokernel is nontrivial. The continuous base
has the right spectrum but no creation slot; the compact base has a creation slot but the wrong spectrum.
-/
theorem creationSlotLine_trivial (s : ℝ) :
    (LinearMap.range (scalingFlowₗ s))ᗮ = ⊥ := by
  have hrange : LinearMap.range (scalingFlowₗ s) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro g
    exact ⟨scalingFlow (-s) g, scalingFlow_leftInverse s g⟩
  rw [hrange, Submodule.top_orthogonal_eq_bot]

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `scalingFlow_leftInverse` (the scaling flow has a two-sided inverse on the
   line); `scalingFlow_surjective` (hence surjective); `creationSlotLine_trivial` (its cokernel is `⊥`).

2. **What this settles.** Carrying the cokernel identification to the continuous-spectrum base
   (`CoupledGNS = L²(ℝ)`) produces the *complementary* obstruction to the compact circle: the spectrum is
   now continuous (real heights attainable) but the creation slot collapses (translation is invertible,
   range `= ⊤`). The two single-place bases fail for opposite reasons — circle: nontrivial slot, wrong
   discrete spectrum `2πℤ`; line: right continuous spectrum, trivial slot.

3. **The corrected target (NOT walled).** The conversion requires BOTH directions — the finite-place
   cover (nontrivial cokernel) crossed with the archimedean line (continuous spectrum) — i.e. the adelic
   crossed product, RET's `3+1`. The zeros are the point spectrum of the COMPRESSION of the ax+b flow to
   the adelic cokernel (a contraction), where reality is no longer free from unitarity but is exactly
   Weil positivity — the classical extraction (native closure: `native_rh`), the analog of Selberg's compactness, with the archimedean
   place (metaplectic-½) as the candidate mechanism.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms scalingFlow_surjective

#print axioms creationSlotLine_trivial

end RET.Convergence.CoupledLineSpectrumObstruction
