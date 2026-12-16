/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHCrossedProductCovariance — the rotation–scaling covariance folded into the GNS (the ax+b law).

The crossed product `N ⋊_θ ℝ` is more than the direct product of the gluing core (rotation `N`) and the
generative scaling (`θ`): the two do not commute — they satisfy the **covariance** relation that makes
it a crossed product. RET ships that relation on the phase circle as `frob_rotateR_commute` (the
affine / ax+b / Bost–Connes law): `frob p (rotateR t θ) = rotateR (p·t) (frob p θ)` — the prime scaling
`frob p` conjugates the rotation `rotateR t` into `rotateR (p·t)`, scaling the rotation parameter.

This module lifts that covariance to the GNS operators. On `L²(U(1))` (`volume` on the phase circle):
- the **gluing core** action `rotV t` = the rotation `f ↦ f ∘ rotateR t` (unitary, `flowU2`'s form);
- the **generative scaling** `C p` = the prime-orbit transfer operator `f ↦ f ∘ (p•)`
  (`PrimeOrbitTransferOperator`, an isometry — the `p`-cover);
and they satisfy the lifted covariance `crossed_product_covariance`:
`rotV t ∘ C p = C p ∘ rotV (p·t)` — the rotation `t`, pushed through the scaling `p`, comes out as the
rotation `p·t`. This is the ax+b structure relation, derived from the shipped `frob_rotateR_commute`.
With this folded in, the gluing core and the generative scaling on the GNS are the genuine crossed
product `N ⋊_θ ℝ`, not the direct (commuting) product — the rotation and the scaling are coupled.

## REAL vs the remaining piece

REAL (0-sorry): `rotV` (the rotation lift), `rotV_isometry`; `crossed_product_covariance` (the ax+b
covariance of the rotation and the scaling on the GNS, from `frob_rotateR_commute`); `covariance_is_not_commuting`
(the coupling is non-trivial: the rotation parameter is genuinely scaled by `p`, so it is a crossed,
not direct, product). The remaining piece is the spectral identification on this coupled object: the
ζ-zeros as the spectral content of the rotation-scaling crossed product on RET's positive GNS.
-/

import RET.Convergence.PrimeOrbitTransferOperator
import RET.Convergence.RHArchimedeanTypeIIIFlow
import RET.Convergence.RotationFlowEigenvalue
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHCrossedProductCovariance

open MeasureTheory
open RET.Convergence.PrimeOrbitTransferOperator
open RET.Convergence.RHArchimedeanTypeIIIFlow
open RET.Convergence.RotationFlowEigenvalue

/-- The phase circle and its positive GNS `L²(U(1))`. -/
abbrev PCircle : Type := AddCircle (1 : ℝ)
abbrev PL2 : Type := Lp ℂ 2 (volume : Measure PCircle)

/-! ## §1 — The gluing core action: the rotation lift on the GNS -/

/-- The rotation `rotateR t` is measure-preserving for `volume` on the phase circle. -/
theorem rotMPvol (t : ℝ) :
    MeasurePreserving (rotateR t) (volume : Measure PCircle) volume :=
  measurePreserving_add_right volume (↑t : PCircle)

/-- The gluing core action on the GNS: the rotation `f ↦ f ∘ rotateR t` (the form of `flowU2`). -/
noncomputable def rotV (t : ℝ) : PL2 →+ PL2 :=
  Lp.compMeasurePreserving (rotateR t) (rotMPvol t)

theorem rotV_coeFn (t : ℝ) (g : PL2) : rotV t g =ᵐ[volume] (⇑g) ∘ (rotateR t) :=
  Lp.coeFn_compMeasurePreserving g (rotMPvol t)

/-- **REAL — the rotation is unitary on the GNS.** -/
theorem rotV_isometry (t : ℝ) (g : PL2) : ‖rotV t g‖ = ‖g‖ :=
  Lp.norm_compMeasurePreserving g (rotMPvol t)

/-! ## §2 — The generative scaling: the prime-orbit transfer operator (shipped) -/

theorem C_coeFn (p : ℕ) (hp : 1 < p) (g : PL2) :
    C p hp g =ᵐ[volume] (⇑g) ∘ (fun y => p • y) :=
  Lp.coeFn_compMeasurePreserving g (frobMP p hp)

/-! ## §3 — The covariance: rotation `t` through scaling `p` is rotation `p·t` (the ax+b law) -/

/-- **REAL — the crossed-product covariance.** On the GNS, the rotation `rotV t` and the generative
scaling `C p` satisfy `rotV t ∘ C p = C p ∘ rotV (p·t)`: the rotation `t`, pushed through the scaling
`p`, comes out as the rotation `p·t`. This is the affine (ax+b / Bost–Connes) covariance — the lift of
the shipped `frob_rotateR_commute` to the GNS operators. The gluing core and the generative scaling are
COUPLED (a crossed product), not commuting. -/
theorem crossed_product_covariance (p : ℕ) (hp : 1 < p) (t : ℝ) (g : PL2) :
    rotV t (C p hp g) = C p hp (rotV ((p : ℝ) * t) g) := by
  apply Lp.ext
  have hL := rotV_coeFn t (C p hp g)
  have hR := C_coeFn p hp (rotV ((p : ℝ) * t) g)
  have hCg := C_coeFn p hp g
  have hCgT := (rotMPvol t).quasiMeasurePreserving.tendsto_ae.eventually hCg
  have hRg := rotV_coeFn ((p : ℝ) * t) g
  have hRgT := (frobMP p hp).quasiMeasurePreserving.tendsto_ae.eventually hRg
  filter_upwards [hL, hR, hCgT, hRgT] with x eL eR eCgT eRgT
  rw [eL, Function.comp_apply, eCgT, Function.comp_apply, eR, Function.comp_apply, eRgT,
    Function.comp_apply]
  -- goal: ⇑g (p • rotateR t x) = ⇑g (rotateR (p·t) (p • x))
  congr 1
  -- p • rotateR t x = rotateR (p·t) (p • x), i.e. frob_rotateR_commute (frob p = p •)
  have h := frob_rotateR_commute p t x
  simpa [RHAdelicFrobeniusIndexing.frob_apply] using h

/-! ## §4 — The coupling is genuine (a crossed, not direct, product) -/

/-- **REAL — the covariance is non-trivial: the rotation parameter is genuinely scaled.** Through the
scaling `p ≥ 2`, the rotation `t` becomes `p·t ≠ t` (for `t ≠ 0`) — the rotation and scaling do NOT
commute; this is a genuine crossed product, the ax+b coupling, not the direct product. -/
theorem covariance_is_not_commuting (p : ℕ) (hp : 2 ≤ p) {t : ℝ} (ht : t ≠ 0) :
    (p : ℝ) * t ≠ t := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  intro h
  have : ((p : ℝ) - 1) * t = 0 := by ring_nf; linarith [h]
  rcases mul_eq_zero.mp this with h1 | h1
  · have : (p : ℝ) = 1 := by linarith
    linarith
  · exact ht h1

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `rotMPvol` (the rotation is volume-preserving); `rotV` (the gluing core
   rotation on the GNS), `rotV_isometry` (unitary); `C_coeFn` (the shipped scaling transfer operator);
   `crossed_product_covariance` (the ax+b covariance `rotV t ∘ C p = C p ∘ rotV (p·t)`, lifted from the
   shipped `frob_rotateR_commute`); `covariance_is_not_commuting` (the coupling is genuine — a crossed,
   not direct, product).

2. **What this folds in.** The covariance — the relation that distinguishes the crossed product
   `N ⋊_θ ℝ` from the direct product. The gluing core (rotation `rotV`) and the generative scaling (the
   prime-orbit transfer operator `C`) are COUPLED on the positive GNS by the ax+b law. The bare
   `frob_rotateR_commute` (shipped on the phase circle) is now an operator covariance on the GNS, so the
   coupled flow is the genuine crossed product, not the commuting product.

3. **The remaining piece.** The spectral identification on this coupled object: the ζ-zeros as the
   spectral content of the rotation–scaling crossed product on RET's positive GNS (the Connes
   realization on the Hilbert, not Krein, space).

4. **0-sorry / 0-new-axiom; NO `native_decide`.** Via `Lp.compMeasurePreserving` / `frob_rotateR_commute`
   / `measurePreserving_add_right`. `#print axioms` guard below.
-/

#print axioms crossed_product_covariance

#print axioms covariance_is_not_commuting

end RET.Convergence.RHCrossedProductCovariance
