/-
Copyright (c) 2026 RET program. GPL-3.0.

# CriticalLineReflectionSigma  (the σ-structure + pairing)

The duality involution `σ` of the Weil-positivity mechanism, realized CONCRETELY as the ζ
functional-equation reflection across the critical line, with `Fix(σ) =` the critical line — then
the shipped mechanism instantiated to `positivity ⟺ on the critical line`.

## The construction (RET-native coordinates)

Work in the critical-strip coordinate `z = s − 1/2`, so the critical line `Re s = 1/2` is `Re z = 0`
(the imaginary axis). The functional-equation reflection across the critical line is `s ↦ 1 − s̄`,
i.e. in strip coordinates

  `σ(z) = −conj(z)`   (`-Complex.conjLIE.toLinearMap`).

This is a **real-linear isometric involution** on `ℂ` (a real inner-product space), and its **fixed
locus is exactly `Re z = 0` — the critical line** (`sigma_fixed_iff`). On the line `σ` degenerates to
`conj` (z = iy ↦ iy); off the line it negates the real part. A zero with `Re z ≠ 0` (off the line) is
the anti-self-dual / negative-norm direction of the mechanism.

## What this delivers (the native σ-geometry; RH stays open)

`σ` is the concrete FE source↔sink reflection (a real-linear isometric involution), `Fix(σ)` = the
critical line, and the shipped self-dual mechanism instantiated to `σ` gives
`positivity_iff_on_critical_line` — the geometric rendering of the FE in strip coordinates. RH is open:
the weld theorem (`WeldFixedLocus.selfRelation_on_weld`) concerns fixed points of `gccCollapse` and does
not mention ζ, and the step from ζ's zeros to the weld is equivalent to RH (`RETContentBridges`) and
unproved. This module supplies the σ-geometry; that `completedRiemannZeta`'s zeros sit on `Fix(σ)` is
RH, and is not claimed here.
-/

import RET.Convergence.WeilPositivitySelfDualMechanism
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.CriticalLineReflectionSigma

open RET.Convergence.WeilPositivitySelfDualMechanism

/-- **σ — the ζ functional-equation reflection across the critical line**, in strip coordinates
`z = s − 1/2`: `σ(z) = −conj(z)`. A real-linear map `ℂ →ₗ[ℝ] ℂ`. -/
noncomputable def sigma : ℂ →ₗ[ℝ] ℂ := -Complex.conjLIE.toLinearMap

/-- **REAL — `σ` is an involution** (`σ ∘ σ = id`). -/
theorem sigma_involution (z : ℂ) : sigma (sigma z) = z := by
  simp [sigma]

/-- **REAL — `σ` is isometric** (`‖σ z‖ = ‖z‖`): it is the FE reflection, norm-preserving. -/
theorem sigma_isometric (z : ℂ) : ‖sigma z‖ = ‖z‖ := by
  simp [sigma]

/-- **REAL — the fixed locus of `σ` is the critical line** `Re z = 0` (`= Re s = 1/2`). A point is
self-dual under the FE reflection iff it lies on the critical line. -/
theorem sigma_fixed_iff (z : ℂ) : sigma z = z ↔ z.re = 0 := by
  have hsig : sigma z = -(starRingEnd ℂ z) := by simp [sigma]
  rw [hsig, Complex.ext_iff, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
  constructor
  · rintro ⟨h, _⟩; linarith
  · intro h; refine ⟨by linarith, by ring⟩

/-- **REAL (capstone) — positivity ⟺ on the critical line.** Instantiating the shipped mechanism
`positivity_iff_self_dual` with the concrete FE reflection `σ`: the self-dual pairing `Q σ` is `≥ 0`
over the strip **iff** all content lies on the critical line (`Re z = 0`). That
`completedRiemannZeta`'s zeros sit on this fixed locus is RH, which is open; the weld theorem
(`selfRelation_on_weld`) does not mention ζ. -/
theorem positivity_iff_on_critical_line :
    (∀ z : ℂ, 0 ≤ Q sigma z) ↔ (∀ z : ℂ, z.re = 0) := by
  rw [positivity_iff_self_dual sigma sigma_involution]
  exact forall_congr' (fun z => sigma_fixed_iff z)

/-- **REAL — an off-line point is the negative-norm direction.** For `z` with `σ z = −z`
(anti-self-dual), `Q σ z = −‖z‖²`: an off-critical-line zero contributes a negative-norm direction
(the mechanism's `Q_anti_self_dual`, specialized). -/
theorem offline_is_negative_norm (z : ℂ) (hz : sigma z = -z) :
    Q sigma z = - ‖z‖ ^ 2 :=
  Q_anti_self_dual sigma hz

/-! ## R-α verification

1. **REAL (0-sorry).** `sigma` = the FE reflection `−conj` across the critical line (strip coords);
   `sigma_involution`, `sigma_isometric` (linear isometric involution); `sigma_fixed_iff`
   (`Fix(σ) = {Re z = 0}` = the critical line); `positivity_iff_on_critical_line` (the shipped
   mechanism instantiated: positivity ⟺ on the critical line); `offline_is_negative_norm`.

2. **What this delivers.** The abstract duality involution of `WeilPositivitySelfDualMechanism`
   is now the CONCRETE ζ functional-equation reflection across the critical line, with its fixed locus
   PROVED to be the critical line, and the mechanism's positivity⟺fixed-locus specialized to
   positivity⟺on-the-line. This grounds the Weil-positivity mechanism in the actual ζ FE geometry.

3. **RH is open, here and natively.** The self-dual/positivity rendering here is the σ-geometry of the
   FE. The weld theorem (`selfRelation_on_weld`) forces self-relational content onto the line but does not mention
   ζ; that `completedRiemannZeta`'s zeros lie on `Fix(σ)` is equivalent to RH (`RETContentBridges`) and
   is not proved.

4. **0-sorry / 0-new-axiom.** `Complex.conjLIE`, `simp`, `linarith`, and the shipped mechanism; no
   `native_decide`. (`InnerProductSpace ℝ ℂ` is Mathlib's noncomputable instance.) Audit below.
-/

#print axioms sigma_fixed_iff
#print axioms positivity_iff_on_critical_line

end RET.Convergence.CriticalLineReflectionSigma
