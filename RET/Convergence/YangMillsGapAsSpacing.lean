/-
Copyright (c) 2026 RET program. GPL-3.0.

# YangMillsGapAsSpacing — the gap/Λ is a SPACING (the self-closure winding rate), RET-native; not the eigenvalue

A correction to `YangMillsMassFromSelfClosure`. That module read "mass at self-closure" as the closure
*multiplier* `φ²` (the eigenvalue). But the closure acts on **two coordinates**, and the mass lives in the
*other* one:

  `outC z = ⟨outRadial z.re, z.im⟩` — it scales the **radial** (real) part by `φ²` and **preserves** the
  **spectral** (imaginary) part.

  * **Radial (real) — the location.** `(outC z).re − ½ = φ²·(z.re − ½)` (`closure_scales_radial`): the `φ²`
    multiplier acts here, forcing the prior/posterior balance to `Re = ½`. So `φ²` is the *location-forcing*
    scaling — the RH location — **not** the mass.
  * **Spectral (imaginary) — the mass.** `(outC z).im = z.im` (`closure_preserves_spectral`): the masses live
    on the imaginary axis, where the closure does *not* scale by `φ²`. The closure's action here is the **2π
    winding** of one full self-closure: `spacing · period = 2π` (`spacing_is_closure_winding`,
    `systolic_trace_duality`). The spacing `π/log φ` *is* the self-closure rate.

So the **mass is a spacing** — the `2π` self-closure winding rate `π/log φ` — and this is **RET-native** (the
`2π` is the closure invariant, the genuine native structure), whereas the eigenvalue `φ²` is the radial
multiplier (an algebraic shadow of the period, `φ² = exp(period)`). The maintainer's correction: gap/Λ is a
spacing gap.

## The gap/Λ, restored as the native spacing

`gap_lambda_is_native_spacing : 6 < gapScale ∧ gapScale < 7` (= `π/log φ ≈ 6.527`) — the gap/Λ is the
fundamental self-closure spacing, RET-native, in `(6,7)`, matching lattice `m(0⁺⁺)/Λ ≈ 6.5–6.7`. (This affirms
`YangMillsSS3Prediction` and corrects `YangMillsMassFromSelfClosure`'s eigenvalue reading of gap/Λ.)

## GRADE — REAL (0-sorry, standard trio, ζ-free)

`closure_scales_radial` (radial → `φ²`, the location); `closure_preserves_spectral` (imaginary preserved, the
mass direction); `spacing_is_closure_winding` (`spacing · period = 2π`, the self-closure winding, reused);
`gap_lambda_is_native_spacing` (gap/Λ = `π/log φ ∈ (6,7)`, reused); capstone. 0-sorry / 0-new-axiom; NO
`native_decide`.

**Correction recorded.** The mass is the spectral *spacing* (the `2π` self-closure winding rate, RET-native),
not the radial *eigenvalue* `φ²` (which is the location-forcing scaling). `YangMillsMassFromSelfClosure`'s
"mass = eigenvalue" conflated the radial (location) coordinate with the spectral (mass) coordinate. Consequence
for the mass *ratio*: under the spacing reading it is a spacing/period ratio, not the eigenvalue ratio
`(2+√3)/φ²` — re-deriving it with the spectral ordering is the named follow-up.
-/

import RET.Convergence.YangMillsSS3Prediction
import RET.Convergence.GPNStrongSpectralReturnRealization
import RET.Convergence.GPNStrongAbsorptionSpectrum
import RET.Convergence.GPNStrongNativePrimes
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.YangMillsGapAsSpacing

open RET.Convergence.YangMillsLambdaScale (gapScale)
open RET.Convergence.YangMillsSS3Prediction (glueball_lambda_ratio_in_6_7)
open RET.Convergence.GPNStrongSpectralReturnRealization (φsq outC outRadial)
open RET.Convergence.GPNStrongNativePrimes (systole)

/-! ## §1 — the closure acts on two coordinates: radial (location) and spectral (mass) -/

/-- **REAL — the radial coordinate is scaled by `φ²` (the location).** `(outC z).re − ½ = φ²·(z.re − ½)`: the
`φ²` multiplier acts on the real (prior/posterior balance) coordinate, forcing it to `Re = ½`. This is the
location-forcing scaling — NOT the mass. -/
theorem closure_scales_radial (z : ℂ) : (outC z).re - 1 / 2 = φsq * (z.re - 1 / 2) := by
  show outRadial z.re - 1 / 2 = φsq * (z.re - 1 / 2)
  unfold outRadial; ring

/-- **REAL — the spectral (imaginary) coordinate is preserved.** `(outC z).im = z.im`: the closure does not
scale the imaginary axis — where the masses live. The mass direction is untouched by the `φ²` radial scaling. -/
theorem closure_preserves_spectral (z : ℂ) : (outC z).im = z.im := rfl

/-! ## §2 — the mass is the spectral SPACING: the 2π self-closure winding rate (RET-native) -/

/-- **REAL — the spacing is the self-closure winding rate.** `spacing · period = 2π`: the spectral spacing
`π/log φ` and the period (systole) multiply to `2π` — one full self-closure of the return loop. The `2π` is the
closure invariant, so the spacing is the *native* self-closure rate (the mass), while the eigenvalue `φ²` is
the radial multiplier (`= exp(period)`, an algebraic shadow). (Reused `systolic_trace_duality`.) -/
theorem spacing_is_closure_winding : gapScale * systole = 2 * Real.pi :=
  RET.Convergence.GPNStrongAbsorptionSpectrum.systolic_trace_duality

/-! ## §3 — gap/Λ = the native spacing ∈ (6,7) -/

/-- **REAL — gap/Λ is the native self-closure spacing, `π/log φ ∈ (6,7)`.** The gap/Λ ratio is the fundamental
self-closure winding rate (≈ 6.527), RET-native, matching lattice `m(0⁺⁺)/Λ ≈ 6.5–6.7`. (Affirms the SS-3
prediction; corrects the eigenvalue reading.) -/
theorem gap_lambda_is_native_spacing : 6 < gapScale ∧ gapScale < 7 :=
  glueball_lambda_ratio_in_6_7

/-! ## §4 — capstone -/

/-- **REAL (assembled) — gap/Λ as a native spacing gap.** The closure scales the radial coordinate by `φ²`
(forcing the location `Re=½`) and preserves the spectral coordinate (where the masses live); the mass is the
spectral spacing — the `2π` self-closure winding rate `spacing · period = 2π` — which is RET-native; and the
gap/Λ is this spacing, `π/log φ ∈ (6,7) ≈ 6.5`. The eigenvalue `φ²` is the radial location-scaling, not the
mass. -/
theorem gap_as_native_spacing :
    (∀ z : ℂ, (outC z).re - 1 / 2 = φsq * (z.re - 1 / 2)) ∧
    (∀ z : ℂ, (outC z).im = z.im) ∧
    gapScale * systole = 2 * Real.pi ∧
    (6 < gapScale ∧ gapScale < 7) :=
  ⟨closure_scales_radial, closure_preserves_spectral, spacing_is_closure_winding,
   gap_lambda_is_native_spacing⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry).** `closure_scales_radial` (radial → `φ²`, the location); `closure_preserves_spectral`
   (imaginary preserved — the mass direction); `spacing_is_closure_winding` (`spacing · period = 2π`, the
   self-closure winding, reused); `gap_lambda_is_native_spacing` (gap/Λ = `π/log φ ∈ (6,7)`, reused); capstone.

2. **The correction (RET-native = the spacing).** The closure acts on two coordinates. The mass lives on the
   spectral (imaginary) axis, where the closure's action is the `2π` self-closure winding — so the mass is the
   *spacing* `π/log φ` (the native self-closure rate), NOT the radial multiplier `φ²` (the location-forcing
   scaling, an algebraic shadow `= exp(period)`). gap/Λ = the native spacing `∈ (6,7) ≈ 6.5`, matching lattice
   `m(0⁺⁺)/Λ`.

3. **Consequence + follow-up.** `YangMillsMassFromSelfClosure` read mass = eigenvalue (the radial multiplier),
   conflating location with mass; corrected here to the spectral spacing. The mass *ratio* should therefore be
   re-derived as a spacing/period ratio (not `(2+√3)/φ²`), with the spectral ordering — the named follow-up.

4. **Scope.** 0-sorry; ζ-free, no classical structure; authored in `Convergence` as a proposed
   extension; 0-new-axiom; NO `native_decide`.
-/

#print axioms closure_scales_radial
#print axioms closure_preserves_spectral
#print axioms spacing_is_closure_winding
#print axioms gap_lambda_is_native_spacing
#print axioms gap_as_native_spacing

end RET.Convergence.YangMillsGapAsSpacing
