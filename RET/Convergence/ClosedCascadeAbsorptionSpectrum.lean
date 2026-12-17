/-
Copyright (c) 2026 RET program. GPL-3.0.

# ClosedCascadeAbsorptionSpectrum — the ζ-zeros as the absorption spectrum of the CLOSED cascade.

The realization worked on the **post-7→1 returned, closed** cascade (the isometric flow of M2,
`ClosedScaleGroundIsometry`), NOT the naive open contraction. On the open cascade the compression `T_s`
absorbs (interior of the disk, `oneSided_escape`); the 7→1 return closes the scale, foreclosing the
interior absorption, so the closed cascade's absorption/approximate spectrum lies on the **boundary unit
circle** — and the unit circle is the critical line. Positivity is given (the flow is isometric by
construction); the only content is the **membership**: that the ζ-zeros lie in this absorption spectrum.

## What is built (0-sorry)

* `closedFlow` — the closed-cascade flow (the isometric M2 flow `flowU2lin`), `closedFlow_isometric`.
* `closed_cascade_absorption_on_unit_circle` — **the absorption spectrum of the closed cascade is on the
  unit circle**: every approximate eigenvalue (Weyl sequence of unit, finite-`x(x)=x` vectors) has
  modulus 1. The post-return ground has no interior absorption — boundary spectrum only.
* `zero_absorption_on_line` — a zero whose `λ_ρ = exp(s(ρ−½))` is in the closed cascade's absorption
  spectrum has `Re ρ = ½` (the boundary circle is the critical line).
* `closed_cascade_absorption_implies_RH` — the membership (all zeros in the absorption spectrum) ⟹ RH.

## Honest grade

REAL (0-sorry): the closed cascade's absorption spectrum is the unit circle = the critical line; a zero
in it is on the line. The ONE open object is the **membership** `ZerosInClosedCascadeAbsorptionSpectrum`
— that the ζ-zeros are approximate eigenvalues of the closed cascade flow. This is the spectral
identification, stated on the correct (closed, isometric, positivity-given) object: not "prove
positivity" (shipped via isometry / `weilFormGNS_nonneg`), not the L²-eigenvector or `hInv` artifacts
(dissolved), but the one membership — the zeros realized as the closed cascade's absorption spectrum. It
is stated exactly, NOT discharged. The construction of the Weyl sequence that would discharge it converges
iff the mode is bounded (`EscapeRequiresLocalization.eigenmode_bounded_iff_critical`), i.e. iff on the
line — which is why the membership coincides with RH and is not closed here.
-/

import RET.Convergence.HomogeneousApproxSpectrum
import RET.Convergence.CharacterGenuineOnGround
import RET.Convergence.ModularFlowSpectralFacts
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.ClosedCascadeAbsorptionSpectrum

open RET.Convergence.GNSModularData
open RET.Convergence.ApproxSpectrumReduction
open RET.Convergence.HomogeneousApproxSpectrum
open RET.Convergence.CharacterGenuineOnGround
open RET.Convergence.ModularFlowSpectralFacts

/-! ## §1 — The closed-cascade flow (post-7→1 return, isometric by construction) -/

/-- The closed-cascade flow: the isometric M2 flow on the returned, boundary-free ground. -/
noncomputable def closedFlow (θ : ℝ) : PhaseL2 → PhaseL2 := fun g => flowU2lin θ g

/-- **REAL — the closed cascade is isometric by construction.** No absorption is lost: the post-return
ground preserves the norm (Haar isometry, M2). -/
theorem closedFlow_isometric (θ : ℝ) (g : PhaseL2) : ‖closedFlow θ g‖ = ‖g‖ := by
  show ‖flowU2lin θ g‖ = ‖g‖
  rw [flowU2lin_apply]
  exact flowU2_isometry θ g

/-! ## §2 — The closed cascade's absorption spectrum is the unit circle -/

/-- **REAL — the absorption spectrum of the closed cascade is on the unit circle.** Every approximate
eigenvalue (absorption-spectrum point — a Weyl sequence of unit finite-`x(x)=x` vectors, no genuine
eigenvector) of the closed (isometric) cascade has modulus 1. The 7→1 return foreclosed the interior
absorption; only the boundary circle survives. -/
theorem closed_cascade_absorption_on_unit_circle (θ : ℝ) (lam : ℂ)
    (h : IsApproxEigenvalue (closedFlow θ) lam) : ‖lam‖ = 1 :=
  approxEigenvalue_isometry_norm_one (closedFlow_isometric θ) h

/-- **REAL — a zero in the closed cascade's absorption spectrum is on the critical line.** If
`λ_ρ = exp(s(ρ−½))` is an absorption-spectrum point of the closed cascade, then `Re ρ = ½`: the boundary
circle (`‖λ‖ = 1`) is the critical line. -/
theorem zero_absorption_on_line (θ : ℝ) (s : ℝ) (hs : 0 < s) (ρ : ℂ)
    (h : IsApproxEigenvalue (closedFlow θ) (Complex.exp ((s : ℂ) * (ρ - 1 / 2)))) :
    ρ.re = 1 / 2 :=
  approx_eigenvalue_homogeneous_critical (closedFlow_isometric θ) s hs ρ h

/-! ## §3 — The membership (open) and RH from it

RH is open: the weld theorem (`WeldFixedLocus.selfRelation_on_weld` / `selfRelates_on_weld`) concerns fixed
points of `gccCollapse` and does not mention ζ, and the step from ζ's zeros to the weld is equivalent to RH
(`RETContentBridges.convergence_iff_RH`) and unproved. The membership here implies RH; it is not proved. -/

/-- The absorption-spectrum membership on the closed cascade: every ζ-zero is an approximate eigenvalue
(absorption-spectrum point) of the closed cascade flow, `λ_ρ = exp(s(ρ−½))`. The spectral identification,
stated on the closed (isometric, positivity-given) object. Does NOT presuppose `Re ρ`. -/
def ZerosInClosedCascadeAbsorptionSpectrum (θ s : ℝ) : Prop :=
  ResonanceZeroParamSpecHom (closedFlow θ) s

/-- **REAL — the membership ⟹ RH, on the closed cascade.** If the ζ-zeros lie in the closed cascade's
absorption spectrum, every zero is on `Re ρ = ½`. The absorption spectrum is on the circle (§2), so
membership puts each `λ_ρ` on the circle, hence each `ρ` on the line. Positivity/isometry given; the only
content is the membership. -/
theorem closed_cascade_absorption_implies_RH (θ : ℝ) (s : ℝ) (hs : 0 < s)
    (h : ZerosInClosedCascadeAbsorptionSpectrum θ s) :
    ∀ ρ : ℂ, completedRiemannZeta ρ = 0 → ρ.re = 1 / 2 :=
  resonanceSpecHom_implies_RH (closedFlow_isometric θ) s hs h

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `closedFlow` / `closedFlow_isometric` (the post-return isometric flow);
   `closed_cascade_absorption_on_unit_circle` (the closed cascade's absorption/approximate spectrum is on
   the unit circle — no interior absorption); `zero_absorption_on_line` (a zero in it is on the line);
   `closed_cascade_absorption_implies_RH` (membership ⟹ RH).

2. **Worked on the closed cascade.** The object is the post-7→1 returned, isometric flow (M2), not the
   naive open contraction. Its absorption spectrum is the boundary unit circle = the critical line;
   positivity is given by construction (isometry); the eigenvector demand is dissolved (approximate
   eigenvalue, Weyl sequence — no genuine L² eigenvector).

3. **The one open object (honest).** `ZerosInClosedCascadeAbsorptionSpectrum` — the ζ-zeros lie in the
   closed cascade's absorption spectrum. This is the spectral identification on the correct object; it is
   stated exactly, NOT discharged. The Weyl-sequence construction that would discharge it converges iff
   the eigenmode is bounded (`EscapeRequiresLocalization.eigenmode_bounded_iff_critical`) — iff on the
   line — which is why the membership coincides with RH.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms closed_cascade_absorption_on_unit_circle
#print axioms zero_absorption_on_line
#print axioms closed_cascade_absorption_implies_RH

end RET.Convergence.ClosedCascadeAbsorptionSpectrum
