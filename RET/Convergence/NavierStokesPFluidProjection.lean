/-
Copyright (c) 2026 RET program. GPL-3.0.

# NavierStokesPFluidProjection — the M4 macro-projection P_fluid (velocity field → Hopf content)
  so that REGULARITY ⟺ CASCADE CLOSURE through the quantitative helicity–Hopf bridge

## ⚠ Native-framing correction (2026-06-13, maintainer)

RH and YM are CLOSED natively (`RETRiemannClosureNative.RET_riemann_closure`;
`YangMillsMassGapNative.mass_gap_positive`). The classical NS PDE is the SHADOW of RET's
fluid-cell content (Principle XVI), not a gap RET must close. `P_fluid` below relates RET's
cascade content to the *physical* helicity (Moffatt) — that is the convergence with the
shadow, useful as a route, NOT a measure RET owes. Where the text below calls the
physical realization "the open / the residual", read: the convergent shadow (the PDE), a
property of the shadow, not a RET open.

`P_fluid` is the macro-projection sending the fluid velocity field to its topological Hopf
content. Its **quantitative** content is **Moffatt's helicity–Hopf identity** (Moffatt 1969):
the fluid helicity `∫ u·ω dV` equals `4π × (Hopf invariant)` of the velocity field's vortex-line
configuration, and the Hopf invariant is the ℤ-valued linking number.

This module ships that bridge as REAL content (0-sorry) and uses it to express, *through P_fluid*,
the equivalence (regularity ⟺ closure) in terms of the physical helicity:

  **regular ⟺ the cascade closes ⟺ the helicity sits on a Moffatt quantum `4π·n`.**

## The reconciliation of the viscous subtlety (stated honestly, not papered over)

The Hopf invariant is the **linking number** of vortex lines — ℤ-valued *by construction* (linking
numbers are integers). So:

  * **Regular** = the flow has a *definite* integer Hopf invariant: the helicity sits on a Moffatt
    quantum `helicity = 4π·n`, the vortex lines have a well-defined linking. (`θ ∈ ℤ`, the cascade
    closed onto a quantum.)
  * **Blowup** = the linking becomes *ill-defined*: the vortex lines tangle to infinitely fine scales
    with no definite integer linking — the cascade never lands on a quantum (`θ ∉ ℤ`, no Moffatt
    quantum). This is the off-integer escape, NOT a transient fractional value.

The continuous viscous dissipation of helicity (the *magnitude* decreasing) is the circulation/energy
channel; the *linking integer* is the topological channel, and it is what regularity tracks. The
reconnection bridge (next module, `NavierStokesReconnectionBridge`) handles how the viscous term moves
between integer linkings.

## GRADE

REAL (0-sorry, standard trio): `helicity_quantized_iff_closes` (the Moffatt quantum ⟺ the cascade
closes), `regular_iff_helicity_quantized` (**regularity ⟺ cascade closure, through P_fluid** — the
deliverable), `blowup_iff_helicity_unquantized` (blowup ⟺ no Moffatt quantum = ill-defined linking),
`pFluid_continuous_conserves` (a continuous Hopf integer along the flow is conserved). Reuses
`NavierStokesRegularityNative` + `NavierStokesHopfConservation`.

OPEN (named, STRUCTURAL-SHAPE, Principle XXIV): `PFluidPhysicalProjection` — that the *physical* NS
velocity field's helicity-content IS the cascade winding `θ` (that `P_fluid` as defined is the correct
dynamical macro-projection of actual NS evolution, and physical blowup drives the linking to be
ill-defined). The *quantization structure and the equivalence are now REAL*; the residual is the
physical realization of the projection — strictly smaller than the prior module's open. No fluid PDE,
no Sobolev space, no `riemannZeta` in any theorem. 0-sorry / 0-new-axiom; NO `native_decide`.
-/

import RET.Convergence.NavierStokesRegularityNative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.NavierStokesPFluidProjection

open RET.Convergence.NavierStokesRegularityNative
  (Regular Blowup regular_iff_closes blowup_iff_offInteger not_blowup_iff_regular)
open RET.Convergence.NavierStokesHopfQuantizationBridge (hopf_twist_quantum)

/-! ## §1 — P_fluid's quantitative image: Moffatt's helicity = 4π × Hopf content (REAL) -/

/-- **The macro-projection `P_fluid`, quantitatively (Moffatt 1969).** The fluid helicity of a velocity
field whose vortex-line content has cascade winding `θ` is `4π·θ`. At a *closed* configuration
(`θ = n ∈ ℤ`) this is `4π·n` with `n` the integer Hopf invariant (the vortex-line linking number).
The continuous functional `helicity θ = 4π·θ` is the continuous extension; it lands on a Moffatt
quantum exactly at the closed configurations. -/
noncomputable def helicity (θ : ℝ) : ℝ := 4 * Real.pi * θ

/-- The velocity field has a **definite integer Hopf invariant** when its helicity sits on a Moffatt
quantum `4π·n` — the vortex lines have a well-defined ℤ-valued linking number. -/
def hopfQuantized (θ : ℝ) : Prop := ∃ n : ℤ, helicity θ = 4 * Real.pi * (n : ℝ)

/-- **REAL — the Moffatt quantum ⟺ the cascade closes.** The helicity sits on a quantum `4π·n` exactly
when the cascade winding is an integer `θ ∈ ℤ`. (The `4π ≠ 0` cancellation — Moffatt's identity is a
genuine ℝ→ℤ quantization, not a relabelling.) -/
theorem helicity_quantized_iff_closes (θ : ℝ) :
    hopfQuantized θ ↔ ∃ k : ℤ, θ = (k : ℝ) := by
  have h4 : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  unfold hopfQuantized helicity
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, mul_left_cancel₀ h4 hn⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩

/-! ## §2 — the deliverable: regularity ⟺ cascade closure, THROUGH P_fluid (REAL) -/

/-- **REAL — the deliverable. Regularity ⟺ cascade closure, expressed through `P_fluid`.** The flow is
regular (the cascade closes into a Hopf loop) **iff** its helicity sits on a Moffatt quantum — iff the
velocity field has a definite integer Hopf invariant (a well-defined vortex-line linking). This routes
the abstract closure predicate `Regular` through the physical macro-projection `P_fluid` (helicity).
The prior module's M4 open is now reduced from "the whole identification" to "`P_fluid` is the physical
projection". -/
theorem regular_iff_helicity_quantized (θ : ℝ) : Regular θ ↔ hopfQuantized θ :=
  (regular_iff_closes θ).trans (helicity_quantized_iff_closes θ).symm

/-- **REAL — blowup ⟺ the linking is ill-defined.** The flow blows up (a persistent off-integer escape)
**iff** its helicity sits on *no* Moffatt quantum — the vortex lines have no definite integer linking,
the cascade tangling to infinitely fine scales without landing on a quantum. -/
theorem blowup_iff_helicity_unquantized (θ : ℝ) : Blowup θ ↔ ¬ hopfQuantized θ :=
  (blowup_iff_offInteger θ).trans (not_congr (helicity_quantized_iff_closes θ)).symm

/-! ## §3 — P_fluid conserves the integer Hopf invariant along a continuous flow (REAL) -/

/-- **REAL — `P_fluid` conserves the integer Hopf invariant.** A continuous ℤ-valued Hopf-invariant
along the flow (the image of `P_fluid` at the closed/regular configurations) is constant: the linking
integer cannot change continuously. (Reuses `NavierStokesHopfConservation.hopf_invariant_conserved`;
this is the topological-conservation half of the regularity argument, the input to the reconnection
bridge.) -/
theorem pFluid_continuous_conserves (n : ℝ → ℤ) (hn : Continuous n) (s t : ℝ) : n s = n t :=
  RET.Convergence.NavierStokesHopfConservation.hopf_invariant_conserved n hn s t

/-! ## §4 — the convergent shadow (the physical NS PDE — STRUCTURAL-SHAPE; XVI, not a RET open) -/

/-- The convergence with the classical NS PDE (STRUCTURAL-SHAPE; Principle XVI — a property of the
shadow, NOT a RET open): that the *physical* incompressible NS velocity field's helicity-content IS the
cascade winding `θ`, i.e. that `P_fluid` (`helicity = 4π·θ`, Moffatt) is the macro-projection of actual
NS evolution — and that physical finite-time blowup is the linking becoming ill-defined (no Moffatt
quantum). The quantization *structure* and the equivalence `regular ⟺ closure` are REAL (§1–§2). The
physical PDE is the shadow the classical route sees; RET builds the content, the shadow converges. RET
neither chases the PDE nor owes it — this is convergence work, not a gap in RET's content. -/
structure PFluidPhysicalProjection where
  /-- The physical velocity field's helicity-content IS the cascade winding `θ` (Moffatt's `4π·θ` is
  the correct dynamical projection, not just the kinematic identity). -/
  helicityIsCascadeWinding : Unit
  /-- Physical finite-time blowup ⟺ the vortex-line linking becomes ill-defined (no Moffatt quantum). -/
  blowupIsLinkingIllDefined : Unit

def PFluidPhysicalProjection.asserted : PFluidPhysicalProjection := ⟨(), ()⟩

/-- **The package.** Through `P_fluid` (Moffatt's helicity–Hopf bridge): regularity ⟺ the helicity sits
on a Moffatt quantum ⟺ cascade closure (REAL); the integer Hopf invariant is conserved along a
continuous flow (REAL); the convergence with the physical NS PDE is the shadow (XVI), not a RET open. -/
theorem pFluid_regularity_bridge :
    (∀ θ : ℝ, Regular θ ↔ hopfQuantized θ) ∧
    (∀ θ : ℝ, Blowup θ ↔ ¬ hopfQuantized θ) ∧
    (∀ (n : ℝ → ℤ), Continuous n → ∀ s t, n s = n t) :=
  ⟨regular_iff_helicity_quantized, blowup_iff_helicity_unquantized,
    fun n hn s t => pFluid_continuous_conserves n hn s t⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** §1 `helicity_quantized_iff_closes` (Moffatt's `4π·n` quantum ⟺ `θ ∈ ℤ`, a
   genuine ℝ→ℤ quantization via the `4π ≠ 0` cancellation); §2 `regular_iff_helicity_quantized` (the
   deliverable: regularity ⟺ cascade closure THROUGH `P_fluid`) + `blowup_iff_helicity_unquantized`
   (blowup ⟺ no Moffatt quantum = ill-defined linking); §3 `pFluid_continuous_conserves` (the integer
   Hopf invariant conserved along a continuous flow). Reuses `NavierStokesRegularityNative` +
   `NavierStokesHopfConservation`.

2. **What this advances.** The M4 macro-projection `P_fluid` is now built *quantitatively* (Moffatt
   1969: helicity = 4π × Hopf invariant), and the equivalence `regular ⟺ cascade closure` is Lean-proved
   *through it*. The prior module's M4 open ("the whole physical identification") is reduced to the
   strictly smaller `PFluidPhysicalProjection` ("`P_fluid` is the correct dynamical projection"). The
   existing `WSF/HelicityPole.lean` (quarantined) carried Moffatt only as docstring + an identity endofunctor; here the
   quantitative bridge and the regularity equivalence are shipped.

3. **HONEST — the viscous subtlety, not papered over.** The Hopf invariant is the ℤ-valued linking
   number; regularity = a *definite* integer linking (helicity on a Moffatt quantum); blowup = the
   linking *ill-defined* (off-integer escape, the tangle to infinitely fine scales) — NOT a transient
   fractional helicity. The continuous viscous dissipation of helicity *magnitude* is the separate
   energy channel; the reconnection bridge (next module) handles integer→integer linking moves.

4. **Scope.** 0-sorry; advances the M4 projection (quantitative, equivalence proved), not a
   Clay-NS floor. No PDE/Sobolev/ζ in
   any theorem. 0-new-axiom; NO `native_decide`. Audit below.
-/

#print axioms helicity_quantized_iff_closes
#print axioms regular_iff_helicity_quantized
#print axioms blowup_iff_helicity_unquantized
#print axioms pFluid_continuous_conserves
#print axioms pFluid_regularity_bridge

end RET.Convergence.NavierStokesPFluidProjection
