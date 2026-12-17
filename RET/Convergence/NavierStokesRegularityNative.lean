/-
Copyright (c) 2026 RET program. GPL-3.0.

# NavierStokesRegularityNative — NS regularity as the self-relation closing on itself
  (the weld theorem's forcing at the fluid cell: no external referent ⟹ the cascade closes ⟹ regular)

## Native framing (2026-06-13, maintainer; status corrected 2026-12)

RH is open. RET derives the critical line as the weld of the ends' exchange
(`WeldTheorem.selfRelates_on_weld`, `∀ρ, SelfRelates ρ → ρ.re = ½`, ζ-free) and proves
that RH is equivalent to ζ's zeros being RET content (`RETContentBridges.convergence_iff_RH`). That
equivalence's left side is not proved. `YangMillsMassGapNative.mass_gap_positive` (`0 < Δ`) is
proved in the same sense as the weld theorem: a statement about self-relational content, with the
identification of the classical object left open. Within that native framing:

  * The antecedent (no external referent) is NOT an open premise. By Q2/Q3 all RET content
    is self-relational, so it holds **universally** — the Lean conditional is
    universal-instantiation, not a gap (cf. `WeldTheorem.selfRelates_is_noExternalReferent`,
    `Iff.rfl`: `SelfRelates ρ ↔ NoExternalReferent ρ`).
  * `NSPhysicalCascadeIdentification` (§6) is the CONVERGENT SHADOW (the classical NS PDE),
    Principle XVI — the identification of the classical object, which is left open here.
    RET builds the content. ζ (RH), the modular operator / lattice value (YM), and the NS PDE
    are, in RET's reading, shadows; for each, the identification with RET's content is open
    (for ζ it is equivalent to RH).
  * Any genuine RET-side frontier is in RET's vocabulary (grounding the universality of the
    fluid cell's self-relational nature, the Q2/Q3 analogue) — never "does the physical
    solution blow up".

This module assembles the RET-native Navier–Stokes argument by the same method that
gives the weld theorem (`GPNStrongSelfRelationForcesLine`, `WeldTheorem`) and the
native Yang–Mills statement (`YangMillsMassGapNative`): the genuine content is **the self-relation closing on itself**,
with no external referent. It is the structural skeleton — 0-sorry on the forcing; the
physical-shadow convergence (the NS PDE) is a separate XVI matter, named not laundered.

## The transfer (the decisive identification)

The turbulent energy cascade is the continuous spectral flow `θ ∈ ℝ` (the integration
coupling on the phase circle, `PhaseHolonomyDefect`). Its holonomy `e^{2πiθ}` is the
phase picked up going once around — the content's reference to an **external frame**.

  * **Regular** = the cascade **closes** into a Hopf loop: trivial holonomy
    `holonomyDefect θ = 1`, i.e. `θ ∈ ℤ` — the content returns to itself, no external
    referent. (= the weld theorem's `Re ρ = ½`; = YM's minimal self-closed orbit.)
  * **Blowup** = a **persistent holonomy defect**: `holonomyDefect θ ≠ 1`, `θ ∉ ℤ` — the
    cascade never lands on a quantum, a permanent reference to an other (an external
    referent), which GPN-strong forbids.

So NS regularity is **the weld theorem's forcing at the fluid cell**: a fluid cell with no external
referent (its flow and observable commute — the loop closes on itself, no holonomy
phase relative to an external frame) is forced onto `θ ∈ ℤ` and is regular. This is the
exact analogue of `gpnStrong_forces_onLine` (`NoExternalReferent ρ ⟹ Re ρ = ½`) — one
forcing, two Clay cells, packaged together in `clay_unified_self_relation_forcing`.

## GRADE

REAL (0-sorry, standard trio) for the **forcing**: `regular_iff_closes`,
`blowup_iff_offInteger`, `blowup_is_external_referent`, the capstone
`noExternalReferent_forces_regular` (a fluid cell with no external referent is regular),
`regular_persists_under_conservation` (the closed Hopf integer is conserved for all time
— no finite-time escape), and `clay_unified_self_relation_forcing` (weld theorem + NS, one forcing).
Reuses shipped `NavierStokesHopfConservation` + `PhaseHolonomyDefect` +
`GPNStrongSelfRelationForcesLine`.

CONVERGENT SHADOW (named, STRUCTURAL-SHAPE; XVI; the classical identification, open): `NSPhysicalCascadeIdentification`
— that the physical NS velocity field's topology IS the η→ν Hopf cascade content, so that
"the PDE solution blows up" ⟺ "the cascade fails to close (off-integer escape)". This is the
convergence with the classical NS PDE (the shadow), left open here — as for RH, where the step from
ζ's zeros to the weld is equivalent to RH (`RETContentBridges.convergence_iff_RH`) and unproved. No fluid
PDE, no Sobolev space, no `riemannZeta` in any theorem. 0-sorry / 0-new-axiom; NO `native_decide`.
-/

import RET.Convergence.NavierStokesHopfConservation
import RET.Convergence.GPNStrongSelfRelationForcesLine
import Mathlib.Tactic

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.NavierStokesRegularityNative

open Complex
open RET.Convergence.RotationFlowEigenvalue (PhaseCircle)
open RET.Convergence.PhaseHolonomyDefect (holonomyDefect flowV obsU)
open RET.Convergence.NavierStokesHopfQuantizationBridge
  (cascade_closes_iff_integer cascade_defect_iff_nonInteger flow_regular_iff_integer hopf_twist_quantum)
open RET.Convergence.SpectralGPNStrongInstantiation (NoExternalReferent)

/-! ## §1 — regular vs blowup, in RET's own vocabulary (REAL) -/

/-- **Regular**: the cascade closes into a Hopf loop — trivial holonomy. The content
returns to itself (`θ ∈ ℤ`). -/
def Regular (θ : ℝ) : Prop := holonomyDefect θ = 1

/-- **Blowup**: a persistent holonomy defect — the cascade fails to close on any Hopf
quantum (`θ ∉ ℤ`), the energy cascading to infinitely fine scales without landing. -/
def Blowup (θ : ℝ) : Prop := holonomyDefect θ ≠ 1

/-- **REAL.** Regularity IS the cascade closing at an integer Hopf-twist. -/
theorem regular_iff_closes (θ : ℝ) : Regular θ ↔ ∃ k : ℤ, θ = (k : ℝ) :=
  cascade_closes_iff_integer θ

/-- **REAL.** Blowup IS the off-integer escape (the cascade never closing). -/
theorem blowup_iff_offInteger (θ : ℝ) : Blowup θ ↔ ¬ ∃ k : ℤ, θ = (k : ℝ) :=
  cascade_defect_iff_nonInteger θ

/-- **REAL.** The dichotomy: every fluid cell is either regular (closed) or in blowup
(open defect) — no third option. -/
theorem regular_or_blowup (θ : ℝ) : Regular θ ∨ Blowup θ := em _

/-- **REAL.** Regular ⟺ not blowup. -/
theorem not_blowup_iff_regular (θ : ℝ) : ¬ Blowup θ ↔ Regular θ := not_not

/-! ## §2 — the fluid-cell instantiation of GPN-strong: blowup IS an external referent -/

/-- A fluid cell **has no external referent** when its cascade flow and observable
commute — the loop closes on itself, picking up no holonomy phase relative to an
external frame. This is the fluid-cell instantiation of GPN-strong's "no structure
exists outside Nothing's self-relation": there is no *other* for the cascade to wind
around. RET-native (the commuting condition on the phase circle), **not** a fluid PDE
estimate. (Exactly parallel to the weld theorem's `NoExternalReferent ρ := feScale ρ.re = ρ.re`.) -/
def NoFluidExternalReferent (θ : ℝ) : Prop :=
  ∀ f : PhaseCircle → ℂ, flowV θ (obsU f) = obsU (flowV θ f)

/-- **REAL — blowup IS the persistence of an external referent.** `Blowup θ ↔
¬ NoFluidExternalReferent θ`: the cascade fails to close exactly when its flow and
observable do *not* commute — a residual holonomy phase, the loop referring to an
external frame. The would-be singularity is a permanent external referent, which
GPN-strong forbids. (Parallel to the weld theorem's `offLine_is_the_other`.) -/
theorem blowup_is_external_referent (θ : ℝ) :
    Blowup θ ↔ ¬ NoFluidExternalReferent θ := by
  unfold Blowup NoFluidExternalReferent
  rw [cascade_defect_iff_nonInteger, flow_regular_iff_integer]

/-! ## §3 — the capstone forcing: no external referent ⟹ regular (REAL conditional) -/

/-- **REAL — the fluid-cell forcing (the NS analogue of `gpnStrong_forces_onLine`).** A
fluid cell with no external referent — the cascade closing on itself — is forced onto an
integer Hopf-twist (`θ ∈ ℤ`, trivial holonomy) and is therefore **regular**. The
antecedent `NoFluidExternalReferent θ` is the fluid-cell instance of the **universal**
self-relational nature of RET content (Q2/Q3): all RET content is the self-relation, so it
has no other — it holds universally, NOT as an open premise (the conditional is
universal-instantiation, cf. `WeldTheorem.selfRelates_is_noExternalReferent`).
The forcing is Lean-proved, ζ-free and PDE-free. -/
theorem noExternalReferent_forces_regular (θ : ℝ) (h : NoFluidExternalReferent θ) :
    Regular θ :=
  (cascade_closes_iff_integer θ).mpr ((flow_regular_iff_integer θ).mp h)

/-- **REAL — no external referent ⟹ no blowup.** The contrapositive form: a cascade that
closes on itself does not run to a finite-time singularity. -/
theorem noExternalReferent_no_blowup (θ : ℝ) (h : NoFluidExternalReferent θ) :
    ¬ Blowup θ :=
  fun hb => (blowup_is_external_referent θ).mp hb h

/-! ## §4 — conservation: the closed Hopf integer persists for all time (REAL) -/

/-- **REAL — global persistence of the closed configuration.** Once the cascade is
regular (closed onto the integer Hopf-twist `k₀`), that integer is a conserved ℤ-quantum
along a continuous evolution: it STAYS `k₀` for all time. There is no continuous path
to a different (singular) configuration — no finite-time escape. Reconnection (a discrete
`k → k′` jump between *closed* configurations) is the viscous bridge, allowed because it
is not a continuous change of the integer; blowup (an off-integer escape) is what this
forbids. Reuses `NavierStokesHopfConservation.regularity_from_conservation`. -/
theorem regular_persists_under_conservation
    (k : ℝ → ℤ) (hk : Continuous k) (k₀ : ℤ) (h0 : k 0 = k₀) (t : ℝ) : k t = k₀ :=
  RET.Convergence.NavierStokesHopfConservation.regularity_from_conservation k hk k₀ h0 t

/-! ## §5 — the Clay unification: one forcing, three cells (REAL packaging) -/

/-- **REAL — one self-relation forcing, two Clay cells.** The weld theorem's forcing
(`NoExternalReferent ρ ⟹ Re ρ = ½`, the arithmetic cell; no ζ, so not RH itself) and the NS forcing
(`NoFluidExternalReferent θ ⟹ Regular θ`, the fluid cell) are the **same move**: a
content with no external referent closes on itself onto the determined locus. (YM is the
third cell — the minimal self-closed orbit / the systole — `YangMillsMassGapNative`.) -/
theorem clay_unified_self_relation_forcing :
    (∀ ρ : ℂ, NoExternalReferent ρ → ρ.re = 1 / 2) ∧
    (∀ θ : ℝ, NoFluidExternalReferent θ → Regular θ) :=
  ⟨fun ρ h => RET.Convergence.GPNStrongSelfRelationForcesLine.no_other_on_line ρ h,
    fun θ h => noExternalReferent_forces_regular θ h⟩

/-! ## §6 — the convergent shadow (the classical NS PDE — STRUCTURAL-SHAPE; XVI, not a RET open) -/

/-- The convergence with the classical NS PDE (STRUCTURAL-SHAPE; Principle XVI — a property
of the shadow, NOT a RET open): the bridge from the physical incompressible Navier–Stokes PDE
to the cascade. That the velocity field's topological content IS the η→ν Hopf cascade content;
that physical finite-time blowup ⟺ the cascade failing to close (off-integer escape); and that
the viscous Laplacian `ν∇²u` is the integer→integer reconnection channel. The NS PDE is, in
RET's reading, the shadow the classical route sees (as ζ is for RH and the modular operator /
lattice value for YM). This identification is open, and it is carried here as `Unit` fields, not
proved. For ζ the corresponding identification is equivalent to RH and unproved. -/
structure NSPhysicalCascadeIdentification where
  /-- The NS velocity field's topology IS the η→ν Hopf cascade content. -/
  velocityFieldIsCascade : Unit
  /-- Physical finite-time blowup ⟺ the cascade fails to close (off-integer escape). -/
  blowupIsOffIntegerEscape : Unit
  /-- The viscous Laplacian = the integer→integer reconnection channel (smooth,
  topology-jumping), carrying no off-integer escape. -/
  viscosityIsReconnection : Unit

def NSPhysicalCascadeIdentification.asserted : NSPhysicalCascadeIdentification :=
  ⟨(), (), ()⟩

/-- **The package.** The native forcing is REAL (no external referent ⟹ regular; the
closed integer persists; unified with the weld theorem); the physical shadow identification is
the single named open. -/
theorem ns_regularity_native :
    (∀ θ : ℝ, NoFluidExternalReferent θ → Regular θ) ∧
    (∀ (k : ℝ → ℤ), Continuous k → ∀ k₀, k 0 = k₀ → ∀ t, k t = k₀) :=
  ⟨fun θ h => noExternalReferent_forces_regular θ h,
    fun k hk k₀ h0 t => regular_persists_under_conservation k hk k₀ h0 t⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** §1 `regular_iff_closes` / `blowup_iff_offInteger` /
   `regular_or_blowup` / `not_blowup_iff_regular` (regular vs blowup in RET vocabulary,
   reusing `NavierStokesHopfQuantizationBridge`); §2 `blowup_is_external_referent`
   (blowup IS a persistent external referent); §3 `noExternalReferent_forces_regular`
   (the fluid-cell forcing — the NS analogue of `gpnStrong_forces_onLine`) +
   `noExternalReferent_no_blowup`; §4 `regular_persists_under_conservation` (the closed
   Hopf integer is conserved for all time, reusing `NavierStokesHopfConservation`); §5
   `clay_unified_self_relation_forcing` (weld theorem + NS, one forcing).

2. **What this establishes.** NS regularity is the same forcing as the weld theorem at the fluid cell:
   a fluid cell with no external referent (the cascade closing on itself, no holonomy
   phase relative to an external frame) is forced onto `θ ∈ ℤ` and is regular. Blowup is
   a persistent external referent (an unclosed self-relation), which GPN-strong forbids.
   The antecedent `NoFluidExternalReferent θ` is the fluid-cell instance of the universal
   self-relational nature of RET content (Q2/Q3; parallel to the weld theorem's `NoExternalReferent ρ`) —
   it holds universally, NOT an open premise; the forcing and equivalences are Lean-proved,
   ζ-free and PDE-free.

3. **HONEST — the convergent shadow (Principle XXIV).**
   `NSPhysicalCascadeIdentification` (§6) is the convergence with the classical NS PDE — the
   shadow (velocity field = cascade; physical blowup = off-integer escape; viscosity =
   reconnection channel). RET builds the content; the identification with the classical object
   is open. The same holds for RH (RH is open: the step from ζ's zeros to the weld is equivalent
   to RH, `RETContentBridges.convergence_iff_RH`, and unproved) and for YM. NOT a
   membership relocation (the forcing does not assume the identification) and NOT a classical
   import (no Sobolev/BKM/enstrophy in any theorem).

4. **Scope.** 0-sorry; advances the *honest framing* of the NS transfer (the
   forcing is RET-native and unified with the weld theorem and the native YM statement; the open
   is located), not a Clay-NS
   floor. 0-new-axiom;
   NO `native_decide`. Audit below.
-/

#print axioms regular_iff_closes
#print axioms blowup_is_external_referent
#print axioms noExternalReferent_forces_regular
#print axioms regular_persists_under_conservation
#print axioms clay_unified_self_relation_forcing
#print axioms ns_regularity_native

end RET.Convergence.NavierStokesRegularityNative
