/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# ClayResultsAsProjections — the three native fixed-locus theorems behind the Clay problems are three faces of
  ONE self-relation, each read in a distinct projection of the architecture.

The three classical Clay problems remain open. RH is open: RET derives the critical line as the weld of the
ends' exchange (`selfRelates_on_weld`, ζ-free) and proves that RH is equivalent to ζ's zeros being RET content
(`RETContentBridges.convergence_iff_RH`); that equivalence's left side is not proved. The YM and NS statements
here hold in the same sense as the weld theorem: statements about self-relational content, with the
identification of the classical object left open.

The projection architecture has three faces (`RETProjectionArchitecture` + `NullBridgeProjection`): the
macro/micro `ℤ/2`-dual scale faces and the null/bridge connecting flow. This module shows the three native
fixed-locus theorems RET proves for the Clay cells are exactly **one self-relation read in those three projections** — not three separate
theorems but three faces of the single move *"a content with no external referent closes on itself onto the
determined locus"* (`x(x)=x`, source = sink, Q3 / GPN-strong).

## The three faces

- **RH — the null/bridge (arithmetic) face.** The self-relation read on the scale ruler itself: source = sink
  is `feScale ρ.re = ρ.re`, whose locus is the weld `Re = ½` (`selfRelates_on_weld : ∀ ρ, SelfRelates ρ → ρ.re = ½`,
  the weld theorem; it does not mention ζ, and the step from ζ's zeros to it is equivalent to RH and unproved).
  `ζ` is the self-relation's own dynamical zeta over its irreducible (prime) channels — the coupling/generative
  engine *counting itself* — which is the null/bridge projection (the arithmetic/coupling face). The weld
  `Re = ½` is the source↔sink fixed point, the same affine-reflection fixed-point shape as the bridge's
  self-dual unit.

- **YM — the micro (gauge/matter) face.** The self-relation's *minimal self-closed orbit* — the systole — is a
  positive **mass** gap: `0 < massGap` and `massGap = 2 log φ` (`YangMillsMassGapNative`). A mass is micro
  (matter) content; and it is anchored at a numerical scale by the **bridge** (the running):
  `ym_gap_is_confinement_scale` puts the gap at `gapScale · Λ_conf` on the one cascade ruler, so the gap is the
  IR of the forced-`b₀` running (the bridge/running connects the gap to the confinement scale).

- **NS — the macro (fluid/geometry) face.** The same self-relation read at the fluid cell: the winding closes
  into a Hopf loop, `θ ∈ ℤ` (`RET_navier_stokes_closure : ∀ θ, FluidSelfRelates θ → Regular θ`). The fluid is a
  macro-scale field (the macro projection `P_fluid`).

## The unity (already half-shipped)

`NavierStokesRegularityNative.clay_unified_self_relation_forcing` already proves the weld theorem's forcing and
the NS forcing are the **same move** (no external referent ⟹ closed). YM is the third face: the same
self-relation's minimal closed orbit, the systole. This module assembles all three into one statement: **one
self-relation, three projections, three native fixed-locus theorems** (the three classical problems remain open).

## REAL vs READING

REAL (0-sorry, all cited theorems already shipped): the weld theorem (`selfRelates_on_weld`; RH itself is
open); YM gap (`mass_gap_positive`, `gap_is_systole`) and its bridge anchoring (`ymGap_pos`); the native NS
statement (`RET_navier_stokes_closure`); the weld+NS unity (`clay_unified_self_relation_forcing`). The capstone
`clay_results_as_projections` is the conjunction — no new mathematical content, the *synthesis* is the content.

READING (the projection assignment): that RH is the null/bridge (arithmetic) face, YM the micro (gauge) face,
NS the macro (fluid) face — three readings of the one self-relation, one per projection of the architecture.
This is RET's projection architecture (Principle XVI: the three Clay objects — `ζ`, the gauge Hamiltonian, the
-/

import RET.Convergence.WeldTheorem
import RET.Convergence.YangMillsMassGapNative
import RET.Convergence.NavierStokesClosureNative
import RET.Foundations.GroundedRoutes.Correspondences.ConfinementScaleFromRunning
import RET.Foundations.GroundedRoutes.Correspondences.NullBridgeProjection
import Mathlib

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.ClayResultsAsProjections

open RET.Convergence.WeldTheorem (SelfRelates selfRelates_on_weld)
open RET.Convergence.YangMillsMassGapNative (massGap mass_gap_positive gap_is_systole)
open RET.Convergence.NavierStokesClosureNative (FluidSelfRelates RET_navier_stokes_closure)
open RET.Convergence.NavierStokesRegularityNative
  (Regular NoFluidExternalReferent clay_unified_self_relation_forcing)
open RET.Convergence.SpectralGPNStrongInstantiation (NoExternalReferent)
open RET.Foundations.GroundedRoutes.Correspondences.ConfinementScaleFromRunning (ymGapMass ymGap_pos)
open RET.Convergence.ChiralB0FromForcedReps (b0SU3)

/-! ## §1 — the three faces, each a reading of the one self-relation -/

/-- **REAL — the weld theorem, the null/bridge (arithmetic) face: source = sink on the scale ruler ⟹ the weld
`Re = ½`.** No ζ; RH is open. -/
theorem rh_face : ∀ ρ : ℂ, SelfRelates ρ → ρ.re = 1 / 2 := selfRelates_on_weld

/-- **REAL — YM, the micro (gauge) face: the minimal self-closed orbit is a positive mass gap = the systole.** -/
theorem ym_face : 0 < massGap ∧ massGap = 2 * Real.log Real.goldenRatio :=
  ⟨mass_gap_positive, gap_is_systole⟩

/-- **REAL — YM anchored by the bridge (running): the gap mass at the confinement scale is positive.** The
gauge face is reached via the bridge/running — the gap is the IR of the forced-`b₀` cascade flow. -/
theorem ym_face_via_bridge (u0 s0 : ℝ) : 0 < ymGapMass u0 s0 b0SU3 := ymGap_pos u0 s0 b0SU3

/-- **REAL — NS, the macro (fluid) face: the fluid self-relation closes (Hopf winding shut, `θ ∈ ℤ`).** -/
theorem ns_face : ∀ θ : ℝ, FluidSelfRelates θ → Regular θ := RET_navier_stokes_closure

/-! ## §2 — the unity: one self-relation move behind the weld theorem and NS (already shipped), YM the third orbit -/

/-- **REAL — the weld theorem's forcing and NS's are the SAME self-relation move** (`clay_unified_self_relation_forcing`): a content with
no external referent closes on itself onto its determined locus — `Re = ½` (arithmetic) / `Regular` (fluid). -/
theorem rh_ns_one_move :
    (∀ ρ : ℂ, NoExternalReferent ρ → ρ.re = 1 / 2) ∧
    (∀ θ : ℝ, NoFluidExternalReferent θ → Regular θ) :=
  clay_unified_self_relation_forcing

/-! ## §3 — capstone: three native fixed-locus theorems, three faces of one self-relation -/

/-- **REAL (capstone) — the three native fixed-locus theorems are three faces of ONE self-relation**, each read
in a distinct projection of the architecture (the three classical problems remain open):

1. **the weld theorem** — the null/bridge (arithmetic) face: `∀ ρ, SelfRelates ρ → ρ.re = ½` (source = sink on the scale
   ruler; `ζ` = the self-relation's own dynamical zeta);
2. **YM** — the micro (gauge) face: `0 < massGap = 2 log φ`, the minimal self-closed orbit (the systole),
   anchored at the confinement scale by the bridge/running (`0 < ymGapMass`);
3. **NS** — the macro (fluid) face: `∀ θ, FluidSelfRelates θ → Regular θ` (the winding closes, `θ ∈ ℤ`);
4. **the unity**: the weld theorem and NS are the same move (`clay_unified_self_relation_forcing`); YM is the
   same self-relation's minimal closed orbit.

One self-relation (`x(x)=x`, no external referent), three projections, three native fixed-locus theorems. -/
theorem clay_results_as_projections (u0 s0 : ℝ) :
    -- (1) RH — null/bridge (arithmetic) face
    (∀ ρ : ℂ, SelfRelates ρ → ρ.re = 1 / 2) ∧
    -- (2) YM — micro (gauge) face: minimal self-closed orbit = the systole, a positive gap, bridge-anchored
    (0 < massGap ∧ massGap = 2 * Real.log Real.goldenRatio) ∧
    0 < ymGapMass u0 s0 b0SU3 ∧
    -- (3) NS — macro (fluid) face
    (∀ θ : ℝ, FluidSelfRelates θ → Regular θ) ∧
    -- (4) the unity: RH and NS are the same self-relation move
    ((∀ ρ : ℂ, NoExternalReferent ρ → ρ.re = 1 / 2) ∧
     (∀ θ : ℝ, NoFluidExternalReferent θ → Regular θ)) :=
  ⟨rh_face, ym_face, ym_face_via_bridge u0 s0, ns_face, rh_ns_one_move⟩

/-! ## R-α verification

1. **REAL (0-sorry).** `rh_face` (= `selfRelates_on_weld`), `ym_face` (= `mass_gap_positive` + `gap_is_systole`),
   `ym_face_via_bridge` (= `ymGap_pos`), `ns_face` (= `RET_navier_stokes_closure`), `rh_ns_one_move`
   (= `clay_unified_self_relation_forcing`); capstone `clay_results_as_projections`. Every conjunct is an
   already-shipped native theorem; the synthesis (three faces of one self-relation) is the content.

2. **READING (the projection assignment).** RH = the null/bridge (arithmetic) face, YM = the micro (gauge)
   face (bridge-anchored), NS = the macro (fluid) face — one self-relation read in the three projections of the
   architecture. The Clay objects (`ζ`, the gauge Hamiltonian, the NS PDE) are, in RET's reading, convergent
   shadows (XVI); identifying each with RET's content is open (for ζ, equivalent to RH).

3. **Scope.** 0-sorry; 0-new-axiom; no `native_decide`; no classical import.
-/

#print axioms rh_face
#print axioms ym_face
#print axioms ns_face
#print axioms clay_results_as_projections

end RET.Foundations.GroundedRoutes.Correspondences.ClayResultsAsProjections
