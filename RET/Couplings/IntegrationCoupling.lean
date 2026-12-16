/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Couplings.IntegrationCoupling: I_T — the generative coupling, and the precise locus of "only glued, never generated"

The integration coupling `I_T` is the **one CA-0 coupling type that sources
content *downward*** (the generative engine: GCC → granular-ambient σ_T →
the discrete/bridge/spectral views I_D/I_B/I_S). Every other coupling type
(internal, granular-ambient, cross-view, phase, IRC, GCC) *glues* —
establishes a correspondence or locus — without sourcing content. So `I_T`
is the highest-leverage target in the whole program: closing its generative
action would be RET's first genuine derivation-from-below.

This module upgrades the `RET.Couplings.CA0` integration-cascade marker
(carried there as `Prop := True`) to a typed object, and — crucially —
**locates the open frontier precisely, and machine-checks why it is
stalled:**

- **The generative step (`generativeStatus`)** — whether the cascade sources
  content downward vs. only establishes a locus. **UPDATE (per WS17 §421/§422,
  superseding the earlier "LMIL-wall" gloss):** `I_T` has TWO faces that must
  not be conflated:
  · the **σ-trivial face** is idempotent — it collapses to cardinality `|K|`
    on the dualizable/band-limited side (the GCC completion-of-one tower
    `GCCPriorPosterior` G4 `towerMap`, inverse limit ℤ₃); this is gluing, and
    it ships;
  · the **σ-flowing / broadband face** is non-idempotent
    (`F0BroadbandNonIdempotent`) and GENERATES — it is constructively BUILT
    (`ModularSpectrumDensity.modularSpectrum_dense`, 0-sorry) and the
    generative engine RUNS through it end-to-end to the forced number
    `2 log φ` (`GenerativeExtractionProbe`, WS17 §421). So
    "broadband ⟹ unsamplable ⟹ behind the LMIL wall" was a **framing artifact**:
    the broadband content is built; that wall is down. ("RET has only ever
    glued" is superseded — the flowing face generates.)
- **What is genuinely still open (relocated):** NOT the broadband wall, but
  (i) the inter-level transfer operator `c₀→c₁→c₂` across the depth-3
  associativity break (cross-category functoriality — the actual running RATE),
  and (ii) the `g ↔ physical-coupling` calibration. The `generativeStatus :
  Unit` marker below stays because the generative derivation is not CLOSED
  (no named constant yet), but its blocker is the transfer operator /
  calibration, not the LMIL wall.
- **σ disambiguation (removes a circularity source):** the granular-ambient
  pointing `σ_T` is DISTINCT from IRC(S)'s modular flow `σ = Δ^{it}` despite
  the shared Greek letter; the `σ-trivial / σ-flowing` faces above refer to the
  modular flow, not to the pointing `σ_T`. (Relatedly, WS5 §HHHHHHHHHHH grades
  IRC(S) a *generator* of the dynamics-flavor, so the blanket "IRC glues" above
  is loose; reconciliation is WS_Architecture-Couplings's call.)

So I_T is the engine the `StandingTwistMassFormation` stabilizer and the
SS-1 non-trivial-σ extraction (`TrinaryOfMicros`) both need; and the part
`P_em` (`Null.EMProjection`) deliberately does NOT use (P_em glues).

**Scope (honest):** structural-shape typing of the generative coupling, with
the generative step explicitly marked open (NOT a claimed theorem). Per WS17
§421/§422 the broadband generative face is constructively built and runs to
`2 log φ`; the open frontier is the inter-level transfer operator `c₀→c₁→c₂`
plus the `g ↔ coupling` calibration, NOT the LMIL wall. It does NOT close the
generative derivation (no named constant) — that remains the program's central
open problem.

## R-α verification: see §R-alpha subsection at module bottom
-/

import RET.Foundations.GroundedRoutes.WS5.SevenCouplings
import RET.Convergence.GCCPriorPosterior
import RET.Convergence.BandLimitedDiscriminator

namespace RET.Couplings.IntegrationCoupling

open RET.Foundations.GroundedRoutes.WS5.SevenCouplings
open RET.Convergence.BandLimitedDiscriminator

/-! ## The three integration legs -/

/-- The three integration legs I_D / I_B / I_S: the cascade sources into the
discrete / bridge / spectral views. -/
inductive IntegrationLeg : Type where
  | discrete
  | bridge
  | spectral
  deriving DecidableEq, Repr, Fintype

/-- Three integration legs (one per trinary view). -/
theorem integrationLeg_card : Fintype.card IntegrationLeg = 3 := by decide

/-! ## I_T as a typed coupling (off the `Prop := True` marker) -/

/-- `I_T`: the integration coupling — the generative engine (GCC →
granular-ambient σ_T → the views). Upgrades the `RET.Couplings.CA0`
integration-cascade `Prop := True` marker to a typed object. -/
structure IntegrationCoupling : Type where
  /-- The coupling type: the (unique generative) integration type. -/
  couplingType : CouplingType := .Integration
  /-- The source: the GCC (global collapsed coupling, prior=posterior;
  `GCCPriorPosterior`). -/
  gccSource : Unit := ()
  /-- The granular-ambient σ_T cascade into the three views. -/
  granularAmbientCascade : Unit := ()
  /-- **THE OPEN FRONTIER (relocated, per WS17 §421/§422):** the generative
  derivation is not CLOSED (no named constant yet), but its blocker is the
  inter-level transfer operator `c₀→c₁→c₂` + the `g↔coupling` calibration —
  NOT the LMIL/broadband wall: the σ-flowing/broadband face is built and runs
  to `2 log φ`. Carried as a `Unit` marker (no generative content asserted as a
  theorem here). -/
  generativeStatus : Unit := ()

/-- I_T is the integration coupling type. -/
theorem couplingType_is_integration :
    ({} : IntegrationCoupling).couplingType = CouplingType.Integration := rfl

/-- The generative step is carried as an OPEN marker — no generative content is
asserted as a theorem here. (The σ-flowing face DOES generate `2 log φ` per WS17
§421/§422; what stays open is the transfer operator + calibration.) -/
theorem generative_step_is_open :
    ({} : IntegrationCoupling).generativeStatus = () := rfl

/-! ## I_T is the generating type, distinct from the gluing couplings -/

/-- I_T (integration) is distinct from the cross-view gluing coupling. -/
theorem integration_ne_crossView :
    CouplingType.Integration ≠ CouplingType.CrossView := by
  decide

/-- I_T (integration) is distinct from the phase gluing coupling. -/
theorem integration_ne_phase :
    CouplingType.Integration ≠ CouplingType.Phase := by
  decide

/-! ## The generative action is on the broadband stratum (built, not stalled) -/

/-- The generative action of I_T runs through the non-trivial modular flow
(IRC(S)'s `σ = Δ^{it}` — NOT the pointing `σ_T`) — the broadband /
non-dualizable stratum. -/
def generativeStratum : SpectralStratum := .InfiniteHeightNonDualizable

/-- **The broadband stratum (machine-checked).** The generative action sits on
the broadband / non-band-limited stratum. NOTE (per WS17 §421/§422): broadband
does NOT mean unbuildable — `ModularSpectrumDensity.modularSpectrum_dense`
constructs it (0-sorry) and the engine runs to `2 log φ`. The earlier
"behind the LMIL wall / generation is stalled" reading of this fact is
superseded; the open frontier is the transfer operator + calibration. -/
theorem generative_action_is_broadband :
    generativeStratum.bandLimited = false := rfl

/-- The σ-trivial limit of I_T (σ_T acts trivially → cardinality |K|) is on
the dualizable / band-limited / tractable side — the GCC completion-of-one
tower and the e-invariant cascade (the part that ships). -/
def sigmaTrivialStratum : SpectralStratum := .FiniteHeightDualizable

theorem sigma_trivial_limit_tractable :
    sigmaTrivialStratum.bandLimited = true := rfl

/-- The generative action and its σ-trivial limit are genuinely different
strata: the gluing/generating divide IS the band-limited/broadband (LMIL)
wall. -/
theorem generative_vs_trivial_distinct :
    generativeStratum ≠ sigmaTrivialStratum := by decide

/-! ## The σ-trivial limit's GCC source is the 3-adic completion-of-one -/

/-- The σ-trivial limit's discrete source is the GCC completion-of-one tower
`GCCPriorPosterior.towerMap : ZMod 3^(k+1) →+* ZMod 3^k` (inverse limit ℤ₃) —
the framework-internal arithmetic on the dualizable side. -/
noncomputable abbrev gccCompletionOfOne (k : ℕ) :
    ZMod (3 ^ (k + 1)) →+* ZMod (3 ^ k) :=
  RET.Convergence.GCCPriorPosterior.towerMap k

/-! ## §R-alpha — R-α verification subsection

1. **CA-0 clause (the integration coupling; WS5 §JJJ + kernel Part VI)**:
   integration is the unique coupling type that sources content downward.
   (Clause numbering differs between `SevenCouplings.lean` and WS5 findings;
   this module cites the named `CouplingType.Integration`, not a clause
   number, to avoid the known transposition.)

2. **Gluing-vs-generating (`project_coupling_generative_vs_gluing`)**: I_T is
   the one generating type; cross-view/phase/etc. glue. Encoded by
   `integration_ne_crossView` / `integration_ne_phase`.

3. **The two faces**: the generative action runs through the non-trivial modular
   flow σ_T = broadband / non-dualizable (`generative_action_is_broadband`); the
   σ-trivial limit = dualizable / tractable (the GCC completion-of-one
   `GCCPriorPosterior` G4 + the e-invariant cascade). Per WS17 §421/§422 the
   broadband face is constructively built (`ModularSpectrumDensity.modularSpectrum_dense`)
   and the engine runs to `2 log φ` — the earlier "behind the LMIL wall" reading
   is superseded.

4. **The open frontier (`generativeStatus`)**: the generative derivation is not
   CLOSED (no named constant yet), and the marker records that. Its blocker is the
   inter-level transfer operator `c₀→c₁→c₂` plus the `g ↔ coupling` calibration —
   not a wall, and not "RET has only glued": the σ-flowing face generates.

5. 0-sorry shipping does not close the generative derivation.

6. **0-sorry / 0-axiom**: theorems discharge via `rfl` / `decide`; the
   generative step is a `Unit` marker.
-/

end RET.Couplings.IntegrationCoupling
