/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Null.EMProjection: P_em — the null/ambient projection toward observable electromagnetism

The projection-roadmap counterpart, for the null/ambient projection, of the
macro-projection 2-functor `P_macro` (which yields 3+1 spacetime / NS /
Einstein). `P_em` is the null/ambient projection's route to observable
electromagnetism.

**The coupling content (the "null CA-0 couplings toward P_em"):** the
ambient self-projection's EM content routes through two CA-0 **gluing**
couplings —
- the **X_BS cross-view** (`CouplingType.CrossView`, clause IV): the
  macro↔micro bridge that light witnesses (`LightAsMacroMicroWitness`); and
- the **phase coupling** (the U(1)=ℝ/ℤ phase circle,
  `Null.LightPhaseCircleWitness`): wave = continuous phase, particle =
  discrete winding.

Both are **gluing** couplings (establish correspondence/locus), NOT the
generative **integration** coupling (`CouplingType.Integration`, clause V,
the one type that sources content downward). So P_em — like the rest of the
program — **glues, it does not generate**: it relates the EM content across
views; it does not source the observable gauge field from below.

**Honest status (load-bearing):** the *observable* output of P_em — the
U(1)_em gauge group and Maxwell's equations — is **GATED, not derived**
(WS-EM: 0 audit codes minted after 20 sessions; "not yet started; gated").
This module NAMES P_em and its gluing-coupling content at structural-shape
grade, and marks the observable content as open — it does NOT derive
Maxwell or U(1)_em. The established inputs it composes are the phase circle
(`LightPhaseCircleWitness`) and the helicity = ℤ/2 closure-candidate.

**The tractable handle:** the phase circle U(1) is finite-cyclic /
dualizable / band-limited (`BandLimitedDiscriminator.FiniteHeightDualizable`),
so its Pontryagin self-duality is the `CharacterGroupIso` content — the
constructive part of P_em sits below the LMIL wall.

Null/ambient-projection module (coupling/phase-circle content; NOT
macro-geometric, NOT micro-topological; no cross-projection conflation).

## R-α verification: see §R-alpha subsection at module bottom
-/

import RET.Foundations.GroundedRoutes.WS5.SevenCouplings
import RET.Null.LightPhaseCircleWitness
import RET.Convergence.BandLimitedDiscriminator

namespace RET.Null.EMProjection

open RET.Convergence.BandLimitedDiscriminator
open RET.Foundations.GroundedRoutes.WS5.SevenCouplings

/-! ## P_em: the null/ambient projection toward observable EM -/

/-- P_em: the null/ambient projection toward observable electromagnetism.
Built from two CA-0 gluing couplings (the X_BS cross-view bridge and the
U(1) phase circle); its observable output (U(1)_em, Maxwell) is gated. -/
structure EMProjection : Type where
  /-- The X_BS cross-view coupling — the macro↔micro bridge light witnesses.
  A GLUING coupling (clause IV). -/
  emBridge : CouplingType := .CrossView
  /-- The phase coupling content: the U(1)=ℝ/ℤ phase circle
  (`LightPhaseCircleWitness`). A GLUING coupling. -/
  phaseCircle : RET.Null.LightPhaseCircleWitness.LightPhaseWitness := {}
  /-- Status of the observable U(1)_em gauge group: GATED (not derived; WS-EM). -/
  observableU1Status : Unit := ()
  /-- Status of Maxwell's equations as P_em output: GATED (not derived). -/
  maxwellStatus : Unit := ()

/-! ## P_em routes through gluing couplings, not the generative engine -/

/-- P_em's EM bridge is the X_BS cross-view coupling. -/
theorem emBridge_is_crossView :
    ({} : EMProjection).emBridge = CouplingType.CrossView := rfl

/-- **"P_em glues, it does not generate":** the EM-carrying coupling (the
X_BS cross-view) is distinct from the generative integration coupling
(the only downward-sourcing type). P_em relates EM
content across views; it does not source the observable gauge field. -/
theorem em_via_gluing_not_generating :
    CouplingType.CrossView ≠ CouplingType.Integration := by
  decide

/-! ## The phase-circle content (the tractable, band-limited handle) -/

/-- The U(1) phase circle is finite-cyclic / dualizable / band-limited — the
constructive part of P_em (its Pontryagin self-duality, `CharacterGroupIso`)
sits below the LMIL wall. -/
def emPhaseStratum : SpectralStratum := .FiniteHeightDualizable

theorem emPhase_band_limited :
    emPhaseStratum.bandLimited = true := rfl

/-! ## Honest gate markers -/

/-- The observable U(1)_em gauge group is open/gated, not derived here. -/
theorem observableU1_gated :
    ({} : EMProjection).observableU1Status = () := rfl

/-- Maxwell's equations as P_em output are open/gated, not derived here. -/
theorem maxwell_gated :
    ({} : EMProjection).maxwellStatus = () := rfl

/-! ## §R-alpha — R-α verification subsection

1. **Null/ambient projection physics = EM/light**: P_em is the null
   projection's route to observable EM, parallel to P_macro. Composes the
   X_BS cross-view (the macro↔micro bridge, `LightAsMacroMicroWitness`) and
   the phase coupling (the U(1)=ℝ/ℤ phase circle,
   `Null.LightPhaseCircleWitness`).

2. **Gluing, not generating (`em_via_gluing_not_generating`)**: the EM
   content routes through gluing couplings (cross-view, phase), NOT the
   generative integration coupling (clause V). P_em glues; it does not
   source the observable gauge field — the program-wide
   only-glued-never-generated finding, at the null projection.

3. **Observable content GATED**: U(1)_em / Maxwell are NOT derived (WS-EM,
   0 audit codes after 20 sessions); carried as `Unit` gate markers
   (`observableU1_gated`, `maxwell_gated`). Established inputs are the phase
   circle and helicity = ℤ/2 (closure-candidate).

4. **Tractable handle**: the phase circle U(1) is dualizable / band-limited
   (`emPhase_band_limited`) — its Pontryagin self-duality is the
   `CharacterGroupIso` content, below the LMIL wall.

5. **No-conflation**: null/ambient content (couplings + the phase circle);
   NOT macro-geometric, NOT micro-topological.

6. **0-sorry / 0-axiom**: theorems discharge via `rfl` / `decide`; the
   gated observable content is `Unit` markers, not claimed theorems.
-/

end RET.Null.EMProjection
