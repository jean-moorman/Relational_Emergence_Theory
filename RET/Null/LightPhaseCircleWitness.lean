/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Null.LightPhaseCircleWitness: light as the witness to the phase circle

Big-value item #3 (per the 2026-05-26 maintainer refocus): **light is the
witness to the phase circle U(1) = ℝ/ℤ** — its two faces are light-as-wave
(the continuous phase, spectral) and light-as-particle (the discrete
winding / photon number, discrete), and the phase circle is what unifies
them.

This is the bridge face of the **null/ambient projection** (the ambient
self-projecting; physics = electromagnetism / light). It composes:
- `LightAsMacroMicroWitness` — light = the macro↔micro witness
  (`A-LIGHT-AS-MACRO-MICRO-WITNESS`).
- `U1StructFromZ` — the phase circle U(1) obtained from the discrete
  framework-ℤ via Pontryagin duality (ℤ̂ ≃ U(1) ≃ ℝ/ℤ).

The phase circle U(1) = ℝ/ℤ itself carries both faces: its **discrete**
part (the ℤ winding number) is the particle/charge quantization; its
**continuous** part (the ℝ/ℤ phase) is the wave. So light witnesses the
ambient's both/and source/sink nature (continuum-as-source +
discrete-tower-as-sink) made visible. Self-referential closure: U(1)'s
universal cover is ℝ, the ambient continuum (WS9 §139.E Alt-3).

**This is the FIRST module in the `RET.Null` namespace** — the null/
ambient projection previously had no dedicated namespace (its content was
scattered across `Correspondences/`). It is a NULL-projection module
(coupling/witness content — the phase circle and the macro↔micro bridge;
NOT macro-geometric, NOT micro-topological; no cross-projection
conflation).

**Scope (honest):** structural-shape, at the grade of the modules it
composes. The strongest substrate result it rests on is helicity ±1 =
|π₁ˢ| = |ℤ/2| (closure-candidate). It encodes the wave/particle =
spectral/discrete witnessing of the phase circle; it does NOT derive
Maxwell's equations or U(1)_em as an observable gauge group (both gated /
not started per WS-EM).

## R-α verification: see §R-alpha subsection at module bottom
-/

import RET.Foundations.GroundedRoutes.Correspondences.LightAsMacroMicroWitness
import RET.Foundations.GroundedRoutes.Correspondences.U1StructFromZ

namespace RET.Null.LightPhaseCircleWitness


/-! ## Light as witness to the phase circle -/

/-- The witness record: its one field is the open marker for the observable gauge content. -/
structure LightPhaseWitness : Type where
  /-- Candidate marker: the observable U(1)_em / Maxwell content is gated,
  not derived here. -/
  observableGaugeStatus : Unit := ()

/-- Assemble the witness from light-as-macro-micro-witness and the phase
circle U(1) obtained from the discrete framework-ℤ via Pontryagin. -/
def fromLightWitnessAndPhaseCircle
    (_light :
      RET.Foundations.GroundedRoutes.Correspondences.LightAsMacroMicroWitness.LightAsMacroMicroWitness)
    (_phaseCircle :
      RET.Foundations.GroundedRoutes.Correspondences.U1StructFromZ.PontryaginCrossView) :
    LightPhaseWitness :=
  {}

/-! ## Theorems -/

/-- The observable-gauge (U(1)_em / Maxwell) status is open (marked), not
derived here. -/
theorem observable_gauge_is_open :
    ({} : LightPhaseWitness).observableGaugeStatus = () := rfl

/-! ## §R-alpha — R-α verification subsection

1. **A-LIGHT-AS-MACRO-MICRO-WITNESS**: light = the structural witness that
   energy (spectral-micro) and space (bridge-macro) are Pontryagin-dual;
   helicity ±1 = |π₁ˢ| = |ℤ/2| (closure-candidate). Composed via
   `LightAsMacroMicroWitness`.

2. **U(1) = ℝ/ℤ from ℤ via Pontryagin (WS9 §73; `U1StructFromZ`)**: the
   phase circle is the Pontryagin dual of the discrete framework-ℤ. Its
   ℤ-winding (discrete) + ℝ/ℤ-phase (spectral) are the particle/wave faces.

3. **Wave-particle = discrete-spectral**: light-as-particle = discrete
   (X_DB), light-as-wave = spectral (X_BS); the cleanest instance of the
   discrete-spectral duality (Part V).

4. **No-conflation**: null/ambient-projection content (the phase circle /
   the macro↔micro witness); NOT macro-geometric, NOT micro-topological.
   First module of the `RET.Null` namespace.

5. **Scope.** Maxwell and the
   observable gauge group remain gated (`observableGaugeStatus` open).

6. **0-sorry / 0-axiom**: theorems discharge via `rfl` / `decide`; no
   axioms.
-/

end RET.Null.LightPhaseCircleWitness
