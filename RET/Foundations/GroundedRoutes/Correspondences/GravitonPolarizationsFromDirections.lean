/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# GravitonPolarizationsFromDirections — the anisotropic/wave sector: the graviton's polarizations are
  the trace-free symmetric pairings on the transverse plane, which number `Fintype.card Leg = 2` and
  are negated by the quarter-turn; the count `D(D+1)/2 − 2D` at `D = 4` agrees, with `0` at `D = 3`

The isotropic vacuum (`TensorEFEFromDirections`) was the scalar `R = 4Λ` per-direction. The graviton — a
density ripple (`GravityAsSelfRelationalMetric`, the phonon-analog) — adds content only where directions
*differ*: the anisotropic deformation modes (gravitational-wave polarizations).

## The derivation: the trace-free pairings on the transverse plane

`TheTransversePlaneCarriesTwoTraceFreePairings` works on the real depth-2 level. The pure elements
anticommuting with the position `iH` form a plane of dimension `2` (`finrank_transverse`); the
quarter-turn about `iH` (conjugation by `1 + iH`, halved) fixes the line of `iH` and acts on that plane
by `R = !![0, −1; 1, 0]`; it fixes the pairing's matrix `1` and, on a symmetric form `M`, gives
`R · M · Rᵀ = (trace M) • 1 − M`. So the symmetric forms on the plane split into the pairing's line and
the **trace-free** forms, which `R` negates (`rotate_negates`), and

  > `finrank_traceFree_is_the_leg_count` — the trace-free symmetric forms on the transverse plane have
  > dimension `Fintype.card Leg = 2`.

This module re-exports that count as the polarization count (`polarizations_are_the_trace_free_pairings`,
`trace_free_pairings_are_negated`), names its two coordinate forms — the stretch `plusForm = diag(1, −1)`
and the shear `crossForm` (off-diagonal `1`), both trace-free and both negated by the quarter-turn
(`plus_cross_are_trace_free_and_negated`) — and proves the counting formula below agrees with it
(`gravitonPolarizations_eq_trace_free_count`).

## The agreeing count `D(D+1)/2 − 2D`

A symmetric rank-2 deformation over `D` directions has `D(D+1)/2` components (`symmetricModes`); `D` of
them are relabeling of the directions (no preferred labeling, GPN-strong: `relabelingGauge = D`) and `D`
more are removed by the conservation form (no external referent: `conservationConstraint = D`). So
`gravitonPolarizations D = D(D+1)/2 − 2D`, and

> **`gravitonPolarizations 4 = 2`** (`gravitonPolarizations_3plus1`), equal to the trace-free count
> (`gravitonPolarizations_eq_trace_free_count`) and to `Fintype.card Leg`;
> **`gravitonPolarizations 3 = 0`** (`no_graviton_below_3plus1`) — nothing at `D = 3`.

The `+`/`×` pair as coordinates on `ℝ × ℝ` span it (`transverse_deformation_decomp`).

## REAL vs READING

REAL (0-sorry): `polarizations_are_the_trace_free_pairings` (dimension `= Fintype.card Leg`);
`trace_free_pairings_are_negated`; `plus_cross_are_trace_free_and_negated`;
`gravitonPolarizations_eq_trace_free_count` / `gravitonPolarizations_eq_leg_count`;
`gravitonPolarizations_3plus1` (`= 2`); `no_graviton_below_3plus1` (`= 0`); `transverse_deformation_decomp`;
`plus_ne_cross`; capstone `graviton_polarizations_from_directions`.

READING (the identifications, not Lean claims): that the trace-free pairings on the transverse plane are
the graviton's polarizations; that the Fin 4 directions are the (3+1) spacetime (`ι + η ν σ`); the
symmetric rank-2 = the metric / spin-2; the two subtractions = GPN-strong (relabeling) +
no-external-referent (conservation); the `+`/`×` = transverse stretch/shear.
-/

import RET.Convergence.TheTransversePlaneCarriesTwoTraceFreePairings
import RET.Philosophy.TheTwoLegsAreTheMinimalBinary
import Mathlib

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.GravitonPolarizationsFromDirections

/-! ## §1 — the polarization count from native pieces (symmetric − relabeling − conservation) -/

/-- Symmetric rank-2 deformation components over `D` directions: `D(D+1)/2` (the metric's directional pairing,
spin-2; the symmetry is the self-relation's `source=sink` directional symmetry). -/
def symmetricModes (D : ℕ) : ℕ := D * (D + 1) / 2

/-- The relabeling-gauge modes: `D`. No preferred labeling of the directions exists (GPN-strong), so `D` modes
are pure relabeling, carrying no genuine content. -/
def relabelingGauge (D : ℕ) : ℕ := D

/-- The conservation constraint: `D`. The conserved/Bianchi form `∇G = 0` — natively, the curvature has no
external referent — removes `D` modes. -/
def conservationConstraint (D : ℕ) : ℕ := D

/-- The physical (anisotropic) graviton polarizations: symmetric modes minus relabeling-gauge minus
conservation = `D(D+1)/2 − 2D`. -/
def gravitonPolarizations (D : ℕ) : ℕ :=
  symmetricModes D - (relabelingGauge D + conservationConstraint D)

/-- **REAL — the (3+1) graviton has exactly 2 polarizations.** `gravitonPolarizations 4 = 2`: forced by
`D = 4 = (3+1)` (the `+` stretch and `×` shear). -/
theorem gravitonPolarizations_3plus1 : gravitonPolarizations 4 = 2 := by decide

/-- **REAL — no propagating graviton below the (3+1).** `gravitonPolarizations 3 = 0`: `D = 4 = (3+1)` is the
minimal dimension where gravity radiates. -/
theorem no_graviton_below_3plus1 : gravitonPolarizations 3 = 0 := by decide

/-! ## §2 — the 2 transverse polarizations: the `+` stretch and `×` shear (the `ℤ/2` binary) -/

/-- The `+` polarization: transverse STRETCH (diagonal of the traceless symmetric 2×2). -/
def plusPol : ℝ × ℝ := (1, 0)

/-- The `×` polarization: transverse SHEAR (off-diagonal of the traceless symmetric 2×2). -/
def crossPol : ℝ × ℝ := (0, 1)

/-- **REAL — the two polarizations are distinct.** `+ ≠ ×`. -/
theorem plus_ne_cross : plusPol ≠ crossPol := by
  simp [plusPol, crossPol, Prod.ext_iff]

/-- **REAL — every transverse deformation is `a·+ + b·×`.** The 2 transverse directions' symmetric traceless
deformation is spanned by the `+` (stretch) and `×` (shear) — exactly 2 polarizations (the `ℤ/2` binary). -/
theorem transverse_deformation_decomp (d : ℝ × ℝ) : d = d.1 • plusPol + d.2 • crossPol := by
  obtain ⟨a, b⟩ := d
  simp [plusPol, crossPol]

/-! ## §3 — the native count: the trace-free pairings on the transverse plane -/

open RET.Convergence.TheTransversePlaneCarriesTwoTraceFreePairings (traceFree R)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg leg_card)

/-- **REAL — the trace-free symmetric pairings on the transverse plane number `Fintype.card Leg`**
(`TheTransversePlaneCarriesTwoTraceFreePairings.finrank_traceFree_is_the_leg_count`). -/
theorem polarizations_are_the_trace_free_pairings :
    Module.finrank ℝ traceFree = Fintype.card Leg :=
  RET.Convergence.TheTransversePlaneCarriesTwoTraceFreePairings.finrank_traceFree_is_the_leg_count

/-- **REAL — the quarter-turn negates every trace-free pairing** (`rotate_negates`). -/
theorem trace_free_pairings_are_negated (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M ∈ traceFree) :
    R * M * R.transpose = -M :=
  RET.Convergence.TheTransversePlaneCarriesTwoTraceFreePairings.rotate_negates M hM

/-- The stretch form on the transverse plane: `diag(1, −1)`. -/
def plusForm : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- The shear form on the transverse plane: off-diagonal `1`. -/
def crossForm : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- **REAL — the stretch and shear forms are trace-free pairings, and the quarter-turn negates both.** -/
theorem plus_cross_are_trace_free_and_negated :
    plusForm ∈ traceFree ∧ crossForm ∈ traceFree ∧
    R * plusForm * R.transpose = -plusForm ∧ R * crossForm * R.transpose = -crossForm := by
  have hp : plusForm ∈ traceFree := by
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [plusForm]
    · simp [plusForm, Matrix.trace, Fin.sum_univ_two]
  have hc : crossForm ∈ traceFree := by
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [crossForm]
    · simp [crossForm, Matrix.trace, Fin.sum_univ_two]
  exact ⟨hp, hc, trace_free_pairings_are_negated _ hp, trace_free_pairings_are_negated _ hc⟩

/-- **REAL — the counting formula at `D = 4` agrees with the native count.** -/
theorem gravitonPolarizations_eq_trace_free_count :
    gravitonPolarizations 4 = Module.finrank ℝ traceFree := by
  rw [polarizations_are_the_trace_free_pairings, leg_card, gravitonPolarizations_3plus1]

/-- **REAL — and so with the leg count.** -/
theorem gravitonPolarizations_eq_leg_count : gravitonPolarizations 4 = Fintype.card Leg := by
  rw [gravitonPolarizations_eq_trace_free_count, polarizations_are_the_trace_free_pairings]

/-! ## §4 — capstone: the graviton's polarizations over the (3+1) -/

/-- **REAL (capstone) — the graviton's polarizations over the (3+1).** (1) the trace-free symmetric
pairings on the transverse plane number `Fintype.card Leg`, and the quarter-turn negates each; (2) the
count `D(D+1)/2 − 2D` at `D = 4` equals that native count, which is `2`; (3) it is `0` at `D = 3`; (4) the
`+` (stretch) and `×` (shear) are distinct and span `ℝ × ℝ`. -/
theorem graviton_polarizations_from_directions :
    Module.finrank ℝ traceFree = Fintype.card Leg ∧
    (∀ M ∈ traceFree, R * M * R.transpose = -M) ∧
    gravitonPolarizations 4 = Module.finrank ℝ traceFree ∧
    gravitonPolarizations 4 = 2 ∧
    gravitonPolarizations 3 = 0 ∧
    plusPol ≠ crossPol ∧
    (∀ d : ℝ × ℝ, d = d.1 • plusPol + d.2 • crossPol) :=
  ⟨polarizations_are_the_trace_free_pairings, trace_free_pairings_are_negated,
   gravitonPolarizations_eq_trace_free_count, gravitonPolarizations_3plus1, no_graviton_below_3plus1,
   plus_ne_cross, transverse_deformation_decomp⟩

/-! ## R-α verification

1. **REAL (0-sorry).** `polarizations_are_the_trace_free_pairings` (the native count,
   `Fintype.card Leg`); `trace_free_pairings_are_negated`; `plus_cross_are_trace_free_and_negated`;
   `gravitonPolarizations_eq_trace_free_count` (the formula agrees); `gravitonPolarizations_3plus1` (`= 2`);
   `no_graviton_below_3plus1` (`= 0`); `plus_ne_cross`; `transverse_deformation_decomp`; capstone
   `graviton_polarizations_from_directions`.

2. **READING (native identifications, convergent on the physics).** That the Fin 4 / 4 directions are the (3+1)
   spacetime (`ι + η ν σ`); the symmetric rank-2 = the metric / spin-2 (the directional pairing); the two
   subtractions = GPN-strong (relabeling-gauge) + no-external-referent (conservation/Bianchi); the `+`/`×` =
   transverse stretch/shear (the `ℤ/2` binary).

3. **Scope.** 0-sorry; 0-new-axiom; no `native_decide` (uses `decide` on small `ℕ`); no classical
   import (no spin-2 representation theory, no TT gauge-fixing).
-/

#print axioms gravitonPolarizations_3plus1
#print axioms no_graviton_below_3plus1
#print axioms transverse_deformation_decomp
#print axioms polarizations_are_the_trace_free_pairings
#print axioms plus_cross_are_trace_free_and_negated
#print axioms gravitonPolarizations_eq_trace_free_count
#print axioms gravitonPolarizations_eq_leg_count
#print axioms graviton_polarizations_from_directions

end RET.Foundations.GroundedRoutes.Correspondences.GravitonPolarizationsFromDirections
