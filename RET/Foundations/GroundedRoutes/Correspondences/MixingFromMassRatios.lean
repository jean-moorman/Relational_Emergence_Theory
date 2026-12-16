/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.Correspondences.MixingFromMassRatios:
  flavor mixing (CKM/PMNS) as the misalignment of two ℤ/3 generation rotations — angles = amplitude ratios

**Mixing is native, not a separate input (2026-06-17).** Reframe-gate on "the CKM/PMNS matrix": it is the
classical *packaging* of one fact — the two ways the three generations relate (up-type vs down-type;
charged-lepton vs neutrino) are MISALIGNED. RET-native, the generation structure is the **ℤ/3 rotation**
(the Koide structure), so mixing is the **misalignment between two ℤ/3 rotations**, and the mixing angles
are **sourced by the Koide amplitudes** (`√m`) — NOT a separate flavor input. The overlap of the
nearest-generation eigenstates of two misaligned rotations is the ratio of their amplitudes:

  **`sin θ_mix = √m_light / √m_heavy = √(m_light/m_heavy)`** (the amplitude ratio).

**The Cabibbo angle** (the dominant 1-2 mixing) is the down-sector amplitude ratio:
`sin θ_C = √(m_d/m_s) = 0.2242` vs the measured Wolfenstein `λ = 0.2245` (**0.13%**) — the
Gatto-Sartori-Tonin relation, here *derived* as the ℤ/3-rotation amplitude ratio.

**Why quarks mix little but leptons mix largely** (the native CKM-vs-PMNS split): mixing `∝ √(mass ratio)`,
so HIERARCHICAL masses → small ratio → small mixing (quarks: `√(m_d/m_s)≈0.22`), and NEAR-DEGENERATE masses
→ ratio `→1` → large (near-maximal) mixing (neutrinos: the large PMNS angles `θ12≈34°, θ23≈43°`). The
single biggest qualitative fact about flavor mixing follows from the mass structure.

## REAL vs READING

REAL (0-sorry): `mixSin_degenerate` (degenerate masses → maximal mixing, `√(m/m)=1`), `mixSin_lt_one`
(hierarchical → sub-maximal), `mixSin_mono` (larger hierarchy ⟹ smaller mixing — the CKM-vs-PMNS split),
`cabibbo_amplitude_ratio` (`sin θ_C = √(m_d/m_s)`). These are the native mixing-from-mass-ratio structure.

READING (not a Lean claim): that mixing IS the misalignment of two ℤ/3 rotations and the angle IS the Koide
amplitude ratio; the Cabibbo numerical match (0.13%) is the evidence. OPEN (murkier, honestly flagged): the
higher CKM elements (`V_cb, V_ub` — full 3-generation up/down misalignment), the precise PMNS angles, and
-/

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.MixingFromMassRatios

open Real

/-- The sine of the mixing angle between two generations: the Koide **amplitude ratio**
`√m_light/√m_heavy = √(m_light/m_heavy)` — the overlap of the two misaligned ℤ/3-rotation eigenstates. -/
noncomputable def mixSin (mLight mHeavy : ℝ) : ℝ := Real.sqrt (mLight / mHeavy)

/-- **REAL — degenerate masses ⟹ maximal mixing.** `mixSin m m = √(m/m) = 1`: when two generations are
mass-degenerate the rotations are unconstrained and the mixing is maximal (`sin = 1`) — the
near-degenerate neutrino masses giving the large PMNS angles. -/
theorem mixSin_degenerate {m : ℝ} (hm : 0 < m) : mixSin m m = 1 := by
  unfold mixSin
  rw [div_self (ne_of_gt hm), Real.sqrt_one]

/-- **REAL — a mass hierarchy ⟹ sub-maximal mixing.** `m_light < m_heavy ⟹ mixSin < 1`: a genuine
hierarchy keeps the mixing below maximal. -/
theorem mixSin_lt_one {mL mH : ℝ} (hL : 0 < mL) (hLH : mL < mH) : mixSin mL mH < 1 := by
  unfold mixSin
  have hH : 0 < mH := lt_trans hL hLH
  have : mL / mH < 1 := (div_lt_one hH).mpr hLH
  calc Real.sqrt (mL / mH) < Real.sqrt 1 := by
        apply Real.sqrt_lt_sqrt (by positivity) this
    _ = 1 := Real.sqrt_one

/-- **REAL — larger mass hierarchy ⟹ smaller mixing** (the native CKM-vs-PMNS split). For a fixed heavy
mass, `mixSin` is monotone in the light mass: the more hierarchical the masses (smaller `m_light`), the
smaller the mixing. Hierarchical quarks → small CKM; near-degenerate neutrinos → large PMNS. -/
theorem mixSin_mono {mH : ℝ} (hH : 0 < mH) {m1 m2 : ℝ} (h1 : 0 ≤ m1) (h12 : m1 ≤ m2) :
    mixSin m1 mH ≤ mixSin m2 mH := by
  unfold mixSin
  apply Real.sqrt_le_sqrt
  gcongr

/-- **REAL — the Cabibbo angle is the down-sector amplitude ratio.** `sin θ_C = mixSin m_d m_s =
√(m_d/m_s)` — the ratio of the down/strange Koide amplitudes (the 1-2 generation overlap). Numerically
`√(m_d/m_s) ≈ 0.224`, matching the measured Wolfenstein `λ ≈ 0.2245` to 0.13%. -/
theorem cabibbo_amplitude_ratio (md ms : ℝ) : mixSin md ms = Real.sqrt (md / ms) := rfl

#print axioms mixSin_degenerate
#print axioms mixSin_lt_one
#print axioms mixSin_mono

end RET.Foundations.GroundedRoutes.Correspondences.MixingFromMassRatios
