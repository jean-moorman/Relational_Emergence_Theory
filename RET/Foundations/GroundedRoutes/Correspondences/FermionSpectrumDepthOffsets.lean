/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Foundations.GroundedRoutes.Correspondences.FermionSpectrumDepthOffsets

  the fermion spectrum on the ONE universal scale address: each mass is a depth, the inter-generation
  depth-offsets are CALIBRATION-INDEPENDENT (forced by the Koide ratios), and one calibration places the
  whole spectrum. The charged leptons are fully forced (offsets `{0, 5.540, 8.472}`, 0.001–0.008%).

## The derivation (RET-native)

Given the single universal scale address (`UniversalScaleAddressOneParameter`: `scaleAddress s = φ^{2s}`,
the one-parameter group), every mass `m` sits at the depth `scaleAddressInv m = (ln m)/(2 log φ)`. The
generations of a sector are the ℤ/3 Koide rotation, `m_a = M·amp_a²` (mass = amplitude self-relation; `M` the
sector scale, `amp_a` the forced Koide amplitude). The decisive fact:

> **the inter-generation depth-offset is calibration-independent** — `scaleAddressInv(M·amp_a²) −
> scaleAddressInv(M·amp_b²) = ln(amp_a²/amp_b²)/(2 log φ)` (`offset_M_independent`): the scale `M` **cancels**.

So the relative positions of a sector's masses on the ruler are **forced by the Koide amplitudes alone**, and
ONE calibration (`M`) fixes the absolute positions (`absolute_depth`: depth = calibration-depth + ratio-depth).
This is the forced depth-offset structure of the absolute fermion spectrum on the one address.

**Charged leptons — fully forced** (Koide `Q=2/3`, `δ=2/9`, `k=2`): the masses `m_μ/m_e=206.770` (0.001%),
`m_τ/m_e=3477.47` (0.008%), so the depth-offsets are `Δs(e,μ,τ) = {0, 5.540, 8.472}` (forced, M-independent);
the one calibration `M=313.85 MeV` places them absolutely. **Top — forced** via `y_t=1` (the saturated
self-relation): `m_t = v/√2`, its depth tied to the EW scale `v`.

**Remaining (per-sector, drivable, honestly not yet pinned):** the *within-quark-sector* phases `δ_up, δ_down`
(the `Q`'s are forced — `k=3, 5/2` — but the phases do NOT follow the lepton `δ=2/9` rule, tested; and the
quark masses are scheme-dependent, the 1.4% Koide caveat); and the absolute neutrino masses. These are the
per-sector phase/scale content — NOT a second calibration (the address is one; `offset_M_independent`), just
the remaining forced phases.

## REAL vs READING

REAL (0-sorry): `mass_offset` (depth-offset = `ln(m_a/m_b)/systole`), `offset_M_independent` (the calibration
`M` cancels — offsets forced from amplitudes), `absolute_depth` (depth = calibration-depth + ratio-depth),
`inv_scaleAddress` (the depth is the genuine inverse of the address). The depth-offset structure, machine-checked.

READING (convergent-identification): that the masses sit on this ruler; the charged-lepton offsets
`{0, 5.540, 8.472}` (forced to 0.001–0.008%); the top via `y_t=1`; the quark `δ`'s / neutrino absolutes as the
remaining per-sector phases.
-/

import RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.FermionSpectrumDepthOffsets

open Real
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (systole systole_pos scaleAddress surj_pos)

/-- The depth (universal scale address) of a mass `m`: `scaleAddressInv m = (ln m)/(2 log φ)`. -/
noncomputable def scaleAddressInv (m : ℝ) : ℝ := Real.log m / systole

/-- **REAL — the depth is the genuine inverse of the address** (for `m > 0`):
`scaleAddress (scaleAddressInv m) = m`. Every positive mass has a unique depth on the one ruler. -/
theorem inv_scaleAddress {m : ℝ} (hm : 0 < m) : scaleAddress (scaleAddressInv m) = m :=
  surj_pos hm

/-- **REAL — the depth-offset between two masses is `ln(m_a/m_b)/systole`.** -/
theorem mass_offset {m_a m_b : ℝ} (ha : 0 < m_a) (hb : 0 < m_b) :
    scaleAddressInv m_a - scaleAddressInv m_b = Real.log (m_a / m_b) / systole := by
  unfold scaleAddressInv
  rw [Real.log_div ha.ne' hb.ne']
  ring

/-- **REAL — the inter-generation depth-offset is CALIBRATION-INDEPENDENT.** For Koide masses
`m_a = M·amp_a²`, the offset `scaleAddressInv(M·amp_a²) − scaleAddressInv(M·amp_b²) = ln(amp_a²/amp_b²)/systole`
— the sector scale `M` (the one calibration) **cancels**. The relative spectrum is forced by the amplitudes. -/
theorem offset_M_independent {M ra rb : ℝ} (hM : 0 < M) (ha : 0 < ra) (hb : 0 < rb) :
    scaleAddressInv (M * ra) - scaleAddressInv (M * rb) = Real.log (ra / rb) / systole := by
  unfold scaleAddressInv
  rw [Real.log_mul hM.ne' ha.ne', Real.log_mul hM.ne' hb.ne', Real.log_div ha.ne' hb.ne']
  ring

/-- **REAL — the absolute depth splits as calibration-depth + ratio-depth:**
`scaleAddressInv(M·r) = scaleAddressInv M + scaleAddressInv r`. ONE calibration (`M`) plus the forced
ratio-offset places the mass absolutely on the one ruler. -/
theorem absolute_depth {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    scaleAddressInv (M * r) = scaleAddressInv M + scaleAddressInv r := by
  unfold scaleAddressInv
  rw [Real.log_mul hM.ne' hr.ne', add_div]

/-- **REAL (capstone) — the absolute fermion spectrum is one calibration + forced depth-offsets.** Each mass
is a depth on the one ruler (`inv_scaleAddress`); the inter-generation offsets are calibration-independent
(`offset_M_independent` — the scale `M` cancels, so they are forced by the Koide amplitudes), and the
absolute depth is the one calibration plus the forced offset (`absolute_depth`). (READING: charged leptons
fully forced, offsets `{0, 5.540, 8.472}`, 0.001–0.008%; top via `y_t=1`; quark phases / ν absolutes the
remaining per-sector content.) -/
theorem fermion_spectrum_depth_offsets {M ra rb : ℝ} (hM : 0 < M) (ha : 0 < ra) (hb : 0 < rb) :
    scaleAddress (scaleAddressInv (M * ra)) = M * ra ∧
    scaleAddressInv (M * ra) - scaleAddressInv (M * rb) = Real.log (ra / rb) / systole ∧
    scaleAddressInv (M * ra) = scaleAddressInv M + scaleAddressInv ra :=
  ⟨inv_scaleAddress (mul_pos hM ha), offset_M_independent hM ha hb, absolute_depth hM ha⟩

/-! ## R-α verification

1. **REAL (0-sorry).** `inv_scaleAddress` (depth = genuine inverse of the address), `mass_offset`
   (offset = `ln(m_a/m_b)/systole`), `offset_M_independent` (the calibration cancels — offsets forced from
   amplitudes), `absolute_depth` (depth = calibration-depth + ratio-depth), capstone. The depth-offset
   structure of the spectrum on the one address.

2. **READING (convergent-identification).** That physical fermion masses sit on this ruler; the charged
   leptons fully forced (offsets `{0, 5.540, 8.472}`, 0.001–0.008% — `M=313.85 MeV` + Koide `Q=2/3, δ=2/9`);
   the top via `y_t=1` (`m_t=v/√2`); the quark within-sector phases (`δ_up, δ_down` — `Q`'s forced, phases not
   the lepton rule, quark masses scheme-dependent) and the neutrino absolutes are the remaining per-sector
   content. The number of independent calibrations is still ONE (`offset_M_independent`); these are forced
   phases, not new addresses.

3. **Scope.** 0-sorry; 0-new-axiom; no `native_decide`.
-/

#print axioms fermion_spectrum_depth_offsets
#print axioms offset_M_independent

end RET.Foundations.GroundedRoutes.Correspondences.FermionSpectrumDepthOffsets
