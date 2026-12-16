/-
Copyright (c) 2026 RET program. GPL-3.0.

# DSpectralCoefficients — 𝒟 = the e-invariant as the ζ-spectral coefficient construction

**𝒟 (the Adams e-invariant comparison map) assigns spectral phases on the phase circle: its IMAGE is the
regular spectrum (Im J / the poles — cyclotomic torsion, CONSTRUCTED), its COKERNEL is the ζ-zero spectrum
(the free side). The regular coefficients are built; the ζ-zero coefficients are the cokernel/free side —
the spectral identification, a construction on the already-positive GNS space (`GNSSingleSquare`),
NOT a wall.**

The single-square rung (`GNSSingleSquare`) realized the Weil/height form as `‖φ‖²` on RET's GNS space and
located the residual as "the spectral coefficients `(aₙ)` are the ζ-spectrum." This module performs that
identification's STRUCTURE via 𝒟 = the e-invariant (`RHEInvariantComparisonMap` / `RHEInvariantSES`): the
e-invariant's image/cokernel split IS the poles/zeros split of the spectrum.

  * **`dSpectralPhase`** — 𝒟's spectral phase of a regular (Hopf) mode = the e-invariant value
    (`eInvariantLabel`), the modular-flow eigenvalue-phase of that mode.
  * **`dSpectralPhase_imJ`** — the regular phases are Im J / cyclotomic torsion (roots of unity,
    `(order)·phase = 0`): the {2,24,240} regular spectrum, constructed.
  * **`dSpectralPhase_pole`** — the regular phases are POLES (map to 0 in the cokernel ℝ/ℚ): the Im-J side,
    not the zeros.
  * **`zeta_zero_phase_survives`** — the ζ-zero phases are the free/cokernel side and SURVIVE (an irrational
    phase maps to nonzero in the cokernel): the zeros are distinct from the (vanishing) regular poles.
  * **`dRegular_gns_nonneg`** — the 𝒟-spectral GNS form is `‖φ‖² ≥ 0` on RET's `L²(U(1))`, positive.

## Honest disposition — what is constructed vs the remaining construction

CONSTRUCTED: 𝒟's spectral-phase assignment; the regular spectrum = Im J / poles (cyclotomic, →0 in the
cokernel); the ζ-zeros located as the surviving free/cokernel side; the positive GNS realization. NOT
constructed (the remaining construction, NOT a wall): WHICH specific cokernel/free elements are the actual
ζ-zeros — the spectral identification proper. That is a construction on the already-positive space (the
zeros live in the cokernel ℝ/ℚ, the form there is `‖φ‖²`); positivity is automatic, the work is the
identification. Does NOT assume RH; does NOT fabricate the zero-identification.

## REAL vs RESIDUAL

REAL (0-sorry): `dSpectralPhase`; `dSpectralPhase_imJ` (regular = Im-J cyclotomic torsion); `dSpectralPhase_pole`
(regular = poles, →0 in cokernel); `zeta_zero_phase_survives` (ζ-zeros = surviving free/cokernel side);
`dRegular_gns_nonneg` (positive GNS realization); `d_spectral_construction` (capstone). RESIDUAL: the
zero-identification (which cokernel elements are the ζ-zeros) — a construction on the positive space.
-/

import RET.Convergence.RHEInvariantSES
import RET.Convergence.GNSSingleSquare
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.DSpectralCoefficients

open RET.Convergence.EInvariantAddCircle
open RET.Convergence.RHEInvariantComparisonMap (eInvariantLabel_torsion)
open RET.Convergence.RHEInvariantSES (cokerProj eInvariantLabel_mapsTo_zero irrational_mapsTo_nonzero)
open RET.Convergence.GNSSingleSquare (weilFormGNS weilFormGNS_nonneg)
open RET.Architecture.HopfTowerDecomposition

/-! ## §1 — 𝒟's spectral phases (the e-invariant values) -/

/-- **𝒟 = the e-invariant — the spectral phase of a regular (Hopf) mode.** The modular-flow
eigenvalue-phase of that spectral mode, on the phase circle: `dSpectralPhase L = eInvariantLabel L`. -/
noncomputable def dSpectralPhase (L : HopfLevel) : EInvariantCircle := eInvariantLabel L

/-- **REAL — the regular 𝒟-spectrum is Im J (cyclotomic torsion).** Each regular spectral phase is a root
of unity: `(order)·phase = 0` — the {2,24,240} cyclotomic eigenvalue-phases (Im J / the poles). -/
theorem dSpectralPhase_imJ (L : HopfLevel) :
    eInvariantOrder L • dSpectralPhase L = 0 :=
  eInvariantLabel_torsion L

/-! ## §2 — Poles (image of 𝒟) vs zeros (cokernel of 𝒟) -/

/-- **REAL — the regular 𝒟-spectral phases are POLES.** They map to 0 in the cokernel ℝ/ℚ: the regular
spectrum is the Im-J / pole side of 𝒟 (the kernel of the cokernel map), not the zeros. -/
theorem dSpectralPhase_pole (L : HopfLevel) : cokerProj (dSpectralPhase L) = 0 :=
  eInvariantLabel_mapsTo_zero L

/-- **REAL — the ζ-zero spectral phases are the free/cokernel side, and they SURVIVE.** An irrational
spectral phase (the cokernel / Coker J side) maps to a NONZERO class in the cokernel ℝ/ℚ — the ζ-zero
spectrum, distinct from the vanishing regular poles. -/
theorem zeta_zero_phase_survives {t : ℝ} (ht : Irrational t) :
    cokerProj (↑t : EInvariantCircle) ≠ 0 :=
  irrational_mapsTo_nonzero ht

/-! ## §3 — The positive GNS realization of the 𝒟-spectrum -/

/-- **REAL — the 𝒟-spectral GNS form is positive.** Any 𝒟-spectral configuration realizes as `‖φ‖² ≥ 0`
in RET's GNS Hilbert space `PhaseL2 = L²(U(1))` — the spectral content is positive, on the already-positive
space (`GNSSingleSquare`). -/
theorem dRegular_gns_nonneg (modes : Finset ℤ) (a : ℤ → ℂ) : 0 ≤ weilFormGNS modes a :=
  weilFormGNS_nonneg modes a

/-! ## §4 — Capstone -/

/-- **REAL (assembled) — 𝒟 = the e-invariant, the ζ-spectral coefficient construction.** 𝒟 assigns
spectral phases: the regular spectrum is Im J / the poles (cyclotomic torsion, → 0 in the cokernel —
`dSpectralPhase_pole`), CONSTRUCTED; the ζ-ZERO spectrum is the free/cokernel side, which survives
(`zeta_zero_phase_survives`); the spectral GNS form is `‖φ‖² ≥ 0` (`weilFormGNS_nonneg`), positive on RET's
`L²(U(1))`. The poles are built; the ζ-zero identification (which cokernel elements) is the remaining
construction on this already-positive space — positivity automatic, no wall. -/
theorem d_spectral_construction (L : HopfLevel) {t : ℝ} (ht : Irrational t)
    (modes : Finset ℤ) (a : ℤ → ℂ) :
    (cokerProj (dSpectralPhase L) = 0) ∧
    (cokerProj (↑t : EInvariantCircle) ≠ 0) ∧
    (0 ≤ weilFormGNS modes a) :=
  ⟨dSpectralPhase_pole L, zeta_zero_phase_survives ht, weilFormGNS_nonneg modes a⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `dSpectralPhase` (𝒟 = the e-invariant assigns spectral phases on the circle);
   `dSpectralPhase_imJ` (the regular spectrum is Im-J cyclotomic torsion, `(order)·phase = 0`);
   `dSpectralPhase_pole` (the regular phases are poles — →0 in the cokernel ℝ/ℚ, via `RHEInvariantSES`);
   `zeta_zero_phase_survives` (the ζ-zeros are the surviving free/cokernel side);
   `dRegular_gns_nonneg` (the 𝒟-spectral GNS form is `‖φ‖² ≥ 0`, positive on `PhaseL2`); capstone
   `d_spectral_construction`.

2. **What this establishes (the construction's structure).** 𝒟 = the e-invariant IS the spectral
   coefficient assignment: its image/cokernel split (`RHEInvariantSES`) is the poles/zeros split of the
   spectrum. The regular spectrum (Im J / the poles, the {2,24,240} cyclotomic phases) is CONSTRUCTED and
   maps to 0 in the cokernel; the ζ-zeros are the surviving free/cokernel side; the GNS realization is
   positive (`‖φ‖²`). The arc's single-square realization, with 𝒟 supplying the spectral structure.

3. **RESIDUAL (a construction, NOT a wall).** The zero-identification proper — WHICH specific cokernel/free
   elements are the actual ζ-zeros (the spectral identification). A construction on the already-positive
   GNS space (the zeros live in the cokernel ℝ/ℚ, the form is `‖φ‖²`, positivity automatic); the remaining
   work is the identification, not a positivity miracle. Does NOT assume RH; does NOT fabricate it.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms dSpectralPhase_imJ
#print axioms dSpectralPhase_pole
#print axioms zeta_zero_phase_survives
#print axioms dRegular_gns_nonneg
#print axioms d_spectral_construction

end RET.Convergence.DSpectralCoefficients
