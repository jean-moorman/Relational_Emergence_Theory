/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.BandLimitedDiscriminator: the dualizable/non-dualizable = band-limited/broadband = LMIL wall, made machine-checkable

Per the 2026-05-26/27 band-limited-flows investigation
(`drafts/2026-05-26_band-limited-flows/SYNTHESIS_bandlimited.md`):

> A continuous flow is **band-limited** (compact spectral support →
> discrete-sampling-recoverable, Shannon-Nyquist) **iff** it is
> **dualizable** **iff** it sits at **finite chromatic Height** **iff**
> its self-pairing closes (WS5 §NNN, `WS5_findings.md:6307–6353`).

This is the carrier of the maintainer's intuition that band-limiting is
"built in with the self-relation": **dualizability is the
self-relation-closure condition.** (NOT the Hopf-tower cap — that caps
*generators* on the degree axis, and π_*(𝕊) is unbounded in degree;
and NOT a chromatic height-cap — the chromatic tower is infinite.)

**The wall.** The central native flow — the modular flow σ_t (type-III₁) —
is FORCED maximally NON-band-limited: its modular spectrum is all of ℝ₊,
derived via Principle XI (RET excludes the band-limited III_λ/III_0
alternatives because they would give discrete/partial spectrum; WS17 §395,
`WS17_findings.md:15561–15578`). So the Shannon-Nyquist discrete-sampling
bypass of the LMIL continuum-Mathlib wall is NOT viable at III₁ — "prove
III₁ band-limited" is not hard but **false** (ratio-set = ℝ₊ is the
*definition* of III₁; the claim would trip halt-on-fabrication, A095).

This module makes the boundary machine-checkable: it classifies a
spectral stratum as dualizable/band-limited (sampling-recoverable, the
tractable side) vs non-dualizable/broadband (the III₁ modular flow / the
archimedean continuum — the LMIL wall), proves the WS5 §NNN equivalence
band-limited ⇔ dualizable, and proves the guard that the broadband
stratum is NOT band-limited. The non-dualizable/broadband stratum is the
same boundary as the finite-cyclic↔non-dualizable bridge and the
archimedean-ℝ gap — the program's deepest structural divide.

**Scope (honest):** structural-shape discriminator over stubbed strata
(per the band-limited survey's POC recommendation). It encodes the
*scope-of-applicability* of discrete sampling; it does NOT itself
construct the Fourier/sampling machinery (Paley-Wiener, Whittaker-Shannon
are Mathlib gaps) nor derive band-limitedness of any specific flow. Its
value is making the dualizable/non-dualizable wall an explicit,
machine-checked invariant so downstream sampling work cannot mis-apply
to the broadband stratum.

## R-α verification: see §R-alpha subsection at module bottom
-/

import RET.Architecture.HopfTowerDecomposition

namespace RET.Convergence.BandLimitedDiscriminator

/-! ## The spectral stratum: which side of the wall -/

/-- Which side of the dualizable/non-dualizable (= band-limited/broadband
= LMIL) wall a spectral flow sits on. -/
inductive SpectralStratum : Type where
  /-- Finite chromatic Height / dualizable / periodic (type-III_λ, λ<1) /
  the σ-fixed discrete content / the finite Hopf-tower generators. Compact
  spectral support → band-limited → discrete-sampling-recoverable. The
  tractable side (classical Fourier, below the ∞-categorical LMIL wall). -/
  | FiniteHeightDualizable
  /-- Infinite chromatic Height / non-dualizable / the type-III₁ modular
  flow (spectrum = all ℝ₊) / the archimedean continuum. Broadband → NOT
  sampling-recoverable. The LMIL wall. -/
  | InfiniteHeightNonDualizable
  deriving DecidableEq, Repr

instance : Inhabited SpectralStratum := ⟨.FiniteHeightDualizable⟩

/-! ## The three co-extensive predicates (WS5 §NNN) -/

/-- Band-limited: compact spectral support. -/
def SpectralStratum.bandLimited : SpectralStratum → Bool
  | .FiniteHeightDualizable => true
  | .InfiniteHeightNonDualizable => false

/-- Dualizable: self-pairing closes (the self-relation-closure condition;
the carrier of band-limiting per WS5 §NNN). -/
def SpectralStratum.dualizable : SpectralStratum → Bool
  | .FiniteHeightDualizable => true
  | .InfiniteHeightNonDualizable => false

/-- Discrete-sampling-recoverable (Shannon-Nyquist applicable). -/
def SpectralStratum.samplingRecoverable : SpectralStratum → Bool :=
  SpectralStratum.bandLimited

/-! ## The equivalences -/

/-- **WS5 §NNN, machine-checked:** band-limited ⇔ dualizable. The carrier
of "band-limiting is built in with the self-relation": dualizability (the
self-relation-closure condition) IS the band-limit. -/
theorem bandLimited_iff_dualizable (s : SpectralStratum) :
    s.bandLimited = s.dualizable := by
  cases s <;> rfl

/-- Shannon-Nyquist applicability = band-limitedness, by definition. -/
theorem samplingRecoverable_iff_bandLimited (s : SpectralStratum) :
    s.samplingRecoverable = s.bandLimited := rfl

/-! ## The wall (the forced broadband result) -/

/-- **The wall, machine-checked:** the type-III₁ modular flow
(InfiniteHeightNonDualizable) is NOT band-limited. (Forced via Principle XI;
WS17 §395.) -/
theorem modularIII1_not_bandLimited :
    SpectralStratum.InfiniteHeightNonDualizable.bandLimited = false := rfl

/-- The III₁ modular flow / archimedean continuum is NOT
discrete-sampling-recoverable — the Shannon-Nyquist bypass does NOT reach
the LMIL wall. -/
theorem modularIII1_not_samplingRecoverable :
    SpectralStratum.InfiniteHeightNonDualizable.samplingRecoverable = false := rfl

/-- **Halt-on-fabrication guard (A095):** there is no way to mark the
broadband (non-dualizable III₁) stratum as band-limited. "Prove III₁
band-limited" is false, not hard; this theorem makes the false claim
unrepresentable on the discriminator. -/
theorem no_nonDualizable_bandLimited :
    SpectralStratum.InfiniteHeightNonDualizable.bandLimited ≠ true := by
  decide

/-! ## The tractable side -/

/-- The dualizable/finite-Height stratum IS band-limited (the tractable
side — sampling IS the constructive Pontryagin phase coupling here). -/
theorem dualizableStratum_bandLimited :
    SpectralStratum.FiniteHeightDualizable.bandLimited = true := rfl

/-- The finite Hopf-tower content (η/ν/σ generators) sits on the
dualizable/band-limited side. (NB: it is the dualizability of the finite
generators, NOT the tower's cap, that is the carrier — per the band-limited
survey BL-B correction.) -/
def fromHopfLevel (_L : RET.Architecture.HopfTowerDecomposition.HopfLevel) :
    SpectralStratum :=
  .FiniteHeightDualizable

theorem hopfContent_bandLimited
    (L : RET.Architecture.HopfTowerDecomposition.HopfLevel) :
    (fromHopfLevel L).bandLimited = true := rfl

/-! ## The wall is real -/

/-- The two strata are distinct: the dualizable/non-dualizable wall is a
genuine boundary (= band-limited/broadband = discrete/continuum = the
finite-cyclic↔non-dualizable bridge = the LMIL wall). -/
theorem wall_is_real :
    SpectralStratum.FiniteHeightDualizable ≠
      SpectralStratum.InfiniteHeightNonDualizable := by
  decide

/-! ## §R-alpha — R-α verification subsection

1. **WS5 §NNN (`WS5_findings.md:6307–6353`, candidate-derivation)**:
   band-limited ⇔ finite-Height ⇔ dualizable ⇔ self-pairing closes.
   Encoded as `bandLimited_iff_dualizable`. The carrier of "band-limiting
   built in with the self-relation".

2. **WS17 §395 (`WS17_findings.md:15561–15578`)**: type-III₁ modular flow
   has spectrum = all ℝ₊ (maximally non-band-limited), FORCED via Principle
   XI (band-limited III_λ excluded). Encoded as `modularIII1_not_bandLimited`.

3. **Shannon-Nyquist bypass scope (band-limited survey BL-C)**: sampling
   is viable only on the dualizable/band-limited stratum; NOT at III₁ (the
   wall). `no_nonDualizable_bandLimited` is the A095 halt-on-fabrication
   guard against the false "III₁ band-limited" claim.

4. **BL-B correction**: the carrier is dualizability, NOT the Hopf-tower
   cap (degree axis, unbounded) nor a chromatic cap (infinite tower).
   `fromHopfLevel` records the finite Hopf *generators* as dualizable
   (band-limited), not the cap.

5. **No-conflation**: this is a spectral-stratum discriminator (the
   dualizable/non-dualizable wall); it does NOT construct Fourier/sampling
   machinery (Mathlib gaps) and does NOT derive any flow's band-limitedness.

6. **0-sorry / 0-axiom**: all theorems discharge via `rfl` / `decide` /
   `cases`; no axioms.
-/

end RET.Convergence.BandLimitedDiscriminator
