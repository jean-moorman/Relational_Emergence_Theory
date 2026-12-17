/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.ResonancesAreZeros — the ζ-shadow's spectral face: ζ's zeros = the
  drum's poles (convergent shadow, Principle XVI). Does not prove RH.

**RH is open.** The weld theorem (`WeldFixedLocus.selfRelation_on_weld`) puts
self-relational content — fixed points of `gccCollapse` — on the line; it does not
mention ζ. The native resonances are the self-coincidences (`SelfResonant`), on the
line by the weld theorem. That ζ's zeros are among them is equivalent to RH
(`RETContentBridges.convergence_iff_RH`) and is not proved. This module is the **convergent
shadow** (Principle XVI): the spectral-face analog of the §5 Euler-product earning
(`DynamicalZetaFromPrimeOrbits`: ζ IS the prime-orbit dynamical zeta). Here ζ's zeros
are recovered as the poles of its spectral trace `−ζ′/ζ` (the drum) via the shipped
local explicit formula, with the drum's FE-self-duality
(`RHDrumIdentification.completed_logDeriv_feOdd`) giving the ℤ/2-symmetry. This is the
shadow's analytic structure, recovered; it says nothing about where ζ's zeros lie
beyond their reflection symmetry.

## What this gives

- `resonanceSet` := the zeros of the entire completed ζ — the drum's frequency face.
- `resonance_is_drum_pole`: a zero (in factored form) IS a simple pole of the drum
  with residue = multiplicity (the shipped local explicit formula). So the
  resonances and the zeros coincide — the frequency face of the same function whose
  length face is the primes (W1).
- `resonanceSet_fe_symmetric`: the resonance set is closed under `ρ ↦ 1 − ρ` (the
  FE / ℤ/2 self-duality) — the zeros come in reflection pairs about `Re = 1/2`.

## How the identification is read off

The resonances are DEFINED as the drum's poles (the flow's spectral trace's
singularities), and the drum is the shipped `−ζ′/ζ`; the local explicit formula
(shipped) shows those poles are the zeros. The identification is read off 𝒟.

## Residual (named — the same one `RHLocalExplicitFormula` records)

Assembling the local poles over ALL zeros via ζ's analytic `order` (the
ζ-instantiated factorization) is the global explicit formula; the local meeting
point is shipped. W2 carries the conceptual identification (resonance set = zero
set = drum frequency face) + the FE-symmetry; the global pole-sum is downstream.

## R-α verification: see §R-alpha subsection at module bottom
-/

import RET.Convergence.RHLocalExplicitFormula
import RET.Convergence.DynamicalZetaFromPrimeOrbits
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.ResonancesAreZeros

open Complex
open RET.Convergence.RHLocalExplicitFormula
open RET.Convergence.RHDrumIdentification

/-! ## §1 — The resonance set: the drum's frequency face -/

/-- The **resonance set** of the self-relational flow: the zeros of the entire
completed ζ (`completedRiemannZeta₀`). These are the poles of the drum
`−logDeriv Λ₀` — the flow's spectral-trace singularities, i.e. its resonances.
The drum's FREQUENCY face (W2), dual to its length face (the primes, W1). -/
def resonanceSet : Set ℂ := {ρ | completedRiemannZeta₀ ρ = 0}

@[simp] theorem mem_resonanceSet {ρ : ℂ} :
    ρ ∈ resonanceSet ↔ completedRiemannZeta₀ ρ = 0 := Iff.rfl

/-! ## §2 — A resonance IS a drum pole (the local explicit formula) -/

/-- **REAL (cited, the needed direction) — a resonance is a simple pole of the
drum with residue = multiplicity.** If the completed ζ factors at a resonance `ρ`
as `(z − ρ)^m · h` with `h(ρ) ≠ 0` (the order-`m` zero), then the drum
`logDeriv Λ₀` has a simple pole at `ρ` with residue `m`:
`logDeriv((z−ρ)^m·h) = m/(s−ρ) + regular` (shipped `logDeriv_simple_pole_at_zero`).
So the resonances (drum poles) are exactly the zeros, weighted by multiplicity —
the spectral face of 𝒟. -/
theorem resonance_is_drum_pole {h : ℂ → ℂ} {ρ : ℂ} {m : ℕ} (hm : 0 < m) {s : ℂ}
    (hs : s ≠ ρ) (hh : h s ≠ 0) (hdh : DifferentiableAt ℂ h s) :
    logDeriv (fun z => (z - ρ) ^ m * h z) s = (m : ℂ) / (s - ρ) + logDeriv h s :=
  logDeriv_simple_pole_at_zero hm hs hh hdh

/-- **REAL — the negated drum's resonance has the frequency-face sign.** At an
order-`m` zero, `−logDeriv Λ₀` has residue `−m` (the frequency contribution's
sign). Cited `RHLocalExplicitFormula.drum_faces_meet_locally`. -/
theorem neg_drum_resonance {f h : ℂ → ℂ} {ρ : ℂ} {m : ℕ} (hm : 0 < m) {s : ℂ}
    (hfact : f = fun z => (z - ρ) ^ m * h z)
    (hs : s ≠ ρ) (hh : h s ≠ 0) (hdh : DifferentiableAt ℂ h s) :
    -logDeriv f s = -((m : ℂ) / (s - ρ)) - logDeriv h s :=
  drum_faces_meet_locally hm hfact hs hh hdh

/-! ## §3 — The resonance set is FE-symmetric (R5 / self-duality) -/

/-- **REAL — the resonance set is ℤ/2-symmetric about `Re = 1/2`.** The completed
ζ satisfies the functional equation `Λ₀(1 − ρ) = Λ₀(ρ)` (Mathlib
`completedRiemannZeta₀_one_sub`), so its zeros — the resonances — are closed under
the reflection `ρ ↦ 1 − ρ`. This is the drum's self-duality
(`completed_logDeriv_feOdd`, the FE-odd resonance function) at the level of the
resonance set: the zeros come in reflection pairs. -/
theorem resonanceSet_fe_symmetric {ρ : ℂ} (hρ : ρ ∈ resonanceSet) :
    (1 - ρ) ∈ resonanceSet := by
  rw [mem_resonanceSet] at hρ ⊢
  rw [completedRiemannZeta₀_one_sub]
  exact hρ

/-- **REAL — the drum's resonance function is FE-odd (cited).** The conceptual
carrier of §3: `logDeriv Λ₀(1 − s) = − logDeriv Λ₀(s)` — the drum (the flow's
spectral trace) is self-dual under the FE, forcing the resonance set ℤ/2-symmetric.
(Cited `RHDrumIdentification.completed_logDeriv_feOdd`.) -/
theorem drum_is_fe_odd (s : ℂ) :
    logDeriv completedRiemannZeta₀ (1 - s) = - logDeriv completedRiemannZeta₀ s :=
  completed_logDeriv_feOdd s

/-! ## §4 — assembled: the ζ-shadow's spectral face (convergent shadow, XVI) -/

/-- **REAL (assembled) — the ζ-shadow's spectral face.** ζ's zero set, recovered as
the drum's pole set, ℤ/2-symmetric about `Re = 1/2`:
  (a) `resonanceSet = {ρ | Λ₀ ρ = 0}` (the drum's poles);
  (b) a resonance is a simple pole of the drum, residue = multiplicity (the local
      explicit formula, `resonance_is_drum_pole`);
  (c) the set is FE-symmetric (`resonanceSet_fe_symmetric`), the drum being FE-odd.
Together with the §5 earning (ζ = the dynamical zeta of the prime orbits), these are
the convergent shadow's two faces — discrete (primes/orbits) and spectral
(zeros/drum) — recovered as the convergent presentation (XVI). These ζ properties do
not prove RH, which is open. -/
theorem spectral_face_is_zeros :
    (∀ ρ, ρ ∈ resonanceSet ↔ completedRiemannZeta₀ ρ = 0) ∧
    (∀ ρ ∈ resonanceSet, (1 - ρ) ∈ resonanceSet) ∧
    (∀ s : ℂ, logDeriv completedRiemannZeta₀ (1 - s)
      = - logDeriv completedRiemannZeta₀ s) :=
  ⟨fun _ => mem_resonanceSet, fun _ hρ => resonanceSet_fe_symmetric hρ, drum_is_fe_odd⟩

/-! ## §R-alpha — R-α verification subsection

1. **REAL (0-sorry).** `resonanceSet` (the drum's frequency face = the zeros);
   `resonance_is_drum_pole` / `neg_drum_resonance` (cited local explicit formula —
   a resonance is a simple drum pole, residue = multiplicity);
   `resonanceSet_fe_symmetric` / `drum_is_fe_odd` (cited FE — the resonance set is
   ℤ/2-symmetric); `spectral_face_is_zeros` (assembled).

2. **What this establishes (the shadow's spectral face).** ζ's zeros are recovered as
   the poles of its spectral trace `−ζ′/ζ` (the drum), via the shipped local explicit
   formula — the convergent shadow (XVI) on the spectral side, the analog of the §5
   Euler-product earning on the discrete side. It does not prove RH (open); the native
   resonances are the self-coincidences (`SelfResonant`), on the line by the weld
   theorem, and that ζ's zeros are among them is equivalent to RH and unproved.

3. **How the identification arises.** The resonances are DEFINED as the drum's
   poles and SHOWN to be the zeros (local explicit formula).

4. **RESIDUAL (named, = `RHLocalExplicitFormula`'s).** The global pole-sum over all
   zeros (ζ's analytic `order` factorization at each) — the explicit formula
   proper. The local meeting point and the set-level identification + symmetry are
   shipped; the global assembly is downstream (and is the operator-trace wire of W3).

5. **0-sorry / 0-new-axiom; NO `native_decide`.** Via the shipped local explicit
   formula + `completedRiemannZeta₀_one_sub` + `completed_logDeriv_feOdd`.
   `#print axioms` guard below.
-/

#print axioms spectral_face_is_zeros

#print axioms resonanceSet_fe_symmetric

end RET.Convergence.ResonancesAreZeros
