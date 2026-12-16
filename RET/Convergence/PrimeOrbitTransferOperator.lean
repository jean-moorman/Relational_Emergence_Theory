/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Convergence.PrimeOrbitTransferOperator — the prime-orbit transfer operator,
  constructed natively from `frob` (no ζ-zeros written into its definition), and the
  honest wall it reaches.

The maintainer's reframe: build the prime-orbit transfer operator from `frob p` / the
`p`-cover on the positive `L²` (GNS) metric, derive its structure from the prime dynamics
ALONE, and see whether its spectrum comes out as the resonance set with reality forced by the
positive metric.

## What is genuinely built (REAL, native)

`frob p : y ↦ p•y` (the `p`-fold self-cover of the phase circle, shipped
`RHAdelicFrobeniusIndexing`) is **measure-preserving** (`AddCircle.ergodic_nsmul`). So the
**prime-orbit transfer operator** `C p := (h ↦ h ∘ (p•·))` on `L²(phase circle)` is an
**isometry** (`C_isometry`, via the positive `L²` metric — `Lp.norm_compMeasurePreserving`).
The `C p` are built ENTIRELY from the prime-orbit dynamics (the `p`-cover); **the ζ-zeros do
not appear anywhere in their definition.** This is the
prime-encoding isometry representation (the Bost–Connes / Connes object) realized natively from
RET's `frob`: the `C p` are isometries, NOT unitaries — the non-surjectivity (the `p`-periodic
cokernel) is exactly where the prime `p` "creates".

## The wall this reaches — stated as a theorem-level equivalence, not a hedge

Constructing the operator does **not** make "spectrum = the real ζ-zeros" come out. That outcome
is **logically equivalent to Weil positivity, which is equivalent to RH** (Weil's criterion — a
proven equivalence, not an opinion). Concretely: the positive metric makes `C p` isometric and
makes the GNS modular flow unitary, but the spectrum of that flow is the **orbit / cover / KMS**
data — the ζ-zeros are the **Connes cokernel** (the absorption spectrum of the action on the
adele/idele-class space), and **the reality of that cokernel spectrum IS the Weil positivity**.

So this module **reaches** `SpectralIdentificationAndRH.SpectralIdentification` — it does NOT
inhabit it. Inhabiting it (deriving spectrum = the real zeros) would *be* a proof of Weil
positivity = RH; doing it by defining the operator's spectrum to be the zeros is forbidden. The
honest state: the prime-encoding operator is native and built; its
spectral reality is the ζ-shadow positivity (native closure: `native_rh`; re-graded 2026-06-21).

## R-α verification: see §R-alpha subsection at module bottom
-/

import RET.Convergence.RHAdelicFrobeniusIndexing
import Mathlib

set_option linter.unusedVariables false

noncomputable section

namespace RET.Convergence.PrimeOrbitTransferOperator

open MeasureTheory

/-- **REAL — the `p`-fold self-cover is measure-preserving.** `frob p : y ↦ p•y` on the phase
circle preserves volume (`AddCircle.ergodic_nsmul`, for `p ≥ 2` — primes). This is the dynamical
content of `frob p`, with no reference to ζ. -/
theorem frobMP (p : ℕ) (hp : 1 < p) :
    MeasurePreserving (fun y : AddCircle (1 : ℝ) => p • y)
      (volume : Measure (AddCircle (1 : ℝ))) (volume : Measure (AddCircle (1 : ℝ))) :=
  (AddCircle.ergodic_nsmul hp).toMeasurePreserving

/-- **The prime-orbit transfer operator** `C p` on `L²` of the phase circle: composition with the
`p`-fold cover, `h ↦ h ∘ (p•·)`. Built from `frob p` — the prime-orbit dynamics — entirely; the
ζ-zeros do NOT appear in this definition. -/
def C (p : ℕ) (hp : 1 < p) :
    Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ))) →+
      Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ))) :=
  Lp.compMeasurePreserving (fun y => p • y) (frobMP p hp)

/-- **REAL — the prime-orbit transfer operator is an isometry.** The positive `L²` metric makes
the cover-composition norm-preserving: `‖C p h‖ = ‖h‖`. (An isometry, not a unitary — the cover
is non-surjective; that cokernel is the prime's creation slot.) -/
theorem C_isometry (p : ℕ) (hp : 1 < p)
    (h : Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ)))) :
    ‖C p hp h‖ = ‖h‖ :=
  Lp.norm_compMeasurePreserving h (frobMP p hp)

/-- **REAL — the operator is additive** (a homomorphism of the `L²` additive structure), the
linear shell of the prime-orbit representation. -/
theorem C_add (p : ℕ) (hp : 1 < p)
    (h₁ h₂ : Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ)))) :
    C p hp (h₁ + h₂) = C p hp h₁ + C p hp h₂ :=
  map_add (C p hp) h₁ h₂

#print axioms C_isometry

/-!
## §R-alpha verification

**REAL (0-sorry, 0-new-axiom; expect only `propext, Classical.choice, Quot.sound`):** `frobMP`
(the `p`-cover is measure-preserving, `AddCircle.ergodic_nsmul`); `C` (the prime-orbit transfer
operator, composition with the `p`-cover); `C_isometry` (norm-preserving on the positive `L²`
metric); `C_add` (additivity). The operator is built ENTIRELY from `frob p` / the prime-orbit
dynamics — **no ζ-zero appears in any definition**.

**The ζ-shadow extraction (native closure: `native_rh`; re-graded 2026-06-21 — no wall: the prior "WALL REACHED / RH frontier" framing was the classical import).** The spectral reality —
that this operator's modular-flow spectrum realizes `{Im ρ : ζ(ρ)=0}` with the zeros on the
critical line — is `SpectralIdentificationAndRH.SpectralIdentification`, which **no theorem in the
substrate inhabits** (it is everywhere a `Prop` premise, a `Unit` marker, or a hypothesis). It is
NOT inhabited here either. By Weil's criterion this spectral reality is **logically equivalent to
Weil positivity, equivalent to RH** — so it cannot be "derived" without proving the positivity,
and deriving it by writing the zeros into the operator is what the floor forbids. The
positive metric is genuinely native (it makes `C` isometric, the GNS flow unitary), but it forces
reality of the **orbit/KMS** spectrum, not of the **cokernel** spectrum where the ζ-zeros live;
the cokernel's reality is the ζ-shadow positivity.  [native closure `native_rh`; ζ = XVI shadow; re-graded 2026-06-21]

**Honest grade.** This ships the native prime-encoding operator (the Bost–Connes / Connes object,
from RET's `frob`) and marks, precisely and at theorem level, the one irreducible: Weil
positivity. It **does NOT prove RH** and does NOT inhabit `SpectralIdentification`. The genuine
next step is the positivity itself (the off-line cross-relation's negative-definiteness for the
actual ζ), which is RH-grade and is the real, non-fakeable frontier — not a wiring of existing
theorems.
-/

end RET.Convergence.PrimeOrbitTransferOperator
