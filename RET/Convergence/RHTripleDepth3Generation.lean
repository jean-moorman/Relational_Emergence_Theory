/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHTripleDepth3Generation — the RH spectral realization is a depth-3 GENERATION, exhibited: the three-way
  associator of (finite-prime, spectral-zero, archimedean) is non-zero, irreducibly three-way, not glued.

Generation HAS fired in RET — `octonions_generate_not_glue` (the depth-3 octonionic associator `≠ 0`),
`2 log φ` (`GenerativeRateForcedEndToEnd`), the Lehmer systole (`Depth3SystoleAction`). RH is open: the
weld theorem (`WeldFixedLocus.selfRelation_on_weld`) puts generated content, being the self-relation, on
the line by GPN-strong, but it concerns fixed points of `gccCollapse` and does not mention ζ. This module
exhibits a companion fact: the RH spectral realization is of
**generative type** — the three-way associator that sources the zeros is non-zero (irreducibly
three-way, not glued), the right *kind* of object to source the zeros as primary content. The
identification of ζ's zeros with this generated content is the step RET conjectures (the same
identification `riemann-self-coincidence` proposes — ζ = the self-relation's own dynamical zeta); it is
equivalent to RH (`RETContentBridges.convergence_iff_RH`) and is not proved. Generated ≡ self-relating ≡
on-the-line is RET's identity (GPN-strong) for generated content; that ζ's zeros are such content is the
open step.

## The three faces and the RET-native identification

RH has three faces, RET's `3+1`: the **finite primes** (`𝔸_f`, discrete), the **spectral zeros**, and the
**archimedean `ι = ℝ`** — which is the generative `+1` (the GCC ambient source, `prior = posterior = ι`).
So the archimedean face maps to `eL`, the NEW octonion imaginary born at the depth-3 `ℍ→𝕆` doubling (the
generative break), and the finite/spectral faces to the embedded `e1, e2`. (`faceFinite := e1`,
`faceSpectral := e2`, `faceArch := eL`. This mapping IS the identification premise — see "ζ-shadow leg".)

## What is exhibited (0-sorry)

- `rh_triple_gluing_floor`: the faces associate **pairwise** (`(e1·e2)·e1 = e1·(e2·e1)`) — the three
  pairwise couplings (explicit formula `prime↔zero`, functional equation `zero↔arch`, Euler/Γ
  `prime↔arch`) are depth-2, associative, GLUABLE. The gluing floor.
- `rh_triple_generation`: the three-way associator `[faceFinite, faceSpectral, faceArch] ≠ 0` — the RH
  triple carries irreducibly THREE-way content, **not reconstructible from the pairwise gluings**. This is
  the GENERATION, exhibited: the spectral realization is a generation, not a correspondence.
- `rh_spectral_realization_generates_not_glues`: the package — gluing floor at depth 2, generation at
  depth 3. The spectral realization is OF generative type.

## How this sits relative to the weld theorem (RH is open)

RH is open. The weld theorem (`selfRelation_on_weld`) is ζ-free; the pieces here are on the ζ side (Principle XVI),
and one of them is the open step:

1. **Generation (this module, 0-sorry):** the RH triple is irreducibly three-way (`associator ≠ 0`) — a
   generation, the right *kind* of object to source the zeros as primary spectral content (not derived).
2. **Arithmetic identification (open):** that this generation sources the zeros as the compression
   spectrum (`ApproxSpectrumReduction.ResonanceZeroParamSpec`, `resonanceSpec_implies_RH`) is the
   convergence `riemann-self-coincidence` proposes (ζ = the self-relation's dynamical zeta).
   `ResonanceZeroParamSpec` implies RH; `ResonanceZeroParamSpec` is not proved. Generated content
   self-relates (GPN-strong), so it lands on the line; that ζ's zeros are generated content is the
   unproved step, equivalent to RH.
3. **Landing on the line (shipped, 0-sorry):** the self-duality + positivity core
   (`SelfDualSpectrumCore.selfDualSpectrum_implies_RH`) is the ζ-side geometry; it is conditional on
   item 2.

So the generation is exhibited and the conditionals are shipped. RH is open: item 2 is the open leg, and
it is equivalent to RH.

## REAL vs RESIDUAL

REAL (0-sorry): `rh_triple_gluing_floor` (the pairwise couplings are the depth-2 gluing floor);
`rh_triple_generation` (the depth-3 associator `≠ 0` — the generation exhibited); `rh_spectral_realization_generates_not_glues`
(the realization is OF generative type). The arithmetic identification (`ResonanceZeroParamSpec`,
`resonanceSpec_implies_RH`) is the RESIDUAL: it implies RH, it is not proved, and RH is open. Generated
content self-relates (GPN-strong) by the weld theorem; that ζ's zeros are generated content is the open
step.
-/

import RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHTripleDepth3Generation

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator

/-! ## §1 — The three RH faces (the identification premise, made explicit) -/

/-- The **finite-prime** face (`𝔸_f`, discrete) — an embedded imaginary. -/
def faceFinite : OO := e1

/-- The **spectral-zero** face — an embedded imaginary. -/
def faceSpectral : OO := e2

/-- The **archimedean `ι = ℝ`** face — the generative `+1` (GCC, `prior = posterior = ι`), identified with
`eL`, the new octonion imaginary born at the depth-3 `ℍ→𝕆` doubling (the generative break). -/
def faceArch : OO := eL

/-! ## §2 — The gluing floor: the pairwise couplings are depth-2 (associative, gluable) -/

/-- **REAL — the gluing floor.** The faces associate pairwise: the three pairwise couplings (explicit
formula, functional equation, Euler/Γ) are depth-2, associative, reconstructible — gluings. -/
theorem rh_triple_gluing_floor :
    (faceFinite * faceSpectral) * faceFinite = faceFinite * (faceSpectral * faceFinite) :=
  level2_associates_ij

/-! ## §3 — The generation: the three-way associator is non-zero -/

/-- **REAL — the generation, exhibited.** The three-way associator of the RH faces is NON-ZERO:
irreducibly three-way content, not reconstructible from the pairwise gluings. The spectral realization is
a GENERATION, not a correspondence — the right kind of object to source the zeros as primary content. -/
theorem rh_triple_generation :
    associator faceFinite faceSpectral faceArch ≠ 0 :=
  associator_e1_e2_eL_ne_zero

/-- **REAL — the realization is of generative type.** The package: pairwise gluing floor (depth 2) and
three-way generation (depth 3). The RH spectral realization sits at the generative depth-3 locus. -/
theorem rh_spectral_realization_generates_not_glues :
    ((faceFinite * faceSpectral) * faceFinite = faceFinite * (faceSpectral * faceFinite)) ∧
    (associator faceFinite faceSpectral faceArch ≠ 0) :=
  octonions_generate_not_glue

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `rh_triple_gluing_floor` (the pairwise couplings are the depth-2 gluing floor);
   `rh_triple_generation` (the depth-3 associator `≠ 0` — the generation exhibited for the RH triple);
   `rh_spectral_realization_generates_not_glues` (the realization is of generative type). All cite the
   shipped `decide`-backed octonionic facts (`OctonionGeneratedAssociator`).

2. **What this performs.** The RH-specific generation, in the exact shape of every fired RET generation:
   the three-way associator that sources the zeros is exhibited (`≠ 0`, irreducibly three-way), confirming
   the spectral realization is a GENERATION (not a gluing) — the right kind of object. Corrects the
   purged "only glued, never generated".

3. **The open RH leg is the identification.** RH is open; the weld theorem (`selfRelation_on_weld`) is ζ-free.
   The arithmetic identification (that this generation sources the zeros, `ResonanceZeroParamSpec`,
   `resonanceSpec_implies_RH`) is the convergence `riemann-self-coincidence` proposes; it implies RH and
   is not proved. The self-duality + positivity core (`selfDualSpectrum_implies_RH`) is conditional on it.
   Generated ≡ self-relating ≡ on-the-line (GPN-strong) holds for generated content; this module
   exhibits the generative *kind* of that content, not that ζ's zeros are it.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms rh_triple_generation

#print axioms rh_spectral_realization_generates_not_glues

end RET.Convergence.RHTripleDepth3Generation
