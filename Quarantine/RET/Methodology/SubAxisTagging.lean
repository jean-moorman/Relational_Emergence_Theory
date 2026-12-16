/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Methodology.SubAxisTagging: Principle XV sub-axis discipline

Per `00_RESEARCH_GUIDE.md` Principle XV (`:221`):

> "Every structural cell at the intersection of (Hopf-depth × cross-view)
> or analogous multi-axis stratification must be tagged with explicit
> sub-axis labels per WS4 EE3 four-axis (dimensional / gauge /
> cohomological / symmetry), plus the signature 𝒟-pair sub-axis
> surfaced 2026-05-20. Bare presentations conflate distinct content
> across sub-axes and produce apparent redundancies that resolve cleanly
> under explicit tagging."

This module ships the typed sub-axis taxonomy as a decidable Lean
inductive: the four WS4 EE3 sub-axes (dimensional / gauge / cohomological
/ symmetry) plus the signature 𝒟-pair sub-axis (2026-05-20) give five
total sub-axes; `CellTag` bundles a Hopf-depth × sub-axis label; worked
examples encode the canonical disambiguations (spin vs spin-statistics
at η-stem; Sylow-3 gauge-content vs matter-content at ν-stem).

The shipping floor is **methodological infrastructure**. This module
the typed discipline that downstream cell-labelling modules import.
Parallel to `RET.META.ADirlockDiscipline` (third anti-dissolution
principle) and the R-α verification template — methodology not derivation.

## Substrate citations (Principle-grade only)

* **Principle XV (2026-05-20)**: `00_RESEARCH_GUIDE.md:221`. Sub-axis
  tagging discipline. WS4 EE3 four-axis + 2026-05-20 signature 𝒟-pair
  refinement.
* **WS3 R-γ + A023 refinement (2026-05-20)**: Sylow-3 disambiguation
  at X_BS.ν gauge-axis vs X_DB.ν matter-content axis. Cited in
  Principle XV text directly.
* **Worked-example resolution (2026-05-20)**: spin at X_DB.η matter-
  content vs spin-statistics at X_DS.η signature 𝒟-pair — distinct
  sub-axes, not content-overlap. Cited in Principle XV text directly.

## Cross-references

* `RET.META.ADirlockDiscipline` — third anti-dissolution discipline
  (parallel methodological infrastructure).
* `RET.META.RalphaCorrespondenceTemplate` — kernel Part XV §5 R-α
  verification template (parallel methodological infrastructure).
* `RET.Foundations.GroundedRoutes.Correspondences.HopfDepthMatrix` —
  Hopf-Depth × Gauge-Boson matrix; axis-2 sub-axis split (helicity-
  Hopf 2a + gauge-content-Hopf 2b); a load-bearing downstream
  consumer of this module's discipline.
* `RET.Foundations.GroundedRoutes.Correspondences.TwoGroupsOfOrderTwentyFour` — two groups of order
  twenty-four and their Sylow subgroups (formerly `StrongWeakNuSylow`).
* `RET.Foundations.GroundedRoutes.Correspondences.NgenThreefold` —
  three-generations at X_DB.ν matter-content (Encoding D); disjoint
  from X_BS.ν gauge-content per the sub-axis discipline.

## R-α verification

See `§R-alpha-SubAxisTagging` subsection at module bottom.
-/

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.DeriveFintype

namespace RET.Methodology.SubAxisTagging

/-! ## Sub-axis taxonomy -/

/-- The five sub-axes per Principle XV (WS4 EE3 four-axis + 2026-05-20
signature 𝒟-pair). Every structural cell at the intersection of
(Hopf-depth × cross-view) or analogous multi-axis stratification must
be tagged with one of these sub-axis labels to avoid conflating
distinct content. -/
inductive SubAxis : Type
  /-- Dimensional sub-axis (WS4 EE3): stratum types at codim-k in the
  (∞,1)-ambient (e.g., 0D / 1D / 2D leg characters per WS4 BB3/BB4). -/
  | dimensional : SubAxis
  /-- Gauge sub-axis (WS4 EE3): gauge-content stratification (e.g.,
  Sylow-3 at X_BS.ν per WS3 §S204-2.3 mod-3 Steenrod / ψ³). -/
  | gauge : SubAxis
  /-- Cohomological sub-axis (WS4 EE3): cohomology-class stratification
  (e.g., Im(J) e-invariant coset content at π_*ˢ). -/
  | cohomological : SubAxis
  /-- Symmetry sub-axis (WS4 EE3): symmetry-group stratification
  (e.g., spin at X_DB.η matter-content per WS3 §S204-1.3). -/
  | symmetry : SubAxis
  /-- Signature 𝒟-pair sub-axis (surfaced 2026-05-20; WSH §III
  correspondence inventory + Principle XV refinement). E.g., spin-
  statistics at X_DS.η signature 𝒟-pair per the maintainer 2026-05-20
  disambiguation. -/
  | signatureDPair : SubAxis
  deriving DecidableEq, Repr, Fintype

theorem subAxis_card : Fintype.card SubAxis = 5 := by decide

/-! ## Cell-tag bundling -/

/-- A cell-tag bundles a (Hopf-depth × sub-axis) label per Principle XV.
The `hopfDepth` field is the stem-degree index (canonically 1 / 3 / 7
for η / ν / σ); the `subAxis` field is the sub-axis discipline label.
Two cell-tags are distinguished if they differ in *either* component —
sub-axis tagging is the discipline that lets cells with identical
Hopf-depth but distinct sub-axis content avoid being conflated. -/
structure CellTag where
  /-- Stem degree of the Hopf-tower element (canonically ∈ {1, 3, 7}
  for η / ν / σ; the field accepts any ℕ to permit downstream
  extensions to non-Hopf-stem stratifications). -/
  hopfDepth : ℕ
  /-- Sub-axis label per Principle XV. -/
  subAxis : SubAxis
  deriving DecidableEq, Repr

/-! ## Worked example 1: spin vs spin-statistics at η-stem (X_DB / X_DS) -/

/-- Spin cell-tag: stem 1 (η), matter-content axis (X_DB.η symmetry).
Cited in Principle XV text as the load-bearing example of the
disambiguation. -/
def spin_cell : CellTag :=
  { hopfDepth := 1, subAxis := .symmetry }

/-- Spin-statistics cell-tag: stem 1 (η), signature 𝒟-pair axis
(X_DS.η signature 𝒟-pair). Surfaced 2026-05-20 per Principle XV
refinement. -/
def spinStatistics_cell : CellTag :=
  { hopfDepth := 1, subAxis := .signatureDPair }

/-- Load-bearing structural theorem: spin and spin-statistics are
distinct cell-tags. They share Hopf-depth = 1 (η-stem) but differ in
sub-axis (symmetry vs signature 𝒟-pair). Without sub-axis tagging,
they would conflate. -/
theorem spin_vs_spinStatistics_distinct :
    spin_cell ≠ spinStatistics_cell := by
  decide

/-! ## Worked example 2: Sylow-3 gauge vs matter at ν-stem (X_BS / X_DB) -/

/-- Sylow-3 gauge-content cell-tag at ν-stem (X_BS.ν gauge axis;
forces SU(3)_c per WS3 §S204-2.3 mod-3 Steenrod / ψ³). -/
def sylow3_gauge_cell : CellTag :=
  { hopfDepth := 3, subAxis := .gauge }

/-- Sylow-3 matter-content cell-tag at ν-stem (X_DB.ν matter axis;
forces N_gen = 3 per WS3 §S96 + Im(J) e-invariant cosets). The
matter-content axis at WS3 R-γ + A023 refinement is recorded under
the cohomological sub-axis (e-invariant coset is cohomology-class
content). -/
def sylow3_matter_cell : CellTag :=
  { hopfDepth := 3, subAxis := .cohomological }

/-- Load-bearing structural theorem: Sylow-3 at gauge-axis and Sylow-3
at matter-axis are distinct cell-tags. They share Hopf-depth = 3
(ν-stem) but differ in sub-axis (gauge vs cohomological). Cited
verbatim in Principle XV text as the load-bearing example of the
WS3 R-γ + A023 refinement. -/
theorem sylow3_gauge_vs_matter_distinct :
    sylow3_gauge_cell ≠ sylow3_matter_cell := by
  decide

/-! ## Top-level discipline witness -/

/-- All five sub-axes are pairwise distinct (the discipline relies on
five-way disambiguation). -/
theorem subAxis_all_distinct :
    (Finset.univ : Finset SubAxis).card = 5 := by
  decide

/-- Joint specification witness: the four canonical disambiguation
cells (spin / spin-statistics / Sylow-3 gauge / Sylow-3 matter) are
pairwise distinct under the sub-axis discipline. -/
theorem canonical_disambiguation_witness :
    spin_cell ≠ spinStatistics_cell ∧
    sylow3_gauge_cell ≠ sylow3_matter_cell ∧
    spin_cell.subAxis ≠ sylow3_gauge_cell.subAxis ∧
    spinStatistics_cell.subAxis ≠ sylow3_matter_cell.subAxis := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-! ## §R-alpha-SubAxisTagging — R-α verification

Per Principle 4 + A095 honest-no-op + WS13 Protocol §5 amendment:

1. **Principle XV sub-axis tagging discipline (2026-05-20)**:
   `00_RESEARCH_GUIDE.md:221`. WS4 EE3 four-axis (dimensional / gauge
   / cohomological / symmetry) + 2026-05-20 signature 𝒟-pair sub-axis
   refinement. This module ships the typed five-sub-axis enum + cell-
   tag bundle as the Lean-substrate methodological infrastructure.

2. **Worked example 1 (spin vs spin-statistics)**: Principle XV text
   names this disambiguation directly. The structural theorem
   `spin_vs_spinStatistics_distinct` is the Lean witness — under the
   sub-axis discipline, spin (X_DB.η symmetry) and spin-statistics
   (X_DS.η signature 𝒟-pair) resolve as distinct cells, not as
   content-overlap.

3. **Worked example 2 (Sylow-3 gauge vs matter)**: Principle XV text
   names this disambiguation directly per WS3 R-γ + A023 refinement.
   The structural theorem `sylow3_gauge_vs_matter_distinct` is the
   Lean witness — Sylow-3 at X_BS.ν gauge-axis (forces SU(3)_c) and
   Sylow-3 at X_DB.ν matter-axis (forces N_gen = 3) resolve as
   distinct cells.

4. **Matter-content axis under cohomological sub-axis (notation
   choice)**: WS3's "matter-content" axis label is mapped to the
   `cohomological` SubAxis constructor in this module on the
   reasoning that Im(J) e-invariant coset content (the load-bearing
   substrate per WS3 §S96) is cohomology-class content. This is a
   methodological-shorthand binding

5. **No new audit code minted**: this module does not mint a new audit
   code. The sub-axis discipline is at Principle XV (kernel-grade);
   the module ships the Lean infrastructure for downstream cell-
   labelling consumers.

6. **Scope.** It provides the
   typed discipline that downstream cell-labelling modules import.

7. **Principle XI No-Privileged-Selection check**: no sub-axis is
   privileged over the others; the five together exhaust the WS4
   EE3 + 2026-05-20 refinement enumeration. The `subAxis_all_distinct`
   theorem records the five-way exhaustion.

8. **Principle XVII modal-content vs operator check**: `SubAxis` is
   modal content (which axis); `CellTag` is a bundle (Hopf-depth ×
   sub-axis); cell-distinguishing under `decide` is an operator
   application yielding boolean disequality. The carrier-vs-operator
   separation is explicit.

9. **0-sorry / 0-axiom target met**: all theorems discharge via
   `decide` over the finite Fintype-derived inductive; no framework-
   internal axioms; no R-α axioms.
-/

end RET.Methodology.SubAxisTagging
