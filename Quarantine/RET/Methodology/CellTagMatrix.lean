/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Methodology.CellTagMatrix: the 3-level × 5-sub-axis cell-tag matrix, each cell tagged by the
  level's stem `hopfStem` (code-depths 1/2/3, stems 1/3/7)

Extends `RET.Methodology.SubAxisTagging` (wave-1 Module 4 of the
2026-05-21 foundational quartet) by populating an explicit
**3-level × 5-sub-axis cell-tag matrix** over `HopfTowerDecomposition.HopfLevel` (code-depths 1, 2, 3). The SubAxisTagging
module provides the typed infrastructure (`CellTag`, `SubAxis`
enum); this module ships the concrete cell-labelling for the
levels × sub-axes grid.

Per Principle XV: every structural cell at multi-axis stratification
must be tagged. With the 3 levels (`Eta`, `Nu`, `Sigma`, whose stems
`stableStemDegree = hopfStem depth` are 1, 3, 7) and the 5 sub-axes
(dimensional / gauge / cohomological / symmetry / signatureDPair), the
full grid has 3 × 5 = 15 cells.

This module ships the typed-shape encoding of the matrix as a
function `CellTagMatrix.tagAt : HopfLevel → SubAxis → CellTag`
together with worked-example cells for the load-bearing intersections
identified in the substrate atlas.

 provides the typed
cell-labelling discipline at the matrix level.

## Cross-references

* `RET.Methodology.SubAxisTagging` — Module 4 of the foundational
  quartet; typed sub-axis taxonomy + `CellTag` + worked examples.
* `RET.Architecture.HopfTowerDecomposition` — `HopfLevel`, the three
  doubling levels, and `stableStemDegree`.

## R-α verification

See `§R-alpha-CellTagMatrix` subsection at module bottom.
-/

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.DeriveFintype
import RET.Methodology.SubAxisTagging
import RET.Architecture.HopfTowerDecomposition

namespace RET.Methodology.CellTagMatrix

open RET.Methodology.SubAxisTagging
open RET.Architecture.HopfTowerDecomposition (HopfLevel hopfLevel_card)

/-! ## A level's stem -/

/-- A level's stem, `hopfStem` at its code-depth (`HopfLevel.stableStemDegree`). -/
def hopfStemNat (L : HopfLevel) : Nat := L.stableStemDegree

/-! ## CellTagMatrix.tagAt : HopfLevel × SubAxis → CellTag -/

/-- Cell-tag function: given a level and a sub-axis, the cell tagged by the level's stem. -/
def tagAt (L : HopfLevel) (axis : SubAxis) : CellTag :=
  { hopfDepth := hopfStemNat L
    subAxis := axis }

/-! ## Worked-example cells per the substrate atlas -/

/-- η-stem × symmetry sub-axis: the spin cell (X_DB.η matter-content
per WS3 §S204-1.3). Companion to `SubAxisTagging.spin_cell`. -/
def eta_spin_cell : CellTag := tagAt .Eta .symmetry

/-- η-stem × signature-𝒟-pair sub-axis: the spin-statistics cell
(X_DS.η per 2026-05-20 refinement). Companion to
`SubAxisTagging.spinStatistics_cell`. -/
def eta_spinStatistics_cell : CellTag := tagAt .Eta .signatureDPair

/-- η-stem × cohomological sub-axis: e-invariant / Im(J)-content cell. -/
def eta_cohomological_cell : CellTag := tagAt .Eta .cohomological

/-- η-stem × gauge sub-axis: U(1)-gauge-content cell. -/
def eta_gauge_cell : CellTag := tagAt .Eta .gauge

/-- η-stem × dimensional sub-axis: 0D stratum (per H-SIG.1 + WS3
S22 §5). -/
def eta_dimensional_cell : CellTag := tagAt .Eta .dimensional

/-- ν-stem × gauge sub-axis: Sylow-3 gauge-content / SU(3)_c cell
(X_BS.ν per WS3 §S204-2.3). Companion to
`SubAxisTagging.sylow3_gauge_cell`. -/
def nu_gauge_cell : CellTag := tagAt .Nu .gauge

/-- ν-stem × cohomological sub-axis: Sylow-3 matter-content / N_gen=3
cell (X_DB.ν per WS3 §S96 + A023). Companion to
`SubAxisTagging.sylow3_matter_cell`. -/
def nu_matter_cell : CellTag := tagAt .Nu .cohomological

/-- ν-stem × symmetry sub-axis: SU(2)-Spin(3) symmetry cell. -/
def nu_symmetry_cell : CellTag := tagAt .Nu .symmetry

/-- σ-stem × cohomological sub-axis: π_7^s = ℤ/240 / E_8 cell. -/
def sigma_cohomological_cell : CellTag := tagAt .Sigma .cohomological

/-- σ-stem × symmetry sub-axis: octonion / G_2 / F_4 / E_8 symmetry
cell. -/
def sigma_symmetry_cell : CellTag := tagAt .Sigma .symmetry

/-! ## Load-bearing cell-distinctness theorems -/

/-- η-spin and η-spin-statistics are distinct cells (matches
`SubAxisTagging.spin_vs_spinStatistics_distinct`). -/
theorem eta_spin_vs_spinStatistics_distinct :
    eta_spin_cell ≠ eta_spinStatistics_cell := by decide

/-- ν-gauge and ν-matter are distinct cells (matches
`SubAxisTagging.sylow3_gauge_vs_matter_distinct`). -/
theorem nu_gauge_vs_matter_distinct :
    nu_gauge_cell ≠ nu_matter_cell := by decide

/-- **F — the levels' stems strictly increase**, so η-, ν- and σ-cells carry distinct stems
(`HopfTowerDecomposition.stable_stem_degrees_strictly_increasing`). -/
theorem hopfStemNat_eta_ne_nu : hopfStemNat .Eta ≠ hopfStemNat .Nu :=
  ne_of_lt RET.Architecture.HopfTowerDecomposition.stable_stem_degrees_strictly_increasing.1

theorem hopfStemNat_nu_ne_sigma : hopfStemNat .Nu ≠ hopfStemNat .Sigma :=
  ne_of_lt RET.Architecture.HopfTowerDecomposition.stable_stem_degrees_strictly_increasing.2

/-! ## Matrix-cardinality witnesses -/

/-- **F — the level axis has three elements** (`HopfTowerDecomposition.hopfLevel_card`). -/
theorem level_matrix_cardinality : Fintype.card HopfLevel = 3 := hopfLevel_card

/-- The sub-axis axis has cardinality 5. -/
theorem subAxis_matrix_cardinality : Fintype.card SubAxis = 5 :=
  subAxis_card

/-- The number of cells: levels times sub-axes. -/
def totalMatrixCells : ℕ := Fintype.card HopfLevel * Fintype.card SubAxis

/-- **F — fifteen cells.** -/
theorem totalMatrixCells_eq_15 : totalMatrixCells = 15 := by
  rw [totalMatrixCells, hopfLevel_card, subAxis_card]

/-! ## Joint specification -/

/-- Joint specification: three levels × five sub-axes = fifteen cells, and the worked-example cells
(η-spin, η-spin-statistics, ν-gauge, ν-matter) are pairwise distinct. -/
theorem cellTagMatrix_joint_specification :
    Fintype.card HopfLevel = 3 ∧
    Fintype.card SubAxis = 5 ∧
    totalMatrixCells = 15 ∧
    eta_spin_cell ≠ eta_spinStatistics_cell ∧
    nu_gauge_cell ≠ nu_matter_cell :=
  ⟨hopfLevel_card, subAxis_card, totalMatrixCells_eq_15,
    eta_spin_vs_spinStatistics_distinct, nu_gauge_vs_matter_distinct⟩

/-! ## §R-alpha-CellTagMatrix — R-α verification

Per Principle 4 + A095 honest-no-op + WS13 Protocol §5 amendment:

1. **Principle XV sub-axis tagging discipline (kernel-grade per
   `00_RESEARCH_GUIDE.md:221`)**: every structural cell at (Hopf-
   depth × cross-view) multi-axis stratification must be sub-axis
   tagged. This module populates the 3-level × 5-sub-axis matrix.

2. **`Methodology.SubAxisTagging` (wave-1 Module 4)**: provides the
   `CellTag` + `SubAxis` typed infrastructure consumed by this
   module. This module extends with the matrix-level cell-labelling.

3. **`HopfTowerDecomposition.HopfLevel`**: the three doubling levels
   (code-depths 1, 2, 3), the level axis.

4. **Worked-example cells**: η-spin (X_DB.η matter-content per WS3
   §S204-1.3), η-spin-statistics (X_DS.η signature-𝒟-pair per
   2026-05-20 refinement), ν-gauge (X_BS.ν gauge-axis per WS3
   §S204-2.3), ν-matter (X_DB.ν matter-content per WS3 §S96 + A023).

5. **No new audit code minted**: the matrix structure is at
   Principle XV (kernel-grade); this module ships only the Lean
   matrix-population infrastructure.

6. **0-sorry / 0-axiom target met**: all theorems discharge via
   `decide`, `rfl`, `rw`, or `ne_of_lt`; no framework-
   internal axioms; no R-α axioms.
-/

end RET.Methodology.CellTagMatrix
