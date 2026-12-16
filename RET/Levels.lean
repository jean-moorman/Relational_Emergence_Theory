/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Levels — the levels are the doubling's levels: `Level` is `HopfTowerDecomposition.HopfLevel`,
  three of them, at code-depths `1, 2, 3`

**Depth count: code-depth.** The seed `ℤ` (ι) is `0`; the levels `Eta`, `Nu`, `Sigma` sit at code-depths
`1, 2, 3` (`Nu` is the third level counted from ι).

`Level` is `HopfTowerDecomposition.HopfLevel`, the derived carrier
`TheDoublingKeepsItsFloorExactlyToItsBreak.DoublingLevel`: the code-depths whose doubling hosts an element
squaring to minus its unit and keeps the pairwise floor. So the number of levels is a theorem
(`level_card`), a level is determined by its code-depth (`level_depth_injective`), and the code-depths are
exactly `1, 2, 3` (`level_depth_bounds`, `level_cases`). The names `L1`, `L2`, `L3` used in prose for the
levels are `Eta`, `Nu`, `Sigma`.
-/

import RET.Architecture.HopfTowerDecomposition

namespace RET.Levels

open RET.Architecture.HopfTowerDecomposition (HopfLevel hopfLevel_card)

/-- **A level**: one of the doubling's levels, `HopfTowerDecomposition.HopfLevel`. -/
abbrev Level : Type := HopfLevel

/-- **F — there are exactly three levels**, by the cap on the doubling. -/
theorem level_card : Fintype.card Level = 3 := hopfLevel_card

/-- **F — every level is `Eta`, `Nu` or `Sigma`.** -/
theorem level_cases (L : Level) : L = HopfLevel.Eta ∨ L = HopfLevel.Nu ∨ L = HopfLevel.Sigma :=
  HopfLevel.cases L

/-- **F — a level is determined by its code-depth.** -/
theorem level_depth_injective (L₁ L₂ : Level) (h : L₁.depth = L₂.depth) : L₁ = L₂ :=
  HopfLevel.ext_depth h

/-- **F — the code-depths of the levels lie between `1` and `3`.** -/
theorem level_depth_bounds (L : Level) : 1 ≤ L.depth ∧ L.depth ≤ 3 :=
  RET.Convergence.TheDoublingKeepsItsFloorExactlyToItsBreak.level_depth_bounds L

#print axioms level_card
#print axioms level_cases
#print axioms level_depth_injective
#print axioms level_depth_bounds

end RET.Levels
