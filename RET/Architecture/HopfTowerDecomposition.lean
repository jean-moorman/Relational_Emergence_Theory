/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Architecture.HopfTowerDecomposition: `HopfLevel`, the doubled depths of the doubling that keep the
  floor — three of them, `Eta`, `Nu`, `Sigma` at code-depths `1, 2, 3` — with address counts `2 ^ k`
  and non-null address counts `2 ^ k − 1`

**Depth count: code-depth.** The seed `ℤ` (ι) is `0`; `Eta`, `Nu`, `Sigma` are the levels at code-depths
`1, 2, 3`. `Nu` is the third level counted from ι.

`HopfLevel` is `TheDoublingKeepsItsFloorExactlyToItsBreak.DoublingLevel`: the depths whose doubling
hosts an element squaring to minus its unit and keeps the pairwise floor. Its cardinality is a theorem
(`hopfLevel_card`), every level is one of `Eta`, `Nu`, `Sigma` (`HopfLevel.cases`), every level keeps the
division property too (`hopf_levels_keep_the_floor_and_division`), and the address count of every level
is at most `8` while the next doubling keeps neither the floor nor the division property
(`cayley_dickson_terminates_at_sigma`).

`stableStemDegree L` is the number of non-null `L.depth`-bit addresses (`hopfStem`), and
`cayleyDicksonDimension L` the number of `L.depth`-bit addresses (`doublingDim`)
(`TheDoublingKeepsItsFloorExactlyToItsBreak.card_addresses`, `card_nonnull_addresses`).
-/

import RET.Convergence.TheDoublingKeepsItsFloorExactlyToItsBreak

namespace RET.Architecture.HopfTowerDecomposition

open RET.Convergence.TheDoublingKeepsItsFloorExactlyToItsBreak
open RET.Convergence.HopfStemFromDoublingDepth (hopfStem doublingDim)

/-- **The levels**: the doubled depths of the doubling that keep the floor. -/
def HopfLevel : Type := DoublingLevel

instance : Fintype HopfLevel := inferInstanceAs (Fintype DoublingLevel)
instance : DecidableEq HopfLevel := inferInstanceAs (DecidableEq DoublingLevel)

namespace HopfLevel

/-- The level at code-depth `1`. -/
def Eta : HopfLevel := level1
/-- The level at code-depth `2`. -/
def Nu : HopfLevel := level2
/-- The level at code-depth `3`. -/
def Sigma : HopfLevel := level3

instance : Inhabited HopfLevel := ⟨Eta⟩

/-- A level's code-depth. -/
def depth (L : HopfLevel) : ℕ := Subtype.val (p := IsLevel) L

/-- A level's non-null address count, `hopfStem L.depth`. -/
def stableStemDegree (L : HopfLevel) : ℕ := hopfStem L.depth

/-- A level's address count, `doublingDim L.depth`. -/
def cayleyDicksonDimension (L : HopfLevel) : ℕ := doublingDim L.depth

/-- **F — every level is one of the three.** -/
theorem cases (L : HopfLevel) : L = Eta ∨ L = Nu ∨ L = Sigma := level_cases L

@[simp] theorem depth_eta : Eta.depth = 1 := rfl
@[simp] theorem depth_nu : Nu.depth = 2 := rfl
@[simp] theorem depth_sigma : Sigma.depth = 3 := rfl

@[simp] theorem stableStemDegree_eta : Eta.stableStemDegree = 1 := rfl
@[simp] theorem stableStemDegree_nu : Nu.stableStemDegree = 3 := rfl
@[simp] theorem stableStemDegree_sigma : Sigma.stableStemDegree = 7 := rfl
@[simp] theorem cayleyDicksonDimension_eta : Eta.cayleyDicksonDimension = 2 := rfl
@[simp] theorem cayleyDicksonDimension_nu : Nu.cayleyDicksonDimension = 4 := rfl
@[simp] theorem cayleyDicksonDimension_sigma : Sigma.cayleyDicksonDimension = 8 := rfl

/-- **F — a level is determined by its code-depth.** -/
theorem ext_depth {L M : HopfLevel} (h : L.depth = M.depth) : L = M := Subtype.ext h

@[simp] theorem eta_ne_nu : Eta ≠ Nu := fun h => by simpa using congrArg depth h
@[simp] theorem eta_ne_sigma : Eta ≠ Sigma := fun h => by simpa using congrArg depth h
@[simp] theorem nu_ne_sigma : Nu ≠ Sigma := fun h => by simpa using congrArg depth h
@[simp] theorem nu_ne_eta : Nu ≠ Eta := fun h => eta_ne_nu h.symm
@[simp] theorem sigma_ne_eta : Sigma ≠ Eta := fun h => eta_ne_sigma h.symm
@[simp] theorem sigma_ne_nu : Sigma ≠ Nu := fun h => nu_ne_sigma h.symm

end HopfLevel

open HopfLevel

/-- **F — there are exactly three levels**, by the cap on the doubling. -/
theorem hopfLevel_card : Fintype.card HopfLevel = 3 := card_doublingLevel

/-- **F — every level hosts the quarter-turn, keeps the floor and keeps the division property.** -/
theorem hopf_levels_keep_the_floor_and_division (L : HopfLevel) :
    HostsTheQuarterTurn L.depth ∧ KeepsFloor L.depth ∧ KeepsDivision L.depth :=
  ⟨L.property.1, L.property.2, ((isLevel_iff_division _).1 L.property).2⟩

/-- **F — every level's address count is at most `8`, and the doubling at code-depth `4` keeps neither
the floor nor the division property.** -/
theorem cayley_dickson_terminates_at_sigma :
    (∀ L : HopfLevel, L.cayleyDicksonDimension ≤ 8) ∧ ¬ KeepsFloor 4 ∧ ¬ KeepsDivision 4 :=
  ⟨fun L => level_addresses_le_eight L, not_keepsFloor_four, not_keepsDivision_four⟩

/-- **F — the non-null address counts increase along the levels.** -/
theorem stable_stem_degrees_strictly_increasing :
    Eta.stableStemDegree < Nu.stableStemDegree ∧ Nu.stableStemDegree < Sigma.stableStemDegree := by
  simp

#print axioms hopfLevel_card
#print axioms HopfLevel.cases
#print axioms hopf_levels_keep_the_floor_and_division
#print axioms cayley_dickson_terminates_at_sigma
#print axioms stable_stem_degrees_strictly_increasing

end RET.Architecture.HopfTowerDecomposition
