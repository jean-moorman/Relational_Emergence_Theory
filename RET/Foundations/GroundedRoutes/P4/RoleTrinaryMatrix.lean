/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.P4.RoleTrinaryMatrix: `HopfClass` (the three doubling levels),
  `hopfOf` (a trinary's level by the position landing, defined at `Discrete` and `Bridge`),
  `levelByStep` (by the step landing, a bijection), and the 3×3 `Role × Trinary` cells

**Depth count: code-depth** (ι = 0, `Eta` = 1, `Nu` = 2, `Sigma` = 3; `Nu` is the third level counted
from ι).

`HopfClass` is `HopfTowerDecomposition.HopfLevel`, the doubled depths of the doubling that keep the
floor; there are three (`hopf_class_card`).

A trinary is carried to its vertex by `trinaryVertex`: `Bridge ↦ B`, the one non-ambient vertex fixed by
reversal (`trinaryVertex_bridge_is_the_fixed_position`), and, by convention, `Discrete ↦ D` (lossy) and
`Spectral ↦ S` (limit-only) — see `trinaryVertex` for which values below depend on that convention.
A level lands on a vertex in two ways
(`TheLevelsLandOnTheViews`): by its step address (`stepView`) and by its closing address
(`positionView`). On the trinaries:

* `hopfOf t` is the level landing on `t`'s vertex by its closing address: `Discrete ↦ Eta`,
  `Bridge ↦ Nu`, and no level at `Spectral` (`hopfOf_values`);
* `levelByStep t` is the level landing on `t`'s vertex by its step address: `Discrete ↦ Eta`,
  `Bridge ↦ Sigma`, `Spectral ↦ Nu` (`levelByStep_values`); it is a bijection.

`the_landings_on_the_trinaries` states both at each trinary. `reduce` and `project` send a cell to its
column's level by the step landing; `reduce` has fibres of three cells and `project` is a bijection.
-/

import RET.Architecture.Trinaries
import RET.Architecture.HopfTowerDecomposition
import RET.Convergence.TheLevelsLandOnTheViews
import RET.Neuro.ScopeIsIndexedByTheVertex
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.DeriveFintype

/-- Local Fintype instance for L9's Role (L9 derives only DecidableEq + Repr). -/
instance : Fintype RET.Architecture.Trinaries.Role :=
  { elems := {.Object, .Endomorphism, .FixedPoint}
    complete := by intro r; cases r <;> decide }

/-- Local Fintype instance for L9's Trinary (L9 derives only DecidableEq + Repr). -/
instance : Fintype RET.Architecture.Trinaries.Trinary :=
  { elems := {.Discrete, .Bridge, .Spectral}
    complete := by intro t; cases t <;> decide }

namespace RET.Foundations.GroundedRoutes.P4.RoleTrinaryMatrix

open RET.Architecture.Trinaries (Trinary Role CellTag cell cell_injective)
open RET.Architecture.HopfTowerDecomposition (HopfLevel)
open RET.Architecture.HopfTowerDecomposition.HopfLevel
open RET.Convergence.TheLevelsLandOnTheViews
  (stepView positionView positionLevel stepView_eta stepView_nu stepView_sigma stepView_injective
   positionLevel_of positionView_eta positionView_nu positionLevel_S)
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds (ends rev)
open RET.Neuro.ScopeIsIndexedByTheVertex (scopeAt)
open RET.Neuro.ScopeIsIndexedByTheVertex (Scope)

/-! ## The levels -/

/-- The three levels of the doubling (`HopfTowerDecomposition.HopfLevel`). -/
abbrev HopfClass : Type := HopfLevel

/-- **F — there are exactly three**, by the cap on the doubling
(`HopfTowerDecomposition.hopfLevel_card`). -/
theorem hopf_class_card : Fintype.card HopfClass = 3 :=
  RET.Architecture.HopfTowerDecomposition.hopfLevel_card

/-! ## The trinaries on the vertices -/

/-- A trinary's vertex. **Convention for the two poles**: `Discrete ↦ D` and `Spectral ↦ S`, the
constructor naming of `CA0Geom.MultiGraph.Vertex` (`D` = Discrete, `S` = Spectral), under which the
discrete trinary sits at the lossy pole and the spectral trinary at the limit-only pole
(`trinaryVertex_poles_by_scope`). No theorem here fixes this orientation: the leg reversal exchanges
`D` and `S`. The values `hopfOf .Discrete = some Eta`, `hopfOf .Spectral = none`,
`levelByStep .Discrete = Eta` and `levelByStep .Spectral = Nu` depend on it (exchanging the poles
exchanges the Discrete and Spectral values); `hopfOf .Bridge = some Nu` and
`levelByStep .Bridge = Sigma` do not. `Bridge ↦ B` is the one non-ambient vertex fixed by reversal
(`trinaryVertex_bridge_is_the_fixed_position`). -/
def trinaryVertex : Trinary → Vertex
  | .Discrete => .D
  | .Bridge => .B
  | .Spectral => .S

/-- **F — distinct trinaries are carried to distinct vertices, none of them the ambient.** -/
theorem trinaryVertex_injective : Function.Injective trinaryVertex := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

theorem trinaryVertex_ne_ambient (t : Trinary) : trinaryVertex t ≠ .A := by
  cases t <;> decide

/-- **F — `Bridge`'s vertex is the one non-ambient vertex whose relating reversal fixes.** -/
theorem trinaryVertex_bridge_is_the_fixed_position (v : Vertex) (hv : v ≠ .A) :
    rev (ends v) = ends v ↔ v = trinaryVertex .Bridge := by
  revert hv; revert v; decide

/-- **F — under the convention, the discrete trinary is at the lossy pole and the spectral trinary at
the limit-only pole** (`ScopeIsIndexedByTheVertex.scopeAt`). -/
theorem trinaryVertex_poles_by_scope :
    scopeAt (trinaryVertex .Discrete) = Scope.lossy ∧
    scopeAt (trinaryVertex .Spectral) = Scope.limitOnly :=
  ⟨RET.Neuro.ScopeIsIndexedByTheVertex.scope_at_each_vertex.1,
   RET.Neuro.ScopeIsIndexedByTheVertex.scope_at_each_vertex.2.2⟩

/-! ## The position landing: `hopfOf` -/

/-- `hopfOf t`: the level landing on `t`'s vertex by its closing address, if one does
(`TheLevelsLandOnTheViews.positionLevel`). -/
noncomputable def hopfOf (t : Trinary) : Option HopfClass := positionLevel (trinaryVertex t)

/-- **F — `hopfOf` is `Eta` at `Discrete`, `Nu` at `Bridge`, and no level at `Spectral`.** -/
theorem hopfOf_values :
    hopfOf .Discrete = some Eta ∧ hopfOf .Bridge = some Nu ∧ hopfOf .Spectral = none :=
  ⟨positionLevel_of positionView_eta, positionLevel_of positionView_nu, positionLevel_S⟩

/-- **F — where `hopfOf` is defined, distinct trinaries have distinct levels.** -/
theorem hopfOf_some_injective {s t : Trinary} {L : HopfClass}
    (hs : hopfOf s = some L) (ht : hopfOf t = some L) : s = t := by
  obtain ⟨hD, hB, hS⟩ := hopfOf_values
  cases s <;> cases t <;>
    simp_all [HopfLevel.eta_ne_nu]

/-! ## The step landing: `levelByStep` -/

theorem exists_stepView (t : Trinary) : ∃ L : HopfClass, stepView L = trinaryVertex t := by
  cases t
  · exact ⟨Eta, stepView_eta⟩
  · exact ⟨HopfLevel.Sigma, stepView_sigma⟩
  · exact ⟨Nu, stepView_nu⟩

/-- `levelByStep t`: the level landing on `t`'s vertex by its step address. -/
noncomputable def levelByStep (t : Trinary) : HopfClass := Classical.choose (exists_stepView t)

theorem stepView_levelByStep (t : Trinary) : stepView (levelByStep t) = trinaryVertex t :=
  Classical.choose_spec (exists_stepView t)

/-- **F — `levelByStep` is `Eta` at `Discrete`, `Sigma` at `Bridge`, `Nu` at `Spectral`.** -/
theorem levelByStep_values :
    levelByStep .Discrete = Eta ∧ levelByStep .Bridge = HopfLevel.Sigma ∧ levelByStep .Spectral = Nu :=
  ⟨stepView_injective ((stepView_levelByStep _).trans stepView_eta.symm),
   stepView_injective ((stepView_levelByStep _).trans stepView_sigma.symm),
   stepView_injective ((stepView_levelByStep _).trans stepView_nu.symm)⟩

/-- **F — `levelByStep` is a bijection.** -/
theorem levelByStep_bijective : Function.Bijective levelByStep := by
  obtain ⟨hD, hB, hS⟩ := levelByStep_values
  refine ⟨fun s t h => trinaryVertex_injective ?_, fun L => ?_⟩
  · rw [← stepView_levelByStep s, ← stepView_levelByStep t, h]
  · rcases HopfLevel.cases L with rfl | rfl | rfl
    · exact ⟨.Discrete, hD⟩
    · exact ⟨.Spectral, hS⟩
    · exact ⟨.Bridge, hB⟩

/-- **F — WHAT THE TWO LANDINGS GIVE ON THE TRINARIES.** At `Discrete` both give `Eta`; at `Bridge`
the step landing gives `Sigma` and the position landing `Nu`; at `Spectral` the step landing gives
`Nu` and the position landing no level. -/
theorem the_landings_on_the_trinaries :
    (levelByStep .Discrete = Eta ∧ hopfOf .Discrete = some Eta) ∧
    (levelByStep .Bridge = HopfLevel.Sigma ∧ hopfOf .Bridge = some Nu) ∧
    (levelByStep .Spectral = Nu ∧ hopfOf .Spectral = none) :=
  ⟨⟨levelByStep_values.1, hopfOf_values.1⟩, ⟨levelByStep_values.2.1, hopfOf_values.2.1⟩,
   ⟨levelByStep_values.2.2, hopfOf_values.2.2⟩⟩

/-! ## The 3×3 role-trinary cells -/

/-- The 9-cell type as the product `Role × Trinary`. -/
abbrev RoleTrinaryCell := Role × Trinary

/-- **F — 9 cells.** -/
theorem role_trinary_cell_card : Fintype.card RoleTrinaryCell = 9 := by decide

/-- `reduce`: a cell's column's level by the step landing. -/
noncomputable def reduce : RoleTrinaryCell → HopfClass := fun rt => levelByStep rt.2

/-- **F — `reduce` is onto.** -/
theorem reduce_surjective : Function.Surjective reduce := by
  intro h
  obtain ⟨t, ht⟩ := levelByStep_bijective.2 h
  exact ⟨(.Object, t), ht⟩

theorem column_card (t : Trinary) :
    (Finset.univ.filter (fun rt : RoleTrinaryCell => rt.2 = t)).card = 3 := by
  revert t; decide

/-- **F — every fibre of `reduce` has three cells, one per role.** -/
theorem reduce_fiber_size (h : HopfClass) :
    (Finset.univ.filter (fun rt : RoleTrinaryCell => reduce rt = h)).card = 3 := by
  obtain ⟨t, ht⟩ := levelByStep_bijective.2 h
  have : (Finset.univ.filter (fun rt : RoleTrinaryCell => reduce rt = h))
      = Finset.univ.filter (fun rt : RoleTrinaryCell => rt.2 = t) := by
    ext rt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, reduce]
    constructor
    · intro hr; exact levelByStep_bijective.1 (hr.trans ht.symm)
    · intro hr; rw [hr, ht]
  rw [this, column_card]

/-- `project`: a cell to its role and its column's level by the step landing. -/
noncomputable def project : RoleTrinaryCell → Role × HopfClass :=
  fun rt => (rt.1, levelByStep rt.2)

/-- **F — `project` is a bijection.** -/
theorem project_bijective : Function.Bijective project :=
  (Equiv.prodCongr (Equiv.refl Role) (Equiv.ofBijective _ levelByStep_bijective)).bijective

/-- **F — 9 cells against 3 levels.** -/
theorem apparent_mismatch :
    Fintype.card RoleTrinaryCell ≠ Fintype.card HopfClass := by
  rw [role_trinary_cell_card, hopf_class_card]; decide

theorem cardinality_difference :
    Fintype.card RoleTrinaryCell - Fintype.card HopfClass = 6 := by
  rw [role_trinary_cell_card, hopf_class_card]

theorem project_preserves_9 : Fintype.card (Role × HopfClass) = 9 := by
  rw [Fintype.card_prod, hopf_class_card]; decide

#print axioms hopf_class_card
#print axioms trinaryVertex_bridge_is_the_fixed_position
#print axioms trinaryVertex_poles_by_scope
#print axioms hopfOf_values
#print axioms hopfOf_some_injective
#print axioms levelByStep_values
#print axioms levelByStep_bijective
#print axioms the_landings_on_the_trinaries
#print axioms reduce_fiber_size
#print axioms project_bijective
#print axioms apparent_mismatch
#print axioms project_preserves_9

end RET.Foundations.GroundedRoutes.P4.RoleTrinaryMatrix
