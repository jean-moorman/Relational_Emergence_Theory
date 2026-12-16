/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheLevelsLandOnTheViews — `stepView` and `positionView`, the two maps from `HopfLevel` to the
  vertices through `EachLiftIsAViewOfTheAmbient.depthTwoReading`: by its step address a level lands
  `Eta ↦ D`, `Nu ↦ S`, `Sigma ↦ B`; by its closing address `Eta ↦ D`, `Nu ↦ B`, `Sigma ↦ A`

**Depth count: code-depth** (ι = 0, `Eta` = 1, `Nu` = 2, `Sigma` = 3; `Nu` is the third level counted
from ι).

## Two addresses of a level

A level at code-depth `k` carries two depth-3 addresses (first doubling the lowest bit):

* its **step address** `levelStep L`, the singleton at the `k`-th doubling — as a number `2 ^ (k − 1)`
  (`addrNum_levelStep`); its unit is that doubling's new unit (`e1`, `e2`, `eL`);
* its **closing address** `levelClosing L`, every bit up to the `k`-th — as a number `2 ^ k − 1 =
  hopfStem k` (`addrNum_levelClosing`).

## Two landings

Each address is read by `depthTwoReading`, the one product-respecting reading that fixes the depth-2
addresses and keeps the four steps apart (`EachLiftIsAViewOfTheAmbient.the_reading_is_forced`), and the
level lands on the vertex whose cell (`ends`) is that reading:

* `stepView` (`stepView_is_forced`: any map with the reading's three properties gives it): `Eta ↦ D`, `Nu ↦ S`, `Sigma ↦ B`, and it agrees with
  `EachLiftIsAViewOfTheAmbient.liftView` (`stepView_agrees_with_liftView`);
* `positionView` (`positionView_is_forced`, likewise): `Eta ↦ D`, `Nu ↦ B`, `Sigma ↦ A`. At `Nu` the closing
  address is the bridge's position `kH = iH · jH`, read as the number `3 = hopfStem 2`
  (`nu_closes_at_the_bridges_position`); at `Sigma` it is the weight-three address, which the reading
  sends to the ambient's cell (`sigma_closes_at_the_ambient`).

## What each landing gives at each position

`what_the_landings_give`: at `D` both give `Eta`; at `B` the step landing gives `Sigma` and the position
landing gives `Nu`; at `S` the step landing gives `Nu` and the position landing gives no level. The
partial inverses `stepLevel` and `positionLevel` record this on the vertices.

0-sorry, standard axioms, no `native_decide`.
-/

import RET.Architecture.HopfTowerDecomposition
import RET.Convergence.EachLiftIsAViewOfTheAmbient

namespace RET.Convergence.TheLevelsLandOnTheViews

open RET.Architecture.HopfTowerDecomposition (HopfLevel)
open RET.Architecture.HopfTowerDecomposition.HopfLevel
open RET.Convergence.EachLiftIsAViewOfTheAmbient (Addr3 addrNum depthTwoReading liftView xor3 xor2
  stepAddr the_reading_is_forced)
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds (ends ends_bijective Cell)
open RET.Convergence.TrinaryIsTheDepthTwoBitAddress (addrOf wt)
open RET.Convergence.ThePositionsAreTheAnticommutingUnits (kH)
open RET.Convergence.HopfStemFromDoublingDepth (hopfStem)
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)

/-! ## §1 — the two addresses of a level -/

/-- The **step address** of a level: the singleton imaginary at its own doubling. -/
def levelStep (L : HopfLevel) : Addr3 :=
  (decide (L.depth = 3), decide (L.depth = 2), decide (L.depth = 1))

/-- The **closing address** of a level: imaginary at every doubling up to its own. -/
def levelClosing (L : HopfLevel) : Addr3 :=
  (decide (3 ≤ L.depth), decide (2 ≤ L.depth), decide (1 ≤ L.depth))

/-- **F — the step address is the number `2 ^ (k − 1)`.** -/
theorem addrNum_levelStep (L : HopfLevel) : addrNum (levelStep L) = 2 ^ (L.depth - 1) := by
  rcases HopfLevel.cases L with rfl | rfl | rfl <;> rfl

/-- **F — the closing address is the number `hopfStem k`.** -/
theorem addrNum_levelClosing (L : HopfLevel) : addrNum (levelClosing L) = hopfStem L.depth := by
  rcases HopfLevel.cases L with rfl | rfl | rfl <;> rfl

/-! ## §2 — the vertex whose cell is a reading -/

/-- The vertex whose cell is a given cell. -/
noncomputable def vertexOfCell (c : Cell) : Vertex := (Equiv.ofBijective ends ends_bijective).symm c

theorem ends_vertexOfCell (c : Cell) : ends (vertexOfCell c) = c :=
  (Equiv.ofBijective ends ends_bijective).apply_symm_apply c

theorem vertexOfCell_eq {c : Cell} {v : Vertex} (h : ends v = c) : vertexOfCell c = v :=
  ends_bijective.1 ((ends_vertexOfCell c).trans h.symm)

/-! ## §3 — the step landing -/

/-- A level lands, **by its step**, on the vertex whose cell is the reading of its step address. -/
noncomputable def stepView (L : HopfLevel) : Vertex := vertexOfCell (depthTwoReading (levelStep L))

/-- **F — the step landing is forced.** A map `F` on the depth-3 addresses that respects the bitwise
sum, fixes the depth-2 addresses and keeps the four steps apart lands each level, by its step address, on
`stepView` (through `EachLiftIsAViewOfTheAmbient.the_reading_is_forced`). -/
theorem stepView_is_forced (F : Addr3 → Cell)
    (hF : ∀ a b : Addr3, F (xor3 a b) = xor2 (F a) (F b))
    (hfix : ∀ c : Cell, F (false, c.1, c.2) = c)
    (hinj : Function.Injective (fun k => F (stepAddr k))) :
    (fun L => vertexOfCell (F (levelStep L))) = stepView := by
  rw [the_reading_is_forced F hF hfix hinj]; rfl

theorem stepView_eta : stepView Eta = Vertex.D := vertexOfCell_eq (by decide)
theorem stepView_nu : stepView Nu = Vertex.S := vertexOfCell_eq (by decide)
theorem stepView_sigma : stepView Sigma = Vertex.B := vertexOfCell_eq (by decide)

/-- **F — the step landing is `EachLiftIsAViewOfTheAmbient.liftView` at the three lifts.** -/
theorem stepView_agrees_with_liftView :
    stepView Eta = liftView .eta ∧ stepView Nu = liftView .nu ∧ stepView Sigma = liftView .sigma :=
  ⟨stepView_eta, stepView_nu, stepView_sigma⟩

/-! ## §4 — the position landing -/

/-- A level lands, **by its closing**, on the vertex whose cell is the reading of its closing
address. -/
noncomputable def positionView (L : HopfLevel) : Vertex :=
  vertexOfCell (depthTwoReading (levelClosing L))

/-- **F — the position landing is forced**, by the same three properties of the reading. -/
theorem positionView_is_forced (F : Addr3 → Cell)
    (hF : ∀ a b : Addr3, F (xor3 a b) = xor2 (F a) (F b))
    (hfix : ∀ c : Cell, F (false, c.1, c.2) = c)
    (hinj : Function.Injective (fun k => F (stepAddr k))) :
    (fun L => vertexOfCell (F (levelClosing L))) = positionView := by
  rw [the_reading_is_forced F hF hfix hinj]; rfl

theorem positionView_eta : positionView Eta = Vertex.D := vertexOfCell_eq (by decide)
theorem positionView_nu : positionView Nu = Vertex.B := vertexOfCell_eq (by decide)
theorem positionView_sigma : positionView Sigma = Vertex.A := vertexOfCell_eq (by decide)

/-- **F — `Nu` closes at the bridge's position.** Its closing address is the depth-2 address of the
bridge's cell carried as an old half, the bridge's position is `kH = iH · jH`, and the address reads as
the number `3 = hopfStem 2`. -/
theorem nu_closes_at_the_bridges_position :
    levelClosing Nu = (false, (ends Vertex.B).1, (ends Vertex.B).2) ∧
    addrOf (ends Vertex.B) = kH ∧ kH = RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.iH *
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.jH ∧
    addrNum (levelClosing Nu) = hopfStem Nu.depth := by
  refine ⟨by decide, by decide, rfl, addrNum_levelClosing Nu⟩

/-- **F — `Sigma` closes at the ambient.** Its closing address has weight three, and the depth-2
reading sends exactly the null and the weight-three addresses to the ambient's cell. -/
theorem sigma_closes_at_the_ambient :
    wt (levelClosing Sigma) = 3 ∧ depthTwoReading (levelClosing Sigma) = ends Vertex.A :=
  ⟨by decide, by decide⟩

/-! ## §5 — what the two landings give at each position -/

/-- **F — WHAT THE LANDINGS GIVE.** At `D` both landings give `Eta`; at `B` the step landing gives
`Sigma` and the position landing `Nu`; at `S` the step landing gives `Nu` and no level lands by its
closing. -/
theorem what_the_landings_give :
    (stepView Eta = Vertex.D ∧ positionView Eta = Vertex.D) ∧
    (stepView Sigma = Vertex.B ∧ positionView Nu = Vertex.B) ∧
    (stepView Nu = Vertex.S ∧ ∀ L, positionView L ≠ Vertex.S) := by
  refine ⟨⟨stepView_eta, positionView_eta⟩, ⟨stepView_sigma, positionView_nu⟩,
    ⟨stepView_nu, fun L => ?_⟩⟩
  rcases HopfLevel.cases L with rfl | rfl | rfl
  · rw [positionView_eta]; decide
  · rw [positionView_nu]; decide
  · rw [positionView_sigma]; decide

/-- **F — the step landing is injective and misses the ambient.** -/
theorem stepView_injective : Function.Injective stepView := by
  intro L M h
  rcases HopfLevel.cases L with rfl | rfl | rfl <;> rcases HopfLevel.cases M with rfl | rfl | rfl <;>
    first
    | rfl
    | (simp only [stepView_eta, stepView_nu, stepView_sigma] at h; exact absurd h (by decide))

theorem stepView_ne_ambient (L : HopfLevel) : stepView L ≠ Vertex.A := by
  rcases HopfLevel.cases L with rfl | rfl | rfl
  · rw [stepView_eta]; decide
  · rw [stepView_nu]; decide
  · rw [stepView_sigma]; decide

/-- **F — the position landing is injective.** -/
theorem positionView_injective : Function.Injective positionView := by
  intro L M h
  rcases HopfLevel.cases L with rfl | rfl | rfl <;> rcases HopfLevel.cases M with rfl | rfl | rfl <;>
    first
    | rfl
    | (simp only [positionView_eta, positionView_nu, positionView_sigma] at h;
       exact absurd h (by decide))

/-! ## §6 — the levels landing at a vertex -/

open Classical in
/-- The level landing at a vertex by its step, if one does. -/
noncomputable def stepLevel (v : Vertex) : Option HopfLevel :=
  if h : ∃ L, stepView L = v then some (Classical.choose h) else none

open Classical in
/-- The level landing at a vertex by its closing, if one does. -/
noncomputable def positionLevel (v : Vertex) : Option HopfLevel :=
  if h : ∃ L, positionView L = v then some (Classical.choose h) else none

theorem stepLevel_of {L : HopfLevel} {v : Vertex} (h : stepView L = v) : stepLevel v = some L := by
  have hex : ∃ M, stepView M = v := ⟨L, h⟩
  rw [stepLevel, dif_pos hex]
  exact congrArg some (stepView_injective ((Classical.choose_spec hex).trans h.symm))

theorem positionLevel_of {L : HopfLevel} {v : Vertex} (h : positionView L = v) :
    positionLevel v = some L := by
  have hex : ∃ M, positionView M = v := ⟨L, h⟩
  rw [positionLevel, dif_pos hex]
  exact congrArg some (positionView_injective ((Classical.choose_spec hex).trans h.symm))

theorem positionLevel_S : positionLevel Vertex.S = none := by
  rw [positionLevel, dif_neg]
  rintro ⟨L, hL⟩
  exact what_the_landings_give.2.2.2 L hL

/-- **F — the two partial inverses at the three positions.** -/
theorem the_levels_at_the_positions :
    (stepLevel Vertex.D = some Eta ∧ positionLevel Vertex.D = some Eta) ∧
    (stepLevel Vertex.B = some HopfLevel.Sigma ∧ positionLevel Vertex.B = some Nu) ∧
    (stepLevel Vertex.S = some Nu ∧ positionLevel Vertex.S = none) :=
  ⟨⟨stepLevel_of stepView_eta, positionLevel_of positionView_eta⟩,
   ⟨stepLevel_of stepView_sigma, positionLevel_of positionView_nu⟩,
   ⟨stepLevel_of stepView_nu, positionLevel_S⟩⟩

/-! ## §7 — capstone -/

/-- **F (capstone) — the levels land on the vertices by their steps and by their closings.**
(i) Any map on the depth-3 addresses respecting the bitwise sum, fixing the depth-2 addresses and
keeping the four steps apart gives both landings. (ii) By the step `Eta ↦ D`, `Nu ↦ S`,
`Sigma ↦ B`, which is `liftView`. (iii) By the closing `Eta ↦ D`, `Nu ↦ B`, `Sigma ↦ A`; `Nu`'s closing
address is the bridge's position `kH`, the number `hopfStem 2`. (iv) At the three positions: `D` carries
`Eta` in both; `B` carries `Sigma` by step and `Nu` by closing; `S` carries `Nu` by step and no level by
closing. -/
theorem the_levels_land_on_the_views :
    (∀ F : Addr3 → Cell, (∀ a b, F (xor3 a b) = xor2 (F a) (F b)) →
      (∀ c : Cell, F (false, c.1, c.2) = c) → Function.Injective (fun k => F (stepAddr k)) →
      (fun L => vertexOfCell (F (levelStep L))) = stepView ∧
      (fun L => vertexOfCell (F (levelClosing L))) = positionView) ∧
    (stepView Eta = liftView .eta ∧ stepView Nu = liftView .nu ∧ stepView Sigma = liftView .sigma) ∧
    (positionView Eta = Vertex.D ∧ positionView Nu = Vertex.B ∧ positionView Sigma = Vertex.A) ∧
    (addrOf (ends Vertex.B) = kH ∧ addrNum (levelClosing Nu) = hopfStem Nu.depth) ∧
    ((stepLevel Vertex.D = some Eta ∧ positionLevel Vertex.D = some Eta) ∧
      (stepLevel Vertex.B = some HopfLevel.Sigma ∧ positionLevel Vertex.B = some Nu) ∧
      (stepLevel Vertex.S = some Nu ∧ positionLevel Vertex.S = none)) :=
  ⟨fun F hF hfix hinj => ⟨stepView_is_forced F hF hfix hinj, positionView_is_forced F hF hfix hinj⟩,
   stepView_agrees_with_liftView,
   ⟨positionView_eta, positionView_nu, positionView_sigma⟩,
   ⟨nu_closes_at_the_bridges_position.2.1, nu_closes_at_the_bridges_position.2.2.2⟩,
   the_levels_at_the_positions⟩

#print axioms stepView_is_forced
#print axioms positionView_is_forced
#print axioms stepView_agrees_with_liftView
#print axioms nu_closes_at_the_bridges_position
#print axioms sigma_closes_at_the_ambient
#print axioms what_the_landings_give
#print axioms the_levels_at_the_positions
#print axioms the_levels_land_on_the_views

end RET.Convergence.TheLevelsLandOnTheViews
