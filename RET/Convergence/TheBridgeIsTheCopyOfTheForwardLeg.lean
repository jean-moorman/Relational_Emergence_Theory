/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheBridgeIsTheCopyOfTheForwardLeg — in the doubling's coordinates `D`'s position is the first
  level's new unit carried as an old half and `S`'s is the second level's new unit; `D`'s times
  `S`'s is the doubling's copy of `D`'s position, which is `B`'s, and `S`'s times `D`'s is the
  doubling's reversal of it, minus `B`'s; conjugation carries the first order to the second; the
  doubling puts `D` before `S`, and the traversal the forward leg before the return

## §1 — the positions in the doubling's coordinates

`oneR` is defined as `⟨1, 0⟩ : CD ℝ`, the unit of the first doubling over `ℝ`, and it is a left unit
(`oneR_mul`). `atView D 1 = ⟨⟨0, 1⟩, 0⟩`, `atView S 1 = ⟨0, oneR⟩` and `atView B 1 = ⟨0, ⟨0, 1⟩⟩`
(`the_positions_in_the_doublings_coordinates`).

## §2 — the copy, the reversal, and their exchange

`atView D 1 * atView S 1 = atView B 1` is `TheDoublingProductIsForced.cd_copy` at `D`'s position
(`the_bridge_is_the_copy_of_D_onto_S`), and `atView S 1 * atView D 1 = -(atView B 1)` is
`TheDoublingProductIsForced.cd_reverses` at `D`'s position, `conj ⟨0, 1⟩ = ⟨0, -1⟩`
(`the_other_order_is_the_reversal_of_D`). These two statements are those of
`TheCarryIsSplitAtTheCollapsesWeld.the_legs_compose_to_the_bridge` and
`the_legs_compose_to_the_bridge_in_either_order`, which are proved there coordinate by coordinate;
what is added is that, with the positions in the doubling's coordinates, they are the
doubling's copy and reversal laws at `D`'s position. Both laws are stated for the doubling product
as it is written, `⟨a, 0⟩⟨0, 1⟩ = ⟨0, a⟩`. Conjugation, which reverses products
(`ThePositionsAreTheAnticommutingUnits.conj_reverses_products`), carries
`atView D 1 * atView S 1` to `atView S 1 * atView D 1` (`the_reversal_exchanges_the_two_orders`);
so for the product with its factors exchanged, the forward-first value is the conjugate of the
forward-first value here.

## §3 — the order

`EachLiftIsAViewOfTheAmbient.liftView` sends the first lift to `D` and the second to `S`, and the
first lift's doubling depth is the lower; it is the only map sending each level to the vertex whose
cell is the reading of its step (`EachLiftIsAViewOfTheAmbient.liftView_is_forced`). The leg after
the forward leg is the return leg (`TheTwoLegsAreTheMinimalBinary.the_leg_after_the_forward_leg`)
(`D_precedes_S_in_the_doubling_and_the_traversal`). The forward leg is carried at `D`'s position and
the return leg at `S`'s by the definition of
`TheGranularCouplingCarriesTheLegsOnTheirPositions.carriedLegs`.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheDoublingProductIsForced
import RET.Convergence.TheCarryIsSplitAtTheCollapsesWeld
import RET.Convergence.EachLiftIsAViewOfTheAmbient

namespace RET.Convergence.TheBridgeIsTheCopyOfTheForwardLeg

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  (CD conj re_mul im_mul)
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Convergence.TheDoublingProductIsForced (cd_copy cd_reverses)
open RET.Convergence.TheViewsContentsComposeOnTheirPositions (atView)
open RET.Convergence.ThePositionsAreTheAnticommutingUnits (realStarConj conj_CD conjR)
open RET.Convergence.EachLiftIsAViewOfTheAmbient (liftView)
open RET.Convergence.HopfTowerIsTheDoublingDepth (depth)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)

/-! ## §1 — the positions in the doubling's coordinates -/

/-- The unit of the first doubling over `ℝ`, `⟨1, 0⟩ : CD ℝ`. -/
def oneR : CD ℝ := ⟨1, 0⟩

/-- **F — `oneR` is a left unit.** -/
theorem oneR_mul (a : CD ℝ) : oneR * a = a :=
  CD.ext (by simp [oneR, re_mul, conjR]) (by simp [oneR, im_mul, conjR])

/-- **F — the positions of `D`, `S` and `B` in the doubling's coordinates**: `D`'s is the first
level's new unit carried as an old half, `S`'s is the second level's new unit `⟨0, 1⟩`, and `B`'s is
`D`'s carried into the new half. -/
theorem the_positions_in_the_doublings_coordinates :
    atView Vertex.D 1 = (⟨⟨0, 1⟩, 0⟩ : CD (CD ℝ)) ∧
    atView Vertex.S 1 = (⟨0, oneR⟩ : CD (CD ℝ)) ∧
    atView Vertex.B 1 = (⟨0, ⟨0, 1⟩⟩ : CD (CD ℝ)) := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

/-! ## §2 — the copy, the reversal, and their exchange -/

/-- **F — `D`'s position times `S`'s is the doubling's copy of `D`'s position, which is `B`'s**
(`TheDoublingProductIsForced.cd_copy` at `D`'s position). The statement is
`TheCarryIsSplitAtTheCollapsesWeld.the_legs_compose_to_the_bridge`'s; the proof is the copy law. -/
theorem the_bridge_is_the_copy_of_D_onto_S :
    atView Vertex.D 1 * atView Vertex.S 1 = atView Vertex.B 1 := by
  obtain ⟨hD, hS, hB⟩ := the_positions_in_the_doublings_coordinates
  rw [hD, hS, hB]; exact cd_copy oneR oneR_mul _

/-- **F — `S`'s position times `D`'s is the doubling's reversal of `D`'s position, which is minus
`B`'s** (`TheDoublingProductIsForced.cd_reverses` at `D`'s position). The statement is
`TheCarryIsSplitAtTheCollapsesWeld.the_legs_compose_to_the_bridge_in_either_order`'s; the proof is
the reversal law. -/
theorem the_other_order_is_the_reversal_of_D :
    atView Vertex.S 1 * atView Vertex.D 1 = -(atView Vertex.B 1) := by
  obtain ⟨hD, hS, hB⟩ := the_positions_in_the_doublings_coordinates
  rw [hD, hS, hB, cd_reverses oneR oneR_mul]
  refine CD.ext (by simp) (CD.ext ?_ ?_) <;> simp [conj_CD, conjR]

/-- **F — THE REVERSAL EXCHANGES THE TWO ORDERS**: conjugation, which reverses products
(`ThePositionsAreTheAnticommutingUnits.conj_reverses_products`), carries `D`'s position times `S`'s
to `S`'s times `D`'s. -/
theorem the_reversal_exchanges_the_two_orders :
    conj (atView Vertex.D 1 * atView Vertex.S 1) = atView Vertex.S 1 * atView Vertex.D 1 := by
  rw [RET.Convergence.ThePositionsAreTheAnticommutingUnits.conj_reverses_products conjR]
  obtain ⟨hD, hS, -⟩ := the_positions_in_the_doublings_coordinates
  rw [hD, hS]
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp [RET.Convergence.ThePositionsAreTheAnticommutingUnits.conj_CDCD, conj_CD, conjR, re_mul,
      im_mul, oneR]

/-! ## §3 — the order -/

/-- **F — the doubling puts `D` before `S`, and the traversal the forward leg before the return**:
the first lift lands on `D` and the second on `S`, the first at the lower doubling depth; and the
leg after the forward leg is the return leg. -/
theorem D_precedes_S_in_the_doubling_and_the_traversal :
    (liftView .eta = Vertex.D ∧ liftView .nu = Vertex.S ∧ depth .eta < depth .nu) ∧
    (∀ l : Leg, l.departure = Leg.forward.arrival ↔ l = .back) :=
  ⟨⟨rfl, rfl, by decide⟩,
    RET.Philosophy.TheTwoLegsAreTheMinimalBinary.the_leg_after_the_forward_leg⟩

/-! ## §4 — capstone -/

/-- **F (capstone) — the bridge is the copy of the forward leg's position.**
(i) In the doubling's coordinates `D`'s position is `⟨⟨0, 1⟩, 0⟩`, `S`'s `⟨0, oneR⟩` and `B`'s
`⟨0, ⟨0, 1⟩⟩`.
(ii) `D`'s position times `S`'s is `B`'s and `S`'s times `D`'s is minus `B`'s, and conjugation
carries the first to the second.
(iii) The first lift lands on `D` and the second on `S`, the first at the lower doubling depth; the
leg after the forward leg is the return leg. The statements in (ii) are those of
`TheCarryIsSplitAtTheCollapsesWeld.the_legs_compose_to_the_bridge` and
`the_legs_compose_to_the_bridge_in_either_order`, proved here by the doubling's copy and reversal
laws. -/
theorem the_bridge_is_the_copy_of_the_forward_leg :
    (atView Vertex.D 1 = (⟨⟨0, 1⟩, 0⟩ : CD (CD ℝ)) ∧
      atView Vertex.S 1 = (⟨0, oneR⟩ : CD (CD ℝ)) ∧
      atView Vertex.B 1 = (⟨0, ⟨0, 1⟩⟩ : CD (CD ℝ))) ∧
    atView Vertex.D 1 * atView Vertex.S 1 = atView Vertex.B 1 ∧
    atView Vertex.S 1 * atView Vertex.D 1 = -(atView Vertex.B 1) ∧
    conj (atView Vertex.D 1 * atView Vertex.S 1) = atView Vertex.S 1 * atView Vertex.D 1 ∧
    ((liftView .eta = Vertex.D ∧ liftView .nu = Vertex.S ∧ depth .eta < depth .nu) ∧
      (∀ l : Leg, l.departure = Leg.forward.arrival ↔ l = .back)) :=
  ⟨the_positions_in_the_doublings_coordinates, the_bridge_is_the_copy_of_D_onto_S,
   the_other_order_is_the_reversal_of_D, the_reversal_exchanges_the_two_orders,
   D_precedes_S_in_the_doubling_and_the_traversal⟩

/-! ## Axiom footprint -/

#print axioms oneR_mul
#print axioms the_positions_in_the_doublings_coordinates
#print axioms the_bridge_is_the_copy_of_D_onto_S
#print axioms the_other_order_is_the_reversal_of_D
#print axioms the_reversal_exchanges_the_two_orders
#print axioms D_precedes_S_in_the_doubling_and_the_traversal
#print axioms the_bridge_is_the_copy_of_the_forward_leg

end RET.Convergence.TheBridgeIsTheCopyOfTheForwardLeg
