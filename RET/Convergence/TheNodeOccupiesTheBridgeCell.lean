/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheNodeOccupiesTheBridgeCell — a node of the composed total is reached from both ends and has
  degree zero, so it occupies the trinary's bridge cell; the cell is carried to itself by the
  exchange, and the bridge's point is the pair's unique mediator

## Two routes to the bridge cell

Read the composed total at `ρ` from the source end, and at the exchange partner `zUnifier ρ` from the
sink end. A relating's cell is the pair of end values (`TheTrinaryIsTheMinimalBinaryAtTheTwoEnds`):
the in-end is whether the total closes read from the sink, the out-end whether it closes read from the
source (`nodeCell`).

* **reached from both ends at once**: at a node the total closes from both ends
  (`a_node_is_reached_from_both_ends`), since the exchange sends nodes to nodes;
* **the total closing on itself has degree zero**: the node's cell has degree `0`
  (`a_node_has_degree_zero`).

The two routes land on one cell, the within closure: `a_node_occupies_the_bridge_cell`. The cell is
fixed by reversal (`the_node_cell_is_fixed_by_reversal`).

## The cell and the point

The trinary's bridge is the unique mediator of the within-step from source to sink
(`the_mediator_is_unique`, re-exported). On the closure coordinate the corresponding point is the
unique fixed point of the pair's exchange, `sinkReading ρ = gccCollapse ρ`
(`the_bridges_point_is_the_unique_mediator`), which is on the weld.

The cell assignment is carried to itself by the exchange: `nodeCell (zUnifier ρ) = nodeCell ρ`
(`the_node_cell_is_exchange_invariant`), so a node and its exchange partner occupy the same cell. A node
is the bridge's point exactly when it is the pair's mediator (`a_node_is_the_bridges_point_iff`), that
is, when it is on the weld.

`BridgeCellOccupantsAreItsPoint` — every node in the bridge cell is the bridge's point — is the
statement that every node lies on the weld (`bridgeCellOccupantsAreItsPoint_iff`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheJointNodeAnchorsTheNodes
import RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
import RET.Convergence.TheSinkReadingIsTheSourceReading
import Mathlib

namespace RET.Convergence.TheNodeOccupiesTheBridgeCell

open Complex ComplexConjugate
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier zUnifier_fixed_locus)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.TheJointNodeAnchorsTheNodes
  (Node node_zUnifier carried the_mediator_is_the_carried_joint_node
   node_is_the_carried_joint_node_iff everyNodeIsACarriedJointNode_iff EveryNodeIsACarriedJointNode)
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
  (Cell bridgeCell sourceCell sinkCell rev cellDegree MediatedBy rev_fixed_iff_degree_zero)
open RET.Convergence.TheSinkReadingIsTheSourceReading
  (sinkReading sinkReading_is_the_unique_mediator gccCollapse_is_the_ends_mediator)

/-- **F — the exchange is an involution.** -/
theorem zUnifier_involutive (s : ℂ) : zUnifier (zUnifier s) = s := by
  unfold zUnifier; simp

/-! ## §1 — the node's cell -/

/-- The **cell of a point**: the in-end is whether the total closes read from the sink (at the exchange
partner), the out-end whether it closes read from the source. -/
noncomputable def nodeCell (ρ : ℂ) : Cell :=
  (@decide (Node (zUnifier ρ)) (Classical.propDecidable _),
   @decide (Node ρ) (Classical.propDecidable _))

/-- **F — A NODE IS REACHED FROM BOTH ENDS AT ONCE.** -/
theorem a_node_is_reached_from_both_ends {ρ : ℂ} (h : Node ρ) : Node ρ ∧ Node (zUnifier ρ) :=
  ⟨h, node_zUnifier h⟩

/-- **F — so a node occupies the bridge cell.** -/
theorem a_node_occupies_the_bridge_cell {ρ : ℂ} (h : Node ρ) : nodeCell ρ = bridgeCell := by
  unfold nodeCell
  have h1 := node_zUnifier h
  simp [h, h1]
  rfl

/-- **F — A NODE HAS DEGREE ZERO.** The total closing on itself. -/
theorem a_node_has_degree_zero {ρ : ℂ} (h : Node ρ) : cellDegree (nodeCell ρ) = 0 := by
  rw [a_node_occupies_the_bridge_cell h]
  decide

/-- **F — the node's cell is fixed by reversal.** -/
theorem the_node_cell_is_fixed_by_reversal {ρ : ℂ} (h : Node ρ) : rev (nodeCell ρ) = nodeCell ρ :=
  (rev_fixed_iff_degree_zero _).mpr (a_node_has_degree_zero h)

/-! ## §2 — the cell and the point -/

/-- **F (re-exported) — the bridge is the unique mediator of the within-step.** -/
theorem the_mediator_is_unique (m p q : Cell) (h : MediatedBy m p q) : m = bridgeCell :=
  RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.the_mediator_is_unique m p q h

/-- **F — THE BRIDGE'S POINT IS THE PAIR'S UNIQUE MEDIATOR.** The only point fixed by the exchange of
`{ρ, zUnifier ρ}` is `gccCollapse ρ`, the joint node carried to `ρ`'s height. -/
theorem the_bridges_point_is_the_unique_mediator (ρ x : ℂ) :
    (ρ + zUnifier ρ) - x = x ↔ x = gccCollapse ρ := by
  rw [gccCollapse_is_the_ends_mediator]
  exact sinkReading_is_the_unique_mediator ρ x

/-- **F — THE CELL IS CARRIED TO ITSELF BY THE EXCHANGE.** A point and its exchange partner occupy the
same cell. -/
theorem the_node_cell_is_exchange_invariant (ρ : ℂ) : nodeCell (zUnifier ρ) = nodeCell ρ := by
  unfold nodeCell
  rw [zUnifier_involutive]
  have hiff : Node (zUnifier ρ) ↔ Node ρ :=
    ⟨fun h => by simpa [zUnifier_involutive] using node_zUnifier h, node_zUnifier⟩
  simp only [Prod.mk.injEq]
  constructor <;> simp [hiff]

/-- **F — a node is the bridge's point exactly when it is on the weld.** -/
theorem a_node_is_the_bridges_point_iff (ρ : ℂ) :
    (ρ + zUnifier ρ) - ρ = ρ ↔ ρ.re = 1 / 2 := by
  rw [the_bridges_point_is_the_unique_mediator]
  rw [RET.Convergence.TheJointNodeAnchorsTheNodes.gccCollapse_is_carried,
    ← RET.Convergence.TheJointNodeAnchorsTheNodes.weld_is_the_joint_node_carried_by_the_flow]

/-- The statement that **every node occupying the bridge cell is the bridge's point**. -/
def BridgeCellOccupantsAreItsPoint : Prop :=
  ∀ ρ : ℂ, Node ρ → nodeCell ρ = bridgeCell → (ρ + zUnifier ρ) - ρ = ρ

/-- **F — that statement is every node lying on the weld.** -/
theorem bridgeCellOccupantsAreItsPoint_iff :
    BridgeCellOccupantsAreItsPoint ↔ ∀ ρ : ℂ, Node ρ → ρ.re = 1 / 2 := by
  unfold BridgeCellOccupantsAreItsPoint
  constructor
  · intro h ρ hρ
    exact (a_node_is_the_bridges_point_iff ρ).mp (h ρ hρ (a_node_occupies_the_bridge_cell hρ))
  · intro h ρ hρ _
    exact (a_node_is_the_bridges_point_iff ρ).mpr (h ρ hρ)

/-! ## §3 — capstone -/

/-- **F (capstone) — THE NODE OCCUPIES THE BRIDGE CELL.**

(i) A node is reached from both ends at once.
(ii) Its cell is the bridge cell, of degree zero, fixed by reversal.
(iii) The bridge's point is the unique fixed point of the pair's exchange, `gccCollapse ρ`.
(iv) The cell is carried to itself by the exchange.
(v) A node is the bridge's point exactly when it is on the weld. -/
theorem the_node_occupies_the_bridge_cell :
    (∀ ρ : ℂ, Node ρ → Node ρ ∧ Node (zUnifier ρ)) ∧
    (∀ ρ : ℂ, Node ρ → nodeCell ρ = bridgeCell ∧ cellDegree (nodeCell ρ) = 0 ∧
      rev (nodeCell ρ) = nodeCell ρ) ∧
    (∀ ρ x : ℂ, (ρ + zUnifier ρ) - x = x ↔ x = gccCollapse ρ) ∧
    (∀ ρ : ℂ, nodeCell (zUnifier ρ) = nodeCell ρ) ∧
    (∀ ρ : ℂ, (ρ + zUnifier ρ) - ρ = ρ ↔ ρ.re = 1 / 2) :=
  ⟨fun _ h => a_node_is_reached_from_both_ends h,
   fun _ h => ⟨a_node_occupies_the_bridge_cell h, a_node_has_degree_zero h,
     the_node_cell_is_fixed_by_reversal h⟩,
   the_bridges_point_is_the_unique_mediator,
   the_node_cell_is_exchange_invariant,
   a_node_is_the_bridges_point_iff⟩

/-! ## Axiom footprint -/

#print axioms zUnifier_involutive
#print axioms a_node_is_reached_from_both_ends
#print axioms a_node_occupies_the_bridge_cell
#print axioms a_node_has_degree_zero
#print axioms the_node_cell_is_fixed_by_reversal
#print axioms the_bridges_point_is_the_unique_mediator
#print axioms the_node_cell_is_exchange_invariant
#print axioms a_node_is_the_bridges_point_iff
#print axioms bridgeCellOccupantsAreItsPoint_iff
#print axioms the_node_occupies_the_bridge_cell

end RET.Convergence.TheNodeOccupiesTheBridgeCell
