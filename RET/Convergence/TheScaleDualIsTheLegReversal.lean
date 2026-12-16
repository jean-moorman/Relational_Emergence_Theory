/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheScaleDualIsTheLegReversal — the negation `projectionDual s = −s` on the scale ruler is the
  reversal of the arrow's two legs: a leg's cell has degree `±1`, the leg's sign; the leg swap is the
  cell reversal, which negates the degree; on the corners of the closure cycle the dual is the leg swap
  and keeps the address, so it negates the signed displacement from the half; and recentred on the half
  that negation is `σ ↦ 1 − σ`

## §1 — the legs on the cells, and their degrees

`TheTrinaryIsTheMinimalBinaryAtTheTwoEnds` carries each leg to a cell (`legCell`): the forward leg to
the cell with in-end at Nothing, the return leg to the cell with out-end at Nothing. The two pole
vertices are carried to the two leg cells (`legVertex`, `ends_legVertex`), and the trinary's one
exchange `D ↔ S` (`TheTrinarysOnlyExchangeIsTheReversal.trinaryExchange`) moves the pole of a leg to the
pole of the swapped leg (`trinaryExchange_legVertex`). Since the exchange reverses every relating
(`the_exchange_reverses_every_relating`),

  > **`legCell_legSwap`** — `legCell (legSwap l) = rev (legCell l)`,

derived through the exchange (`legCell_legSwap_through_the_exchange`) and also by cases. A leg cell's
degree is the leg's sign, `+1` forward and `−1` return (`cellDegree_legCell`). Reversal negates degree
(`rev_degree`), and negation of a real number is `projectionDual`, so

  > **`cellDegree_rev_is_projectionDual`** — `cellDegree (rev c) = projectionDual (cellDegree c)`,
  > **`legSignR_legSwap`** — `legSignR (legSwap l) = projectionDual (legSignR l)`.

**The negation is forced by the swap.** A linear map of the ruler carrying the forward leg's sign to
the return leg's is `projectionDual` (`the_leg_swap_on_the_ruler_is_projectionDual`); a scalar `a`
carries every leg's sign to its swapped leg's sign exactly when multiplication by `a` is
`projectionDual` (`scalar_swaps_the_signs_iff`).

## §2 — on the corners of the closure cycle

A corner's position on `ℂ` (`TheClosureCycleActsOnThePlane.E`) has depth `½ + ε · addr c`, with `ε`
the sign of the corner's leg. So its **signed displacement** from the half is the leg sign times the
address (`signedDisp_eq`), which is the leg cell's degree times the address (`signedDisp_eq_degree`).
The dual swaps the leg (`cornerLeg_dualOp`) and keeps the address (`dualOp_preserves_addr`), so it
negates the signed displacement:

  > **`signedDisp_dualOp`** — `(E (dualOp c) t).re − ½ = projectionDual ((E c t).re − ½)`,

derived from the chain `cornerLeg_dualOp → legCell_legSwap → rev_degree`, and agreeing with the shipped
`dual_equivariant` (`signedDisp_dualOp_from_the_plane`). On the family's address of the leg-read
parameter the dual is again `projectionDual` (`jaddr_legParam_dualOp`).

## §3 — recentred on the half

`projectionDual s = feScale (s + ½) − ½` (`MacroMicroDualSecondRoute`, re-exported as
`projectionDual_is_feScale_recentred`). So the dual acts on the corner's depth as `feScale σ = 1 − σ`
(`depth_dualOp_is_feScale`).

## §4 — the two order-two groups

The trinary's symmetries (`TheTrinarysOnlyExchangeIsTheReversal.symmetries`) and the legs' permutation
group both have two elements; an isomorphism between them exists, and every one sends the exchange to
the leg swap (`symmetries_iso_legs_sends_the_exchange_to_the_swap`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheClosureCycleActsOnThePlane
import RET.Convergence.TheTrinarysOnlyExchangeIsTheReversal
import RET.Foundations.GroundedRoutes.Correspondences.MacroMicroDualSecondRoute
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheScaleDualIsTheLegReversal

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg leg_card)
open RET.Convergence.TheLegsForceTheDoubling (legSwap legSwapPerm legSwapPerm_ne_one perm_leg_card)
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
  (Cell rev legCell cellDegree ends sourceCell sinkCell)
open RET.Convergence.TheTrinarysOnlyExchangeIsTheReversal
  (trinaryExchange rev_degree the_exchange_reverses_every_relating the_exchange_induces_the_scope_dual
   symmetries symmetries_card respects_iff the_exchange_is_not_the_identity)
open RET.Foundations.GroundedRoutes.Correspondences.MacroMicroProjectionOffset
  (projectionDual projectionDual_involutive self_dual_iff_unit linear_involution_is_dual)
open RET.Foundations.GroundedRoutes.Correspondences.MacroMicroDualSecondRoute
  (macroMicroDual_is_rh_reflection_recentered rh_reflection_is_macroMicroDual_recentered)
open RET.Convergence.RHConverterFixedPointAssembly (feScale)
open RET.Convergence.JitterbugHalfSystolePassage (Corner dualOp)
open RET.Convergence.ClosureCycleIsRegisterTyped (addr dualOp_preserves_addr)
open RET.Convergence.TheCornersAreTheLegPresentations (cornerLeg cornerLeg_dualOp legParam legParam_dualOp)
open RET.Convergence.TheClosureCycleActsOnThePlane (E legSignR dual_equivariant planeLegSwitch)
open RET.Convergence.TheJitterbugsMirrorFixesTheEquilibrium (jaddr the_involution_is_negation)
open RET.Neuro.ScopeIsIndexedByTheVertex (scopeAt)
open RET.Neuro.DualScopeIsTheRegisterExchange (dualScope)

/-! ## §1 — the legs on the cells, and their degrees -/

/-- The pole vertex each leg's cell belongs to: the forward leg's at `D`, the return leg's at `S`. -/
def legVertex : Leg → Vertex
  | .forward => .D
  | .back => .S

/-- **F — the pole of a leg carries that leg's cell.** -/
theorem ends_legVertex (l : Leg) : ends (legVertex l) = legCell l := by
  cases l <;> rfl

/-- **F — the exchange moves the pole of a leg to the pole of the swapped leg.** -/
theorem trinaryExchange_legVertex (l : Leg) : trinaryExchange (legVertex l) = legVertex (legSwap l) := by
  cases l <;> decide

/-- **F — the leg swap is the cell reversal, through the exchange.** The swapped leg's cell is the
cell at the exchanged pole, and the exchange reverses every relating. -/
theorem legCell_legSwap_through_the_exchange (l : Leg) : legCell (legSwap l) = rev (legCell l) := by
  rw [← ends_legVertex, ← trinaryExchange_legVertex, the_exchange_reverses_every_relating,
    ends_legVertex]

/-- **F — THE LEG SWAP IS THE CELL REVERSAL.** -/
theorem legCell_legSwap (l : Leg) : legCell (legSwap l) = rev (legCell l) :=
  legCell_legSwap_through_the_exchange l

/-- **F — on the poles, the exchange induces the scope dual, leg by leg.** -/
theorem scopeAt_legVertex_legSwap (l : Leg) :
    scopeAt (legVertex (legSwap l)) = dualScope (scopeAt (legVertex l)) := by
  rw [← trinaryExchange_legVertex]
  exact the_exchange_induces_the_scope_dual _ (by cases l <;> decide)

/-- **F — a leg cell's degree is the leg's sign**: `+1` forward, `−1` return. -/
theorem cellDegree_legCell (l : Leg) : ((cellDegree (legCell l) : ℤ) : ℝ) = legSignR l := by
  cases l <;> norm_num [cellDegree, legCell, legSignR, sourceCell, sinkCell]

/-- **F — reversal acts on the degree as `projectionDual`.** -/
theorem cellDegree_rev_is_projectionDual (c : Cell) :
    ((cellDegree (rev c) : ℤ) : ℝ) = projectionDual (cellDegree c : ℝ) := by
  rw [rev_degree]; simp [projectionDual]

/-- **F — THE LEG SWAP ACTS ON THE SIGN AS `projectionDual`**, through the cells: the swapped leg's
cell is the reversed cell, and reversal negates degree. -/
theorem legSignR_legSwap (l : Leg) : legSignR (legSwap l) = projectionDual (legSignR l) := by
  rw [← cellDegree_legCell, ← cellDegree_legCell, legCell_legSwap, cellDegree_rev_is_projectionDual]

/-- **F — THE NEGATION IS FORCED BY THE SWAP.** A linear map of the ruler carrying the forward leg's
sign to the return leg's sign is `projectionDual`. -/
theorem the_leg_swap_on_the_ruler_is_projectionDual (f : ℝ →ₗ[ℝ] ℝ)
    (h : f (legSignR .forward) = legSignR (legSwap .forward)) : ⇑f = projectionDual := by
  funext s
  have h1 : f 1 = -1 := by simpa [legSignR, legSwap] using h
  have : f s = s * f 1 := by rw [← smul_eq_mul, ← f.map_smul, smul_eq_mul, mul_one]
  rw [this, h1]; simp [projectionDual]

/-- **F — a scalar carries every leg's sign to its swapped leg's sign exactly when multiplying by it
is `projectionDual`.** -/
theorem scalar_swaps_the_signs_iff (a : ℝ) :
    (∀ l : Leg, a * legSignR l = legSignR (legSwap l)) ↔ (∀ s : ℝ, a * s = projectionDual s) := by
  constructor
  · intro h s
    have h1 := h .forward
    simp only [legSignR, legSwap, mul_one] at h1
    rw [h1]; simp [projectionDual]
  · intro h l
    rw [h, legSignR_legSwap]

/-- **F — and that scalar is the nontrivial linear involution of the ruler.** -/
theorem the_swapping_scalar_is_the_involution (a : ℝ)
    (h : ∀ l : Leg, a * legSignR l = legSignR (legSwap l)) : a * a = 1 ∧ a ≠ 1 ∧ a = -1 := by
  have h1 := h .forward
  simp only [legSignR, legSwap, mul_one] at h1
  subst h1
  norm_num

/-! ## §2 — on the corners of the closure cycle -/

/-- **F — a corner's signed displacement from the half is its leg's sign times its address.** -/
theorem signedDisp_eq (c : Corner) (t : ℝ) :
    (E c t).re - 1 / 2 = legSignR (cornerLeg c) * addr c := by
  simp [E]

/-- **F — equivalently, the degree of its leg's cell times its address.** -/
theorem signedDisp_eq_degree (c : Corner) (t : ℝ) :
    (E c t).re - 1 / 2 = ((cellDegree (legCell (cornerLeg c)) : ℤ) : ℝ) * addr c := by
  rw [signedDisp_eq, cellDegree_legCell]

/-- **F — the dual's leg cell is the reversed leg cell.** `cornerLeg_dualOp`, then `legCell_legSwap`. -/
theorem legCell_cornerLeg_dualOp (c : Corner) :
    legCell (cornerLeg (dualOp c)) = rev (legCell (cornerLeg c)) := by
  rw [cornerLeg_dualOp, legCell_legSwap]

/-- **F — so its degree is the `projectionDual` of the corner's.** -/
theorem cellDegree_cornerLeg_dualOp (c : Corner) :
    ((cellDegree (legCell (cornerLeg (dualOp c))) : ℤ) : ℝ) =
      projectionDual (cellDegree (legCell (cornerLeg c)) : ℝ) := by
  rw [legCell_cornerLeg_dualOp, cellDegree_rev_is_projectionDual]

/-- **F — THE DUAL NEGATES THE SIGNED DISPLACEMENT.** The dual reverses the leg cell, which negates
its degree, and keeps the address. -/
theorem signedDisp_dualOp (c : Corner) (t : ℝ) :
    (E (dualOp c) t).re - 1 / 2 = projectionDual ((E c t).re - 1 / 2) := by
  rw [signedDisp_eq_degree, signedDisp_eq_degree, cellDegree_cornerLeg_dualOp, dualOp_preserves_addr]
  simp [projectionDual]

/-- **F — and the shipped plane leg switch gives the same.** -/
theorem signedDisp_dualOp_from_the_plane (c : Corner) (t : ℝ) :
    (E (dualOp c) t).re - 1 / 2 = projectionDual ((E c t).re - 1 / 2) := by
  rw [dual_equivariant]; simp [planeLegSwitch, projectionDual]; ring

/-- **F — on the family's address of the leg-read parameter the dual is `projectionDual`.** -/
theorem jaddr_legParam_dualOp (c : Corner) :
    jaddr (legParam (dualOp c)) = projectionDual (jaddr (legParam c)) := by
  rw [legParam_dualOp, the_involution_is_negation]; rfl

/-! ## §3 — recentred on the half -/

/-- **F (re-exported) — `projectionDual` is `feScale` recentred on the half.** -/
theorem projectionDual_is_feScale_recentred (s : ℝ) :
    projectionDual s = feScale (s + 1 / 2) - 1 / 2 :=
  macroMicroDual_is_rh_reflection_recentered s

/-- **F — on the corner's depth the dual is `feScale`.** -/
theorem depth_dualOp_is_feScale (c : Corner) (t : ℝ) :
    (E (dualOp c) t).re = feScale (E c t).re := by
  have h := signedDisp_dualOp c t
  rw [rh_reflection_is_macroMicroDual_recentered, ← h]; ring

/-! ## §4 — the two order-two groups -/

/-- The exchange as an element of the trinary's symmetries. -/
def exchangeSym : symmetries := ⟨trinaryExchange, (respects_iff _).mpr (Or.inr rfl)⟩

/-- **F — every isomorphism of the trinary's symmetries onto the legs' permutation group sends the
exchange to the leg swap, and such an isomorphism exists.** -/
theorem symmetries_iso_legs_sends_the_exchange_to_the_swap :
    Nonempty (symmetries ≃* Equiv.Perm Leg) ∧
    ∀ e : symmetries ≃* Equiv.Perm Leg, e exchangeSym = legSwapPerm := by
  refine ⟨RET.Philosophy.TheMinimalGroupLawIsTheReturn.any_two_order_two_groups_are_isomorphic
    symmetries_card perm_leg_card, fun e => ?_⟩
  have hx : exchangeSym ≠ 1 := fun h =>
    the_exchange_is_not_the_identity (congrArg Subtype.val h)
  have hne : e exchangeSym ≠ 1 := fun h => hx (e.injective (h.trans (map_one e).symm))
  exact RET.Philosophy.TheMinimalGroupLawIsTheReturn.the_other_mode_is_unique perm_leg_card hne
    legSwapPerm_ne_one

/-! ## §5 — capstone -/

/-- **F (capstone) — the scale dual is the leg reversal.**

(i) The dual swaps a corner's leg; the swapped leg's cell is the cell at the exchanged pole; the
exchange reverses every relating, so the swapped leg's cell is the reversed cell; on the poles the
exchange induces the scope dual.
(ii) Reversal negates degree, which is `projectionDual` on the degree; a leg cell's degree is the leg's
sign; a linear map of the ruler carrying the forward sign to the return sign is `projectionDual`.
(iii) The dual negates the corner's signed displacement from the half, and the leg-read family address.
(iv) Recentred on the half, `projectionDual` is `feScale`, and the dual acts on the corner's depth as
`feScale`.
(v) Every isomorphism of the trinary's symmetries onto the legs' permutation group sends the exchange
to the leg swap. -/
theorem the_scale_dual_is_the_leg_reversal :
    (∀ c : Corner, cornerLeg (dualOp c) = legSwap (cornerLeg c)) ∧
    (∀ l : Leg, ends (legVertex l) = legCell l ∧
      trinaryExchange (legVertex l) = legVertex (legSwap l)) ∧
    (∀ v : Vertex, ends (trinaryExchange v) = rev (ends v)) ∧
    (∀ l : Leg, legCell (legSwap l) = rev (legCell l)) ∧
    (∀ l : Leg, scopeAt (legVertex (legSwap l)) = dualScope (scopeAt (legVertex l))) ∧
    (∀ c : Cell, cellDegree (rev c) = - cellDegree c) ∧
    (∀ c : Cell, ((cellDegree (rev c) : ℤ) : ℝ) = projectionDual (cellDegree c : ℝ)) ∧
    (∀ l : Leg, ((cellDegree (legCell l) : ℤ) : ℝ) = legSignR l) ∧
    (∀ l : Leg, legSignR (legSwap l) = projectionDual (legSignR l)) ∧
    (∀ f : ℝ →ₗ[ℝ] ℝ, f (legSignR .forward) = legSignR (legSwap .forward) → ⇑f = projectionDual) ∧
    (∀ c t, (E (dualOp c) t).re - 1 / 2 = projectionDual ((E c t).re - 1 / 2)) ∧
    (∀ c : Corner, jaddr (legParam (dualOp c)) = projectionDual (jaddr (legParam c))) ∧
    (∀ s : ℝ, projectionDual s = feScale (s + 1 / 2) - 1 / 2) ∧
    (∀ c t, (E (dualOp c) t).re = feScale (E c t).re) ∧
    (∀ e : symmetries ≃* Equiv.Perm Leg, e exchangeSym = legSwapPerm) :=
  ⟨cornerLeg_dualOp, fun l => ⟨ends_legVertex l, trinaryExchange_legVertex l⟩,
   the_exchange_reverses_every_relating, legCell_legSwap, scopeAt_legVertex_legSwap, rev_degree,
   cellDegree_rev_is_projectionDual, cellDegree_legCell, legSignR_legSwap,
   the_leg_swap_on_the_ruler_is_projectionDual, signedDisp_dualOp, jaddr_legParam_dualOp,
   projectionDual_is_feScale_recentred, depth_dualOp_is_feScale,
   symmetries_iso_legs_sends_the_exchange_to_the_swap.2⟩

/-! ## Axiom footprint -/

#print axioms ends_legVertex
#print axioms trinaryExchange_legVertex
#print axioms legCell_legSwap_through_the_exchange
#print axioms legCell_legSwap
#print axioms scopeAt_legVertex_legSwap
#print axioms cellDegree_legCell
#print axioms cellDegree_rev_is_projectionDual
#print axioms legSignR_legSwap
#print axioms the_leg_swap_on_the_ruler_is_projectionDual
#print axioms scalar_swaps_the_signs_iff
#print axioms the_swapping_scalar_is_the_involution
#print axioms signedDisp_eq
#print axioms signedDisp_eq_degree
#print axioms legCell_cornerLeg_dualOp
#print axioms cellDegree_cornerLeg_dualOp
#print axioms signedDisp_dualOp
#print axioms signedDisp_dualOp_from_the_plane
#print axioms jaddr_legParam_dualOp
#print axioms projectionDual_is_feScale_recentred
#print axioms depth_dualOp_is_feScale
#print axioms symmetries_iso_legs_sends_the_exchange_to_the_swap
#print axioms the_scale_dual_is_the_leg_reversal

end RET.Convergence.TheScaleDualIsTheLegReversal
