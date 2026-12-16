/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheScaleFacesAreTheLegs — the scale faces of `ProjectionContentGrid` are the arrow's two legs
  (`Scale := Leg`, `Scale.dual := legSwap`); every bijection of the faces onto the legs intertwines the
  dual with the leg swap; there are exactly two such bijections, the identity and the leg swap; and on
  either one `projectionDual` realises the face swap on the leg signs, the leg cells, the corners'
  signed displacement and the scale address

## §1 — the bijections

`ProjectionContentGrid.Scale` is `Leg` and `Scale.dual` is `legSwap`. `faceLegOf l : Scale ≃ Leg` sends
`forward` to `l` and `back` to `legSwap l`. Every bijection is `faceLegOf` of its value at `forward`
(`equiv_eq_faceLegOf`), the two are distinct (`faceLegOf_injective`), so there are exactly two
(`card_scale_equiv_leg`): the identity (`faceLegOf_forward`) and the identity followed by the leg swap
(`faceLegOf_back`). Which of the two legs a macro/micro name is attached to is this choice, and nothing
in `Leg` selects one: every statement below is proved for an arbitrary bijection `e`.

## §2 — every bijection intertwines the duals

`Scale.dual` is the only fixed-point-free map on the faces (`fixedPointFree_is_scaleDual`, which is
`TheLegsForceTheDoubling.fixedPointFree_is_legSwap`). A bijection carries a fixed-point-free map to a
fixed-point-free map, so

  > **`intertwines`** — `e (Scale.dual s) = legSwap (e s)` for every `e : Scale ≃ Leg`,

and `Scale.dual = e⁻¹ ∘ legSwap ∘ e` (`scaleDual_is_the_conjugated_swap`).

## §3 — `projectionDual` realises the face swap

Through `TheScaleDualIsTheLegReversal`: on the leg read at a face, the dual face's sign is the
`projectionDual` of the face's sign (`legSignR_face_dual`); its cell is the reversed cell
(`legCell_face_dual`); a corner presented by the face's leg has its dual presented by the dual face's
leg, with the signed displacement negated (`corner_face_dual`); and the two faces read reciprocal scale
addresses at every displacement (`faces_read_reciprocal_scales`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Foundations.GroundedRoutes.Correspondences.ProjectionContentGrid
import RET.Convergence.TheScaleDualIsTheLegReversal
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheScaleFacesAreTheLegs

open RET.Foundations.GroundedRoutes.Correspondences.ProjectionContentGrid (Scale Scale.dual)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)
open RET.Convergence.TheLegsForceTheDoubling
  (legSwap legSwapPerm legSwap_involutive legSwap_no_fixed_point fixedPointFree_is_legSwap)
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds (rev legCell)
open RET.Foundations.GroundedRoutes.Correspondences.MacroMicroProjectionOffset
  (projectionDual dual_is_reciprocal)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (scaleAddress)
open RET.Convergence.JitterbugHalfSystolePassage (Corner dualOp)
open RET.Convergence.TheCornersAreTheLegPresentations (cornerLeg cornerLeg_dualOp)
open RET.Convergence.TheClosureCycleActsOnThePlane (E legSignR)
open RET.Convergence.TheScaleDualIsTheLegReversal (legSignR_legSwap legCell_legSwap signedDisp_dualOp)

/-! ## §1 — the bijections -/

/-- The bijection sending the `forward` face to the leg `l` and the `back` face to the other leg. -/
def faceLegOf (l : Leg) : Scale ≃ Leg where
  toFun := fun s => match s with
    | .forward => l
    | .back => legSwap l
  invFun := fun l' => if l' = l then .forward else .back
  left_inv := by
    intro s; cases s using RET.Philosophy.TheTwoLegsAreTheMinimalBinary.Leg.recOnTwo
    · simp
    · simp [legSwap_no_fixed_point]
  right_inv := by
    intro l'
    by_cases h : l' = l
    · simp [h]
    · simp only [h, if_false]
      revert h; cases l <;> cases l' <;> simp [legSwap]

/-- **F — every bijection is `faceLegOf` of its value at `forward`.** -/
theorem equiv_eq_faceLegOf (e : Scale ≃ Leg) : e = faceLegOf (e .forward) := by
  apply Equiv.ext
  intro s
  cases s using RET.Philosophy.TheTwoLegsAreTheMinimalBinary.Leg.recOnTwo
  · rfl
  · show e .back = legSwap (e .forward)
    have hne : e .back ≠ e .forward := fun h => by
      have := e.injective h
      exact absurd this (by decide)
    revert hne
    generalize e .back = a
    generalize e .forward = b
    cases a <;> cases b <;> simp [legSwap]

/-- **F — the two bijections are distinct.** -/
theorem faceLegOf_injective : Function.Injective faceLegOf := by
  intro l l' h
  have := congrArg (fun e : Scale ≃ Leg => e .forward) h
  exact this

/-- **F — so there are exactly two bijections.** -/
theorem card_scale_equiv_leg : Fintype.card (Scale ≃ Leg) = 2 := by
  rw [Fintype.card_equiv (faceLegOf .forward)]
  decide

/-- **F — the first is the identity: the faces are the legs.** -/
theorem faceLegOf_forward : faceLegOf .forward = Equiv.refl Leg := by
  apply Equiv.ext; intro s; cases s using RET.Philosophy.TheTwoLegsAreTheMinimalBinary.Leg.recOnTwo <;> rfl

/-- **F — the second is the first followed by the leg swap.** -/
theorem faceLegOf_back : faceLegOf .back = (faceLegOf .forward).trans legSwapPerm := by
  apply Equiv.ext; intro s; cases s using RET.Philosophy.TheTwoLegsAreTheMinimalBinary.Leg.recOnTwo <;> rfl

/-! ## §2 — every bijection intertwines the duals -/

/-- **F — `Scale.dual` has no fixed point** (it is `legSwap`). -/
theorem scaleDual_no_fixed_point (s : Scale) : Scale.dual s ≠ s := legSwap_no_fixed_point s

/-- **F — and it is the only fixed-point-free map on the faces.** -/
theorem fixedPointFree_is_scaleDual (f : Scale → Scale) (hf : ∀ s, f s ≠ s) : f = Scale.dual :=
  fixedPointFree_is_legSwap f hf

/-- **F — EVERY BIJECTION INTERTWINES THE DUALS.** The transported dual is fixed-point-free, so it is
the leg swap. -/
theorem intertwines (e : Scale ≃ Leg) (s : Scale) : e (Scale.dual s) = legSwap (e s) := by
  have h := fixedPointFree_is_legSwap (fun l => e (Scale.dual (e.symm l))) (fun l hl => by
    have := congrArg e.symm hl
    rw [Equiv.symm_apply_apply] at this
    exact scaleDual_no_fixed_point _ this)
  have := congrFun h (e s)
  simpa using this

/-- **F — so `Scale.dual` is the leg swap conjugated by any bijection.** -/
theorem scaleDual_is_the_conjugated_swap (e : Scale ≃ Leg) (s : Scale) :
    Scale.dual s = e.symm (legSwap (e s)) := by
  rw [← intertwines, Equiv.symm_apply_apply]

/-! ## §3 — `projectionDual` realises the face swap -/

/-- **F — the dual face's sign is the `projectionDual` of the face's sign.** -/
theorem legSignR_face_dual (e : Scale ≃ Leg) (s : Scale) :
    legSignR (e (Scale.dual s)) = projectionDual (legSignR (e s)) := by
  rw [intertwines, legSignR_legSwap]

/-- **F — the dual face's cell is the reversed cell.** -/
theorem legCell_face_dual (e : Scale ≃ Leg) (s : Scale) :
    legCell (e (Scale.dual s)) = rev (legCell (e s)) := by
  rw [intertwines, legCell_legSwap]

/-- **F — a corner presented by a face's leg has its dual presented by the dual face's leg, with the
signed displacement from the half negated.** -/
theorem corner_face_dual (e : Scale ≃ Leg) (s : Scale) (c : Corner) (hc : cornerLeg c = e s)
    (t : ℝ) :
    cornerLeg (dualOp c) = e (Scale.dual s) ∧
    (E (dualOp c) t).re - 1 / 2 = projectionDual ((E c t).re - 1 / 2) := by
  refine ⟨?_, signedDisp_dualOp c t⟩
  rw [cornerLeg_dualOp, hc, intertwines]

/-- **F — the two faces read reciprocal scale addresses at every displacement.** -/
theorem faces_read_reciprocal_scales (e : Scale ≃ Leg) (s : Scale) (x : ℝ) :
    scaleAddress (legSignR (e s) * x) * scaleAddress (legSignR (e (Scale.dual s)) * x) = 1 := by
  rw [legSignR_face_dual]
  have : projectionDual (legSignR (e s)) * x = projectionDual (legSignR (e s) * x) := by
    simp [projectionDual]
  rw [this, dual_is_reciprocal]

/-! ## §4 — capstone -/

/-- **F (capstone) — the scale faces are the legs.**

(i) Every bijection from the faces to the legs is `faceLegOf` of its value at `forward`; there are
exactly two, the identity and the identity followed by the leg swap.
(ii) `Scale.dual` is the only fixed-point-free map on the faces, and every bijection intertwines it with
the leg swap.
(iii) For every bijection, `projectionDual` carries a face's leg sign to the dual face's, the dual
face's cell is the reversed cell, a corner's dual is presented by the dual face's leg with its signed
displacement negated, and the two faces read reciprocal scale addresses. -/
theorem the_scale_faces_are_the_legs :
    (∀ e : Scale ≃ Leg, e = faceLegOf (e .forward)) ∧
    Fintype.card (Scale ≃ Leg) = 2 ∧
    faceLegOf .forward = Equiv.refl Leg ∧
    faceLegOf .back = (faceLegOf .forward).trans legSwapPerm ∧
    (∀ f : Scale → Scale, (∀ s, f s ≠ s) → f = Scale.dual) ∧
    (∀ (e : Scale ≃ Leg) (s : Scale), e (Scale.dual s) = legSwap (e s)) ∧
    (∀ (e : Scale ≃ Leg) (s : Scale),
      legSignR (e (Scale.dual s)) = projectionDual (legSignR (e s)) ∧
      legCell (e (Scale.dual s)) = rev (legCell (e s))) ∧
    (∀ (e : Scale ≃ Leg) (s : Scale) (c : Corner), cornerLeg c = e s → ∀ t : ℝ,
      cornerLeg (dualOp c) = e (Scale.dual s) ∧
      (E (dualOp c) t).re - 1 / 2 = projectionDual ((E c t).re - 1 / 2)) ∧
    (∀ (e : Scale ≃ Leg) (s : Scale) (x : ℝ),
      scaleAddress (legSignR (e s) * x) * scaleAddress (legSignR (e (Scale.dual s)) * x) = 1) :=
  ⟨equiv_eq_faceLegOf, card_scale_equiv_leg, faceLegOf_forward, faceLegOf_back, fixedPointFree_is_scaleDual,
   intertwines, fun e s => ⟨legSignR_face_dual e s, legCell_face_dual e s⟩,
   corner_face_dual, faces_read_reciprocal_scales⟩

/-! ## Axiom footprint -/

#print axioms equiv_eq_faceLegOf
#print axioms faceLegOf_injective
#print axioms card_scale_equiv_leg
#print axioms faceLegOf_forward
#print axioms faceLegOf_back
#print axioms scaleDual_no_fixed_point
#print axioms fixedPointFree_is_scaleDual
#print axioms intertwines
#print axioms scaleDual_is_the_conjugated_swap
#print axioms legSignR_face_dual
#print axioms legCell_face_dual
#print axioms corner_face_dual
#print axioms faces_read_reciprocal_scales
#print axioms the_scale_faces_are_the_legs

end RET.Convergence.TheScaleFacesAreTheLegs
