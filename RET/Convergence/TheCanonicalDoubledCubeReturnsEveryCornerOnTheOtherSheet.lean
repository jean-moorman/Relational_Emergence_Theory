/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCanonicalDoubledCubeReturnsEveryCornerOnTheOtherSheet — an element of the forty-eight turns the base
  flag to a cube flag exactly when it is that flag's lift or its negative; so the two lifts of every flag
  are the same for every assignment of lifts that turns the base flag to each flag, and so is the doubled
  cube, each flag with one of its two lifts. The edge crossing moves a lift by
  `e = j + k` or its negative, the face turn by `f = 1 − k` or its negative, and the native crossing by
  `c = i + j` or its negative; so multiplying a lift on the right by `e`, `f` or `c` carries the two lifts of a
  flag onto the two lifts of the flag's edge crossing, face turn or native crossing. The native crossing's
  lift is `w⁻¹ e w`, with `w` the corner's lift. Twice `e` is the half-turn. The corner step, the face turn
  after the edge crossing, returns every cube flag after three steps, and three canonical corner steps
  multiply the lift by `(e f)³ = −1`: round every corner the canonical doubled cube returns each flag on its
  other lift

## §1 — the canonical fiber

`twoLifts`; `the_two_lifts_are_canonical`.

## §2 — the canonical moves

`eS`; `liftS_edgeCross`; `neg_right`; `edge_move`; `face_move`; `cross_move`; `c_is_w_conj_e`.

## §3 — the corners

`cornerStep`; `cornerStep_period`; `ef_cube`; `ee_half_turn`; `every_corner_returns_on_the_other_lift`.

## Capstone

`the_canonical_doubled_cube_returns_every_corner_on_the_other_sheet`.

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheCubesFlagsLiftToTheFortyEightAndTheCornerLiftIsForced
import Mathlib

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace RET.Convergence.TheCanonicalDoubledCubeReturnsEveryCornerOnTheOtherSheet

open Function
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (HH)
open RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels (mk levelElements)
open RET.Convergence.TheWholeLevelsDoubleCoverTheTurns (comp cpow)
open RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce (inv)
open RET.Convergence.TheTransitionsGenerateTheTwentyFourRotations (actF)
open RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange (SFlag base cross)
open RET.Convergence.TheCubesFlagsLiftToTheFortyEightAndTheCornerLiftIsForced
  (turnS liftS liftS_spec liftS_faceTurn liftS_cross fS cS wS)
open RET.Convergence.TheMeshFrontIsItsCellsSurfacesCollapsed (edgeCross faceTurn)

/-! ## §1 — the canonical fiber -/

set_option maxHeartbeats 0 in
theorem twoLifts : ∀ u ∈ levelElements, ∀ x : SFlag,
    actF (turnS u) base = x ↔ (u = liftS x ∨ u = -liftS x) := by
  decide +kernel

/-- **F — THE TWO LIFTS OF A FLAG ARE CANONICAL**: for any assignment of elements of the forty-eight to the
cube flags turning the base flag to each, the element at each flag is that flag's lift or its negative. -/
theorem the_two_lifts_are_canonical (g : SFlag → HH) (hg : ∀ x, g x ∈ levelElements)
    (h : ∀ x, actF (turnS (g x)) base = x) (x : SFlag) : g x = liftS x ∨ g x = -liftS x :=
  (twoLifts (g x) (hg x) x).mp (h x)

/-! ## §2 — the canonical moves -/

/-- The edge crossing's lift, `j + k`. -/
def eS : HH := mk 0 0 1 1

set_option maxHeartbeats 0 in
/-- **F — the edge crossing moves the lift by `e` or its negative.** -/
theorem liftS_edgeCross : ∀ x : SFlag,
    liftS (edgeCross x) = comp (liftS x) eS ∨ liftS (edgeCross x) = comp (liftS x) (-eS) := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem neg_right : ∀ a ∈ levelElements, ∀ b ∈ [eS, fS, cS],
    comp a (-b) = -(comp a b) ∧ comp (-a) b = -(comp a b) := by
  decide +kernel

/-- **F — MULTIPLYING ON THE RIGHT BY `e` CARRIES THE TWO LIFTS OF A FLAG ONTO THE TWO LIFTS OF ITS EDGE
CROSSING.** -/
theorem edge_move (x : SFlag) (u : HH) (hu : u = liftS x ∨ u = -liftS x) :
    comp u eS = liftS (edgeCross x) ∨ comp u eS = -liftS (edgeCross x) := by
  have hm := (liftS_spec x).1
  have n := neg_right _ hm eS (by simp)
  rcases hu with rfl | rfl <;> rcases liftS_edgeCross x with h | h <;> rw [h]
  · left; rfl
  · right; rw [n.1, neg_neg]
  · right; rw [n.2]
  · left; rw [n.2, n.1]

/-- **F — on the right, `f` carries the two lifts of a flag onto those of its face turn.** -/
theorem face_move (x : SFlag) (u : HH) (hu : u = liftS x ∨ u = -liftS x) :
    comp u fS = liftS (faceTurn x) ∨ comp u fS = -liftS (faceTurn x) := by
  have hm := (liftS_spec x).1
  have n := neg_right _ hm fS (by simp)
  rcases hu with rfl | rfl <;> rcases liftS_faceTurn x with h | h <;> rw [h]
  · left; rfl
  · right; rw [n.1, neg_neg]
  · right; rw [n.2]
  · left; rw [n.2, n.1]

/-- **F — on the right, `c` carries the two lifts of a flag onto those of its native crossing.** -/
theorem cross_move (x : SFlag) (u : HH) (hu : u = liftS x ∨ u = -liftS x) :
    comp u cS = liftS (cross x) ∨ comp u cS = -liftS (cross x) := by
  have hm := (liftS_spec x).1
  have n := neg_right _ hm cS (by simp)
  rcases hu with rfl | rfl <;> rcases liftS_cross x with h | h <;> rw [h]
  · left; rfl
  · right; rw [n.1, neg_neg]
  · right; rw [n.2]
  · left; rw [n.2, n.1]

/-- **F — the native crossing's lift is the edge crossing's, conjugated by the corner's lift.** -/
theorem c_is_w_conj_e : comp (inv wS) (comp eS wS) = cS := by decide

/-! ## §3 — the corners -/

/-- The **corner step**: the face turn after the edge crossing. -/
def cornerStep (x : SFlag) : SFlag := faceTurn (edgeCross x)

set_option maxHeartbeats 0 in
/-- **F — the corner step returns every cube flag after three steps.** -/
theorem cornerStep_period : ∀ x : SFlag, cornerStep (cornerStep (cornerStep x)) = x := by decide +kernel

/-- **F — three canonical corner steps multiply the lift by `−1`.** -/
theorem ef_cube : cpow (comp eS fS) 3 = mk (-1) 0 0 0 := by decide

/-- **F — twice `e` is the half-turn.** -/
theorem ee_half_turn : comp eS eS = mk (-1) 0 0 0 := by decide

set_option maxHeartbeats 0 in
theorem three_steps_aux : ∀ u ∈ levelElements,
    comp (comp (comp (comp (comp (comp u eS) fS) eS) fS) eS) fS = -u := by
  decide +kernel

/-- **F — ROUND EVERY CORNER THE CANONICAL DOUBLED CUBE RETURNS EACH FLAG ON ITS OTHER LIFT**: from any flag
with either of its two lifts, three canonical corner steps (`e`, then `f`, each on the right) return the flag,
with the lift negated. -/
theorem every_corner_returns_on_the_other_lift (x : SFlag) (u : HH) (hu : u = liftS x ∨ u = -liftS x) :
    cornerStep (cornerStep (cornerStep x)) = x ∧
      comp (comp (comp (comp (comp (comp u eS) fS) eS) fS) eS) fS = -u ∧ -u ≠ u := by
  have hm : u ∈ levelElements := by
    rcases hu with rfl | rfl
    · exact (liftS_spec x).1
    · have : ∀ a ∈ levelElements, -a ∈ levelElements := by decide
      exact this _ (liftS_spec x).1
  refine ⟨cornerStep_period x, three_steps_aux u hm, ?_⟩
  have : ∀ a ∈ levelElements, -a ≠ a := by decide
  exact this u hm

/-! ## Capstone -/

/-- **F (capstone) — THE CANONICAL DOUBLED CUBE RETURNS EVERY CORNER ON THE OTHER SHEET.**
(i) An element of the forty-eight turns the base flag to a cube flag exactly when it is that flag's lift or
its negative; so any assignment of lifts turning the base flag to each flag gives each flag one of those two.
(ii) On the right, `e`, `f` and `c` carry the two lifts of a flag onto the two lifts of its edge crossing,
face turn and native crossing; `c = w⁻¹ e w`; twice `e` is the half-turn.
(iii) The corner step returns every cube flag after three steps, `(e f)³ = −1`, and from any flag with either
lift three canonical corner steps return it with the lift negated. -/
theorem the_canonical_doubled_cube_returns_every_corner_on_the_other_sheet :
    (∀ u ∈ levelElements, ∀ x : SFlag, actF (turnS u) base = x ↔ (u = liftS x ∨ u = -liftS x)) ∧
    (∀ (g : SFlag → HH), (∀ x, g x ∈ levelElements) → (∀ x, actF (turnS (g x)) base = x) →
      ∀ x, g x = liftS x ∨ g x = -liftS x) ∧
    (∀ (x : SFlag) (u : HH), (u = liftS x ∨ u = -liftS x) →
      (comp u eS = liftS (edgeCross x) ∨ comp u eS = -liftS (edgeCross x)) ∧
      (comp u fS = liftS (faceTurn x) ∨ comp u fS = -liftS (faceTurn x)) ∧
      (comp u cS = liftS (cross x) ∨ comp u cS = -liftS (cross x))) ∧
    comp (inv wS) (comp eS wS) = cS ∧ comp eS eS = mk (-1) 0 0 0 ∧
    cpow (comp eS fS) 3 = mk (-1) 0 0 0 ∧
    (∀ (x : SFlag) (u : HH), (u = liftS x ∨ u = -liftS x) →
      cornerStep (cornerStep (cornerStep x)) = x ∧
        comp (comp (comp (comp (comp (comp u eS) fS) eS) fS) eS) fS = -u ∧ -u ≠ u) :=
  ⟨twoLifts, the_two_lifts_are_canonical,
   fun x u hu => ⟨edge_move x u hu, face_move x u hu, cross_move x u hu⟩,
   c_is_w_conj_e, ee_half_turn, ef_cube, every_corner_returns_on_the_other_lift⟩

/-! ## Axiom footprint -/

#print axioms twoLifts
#print axioms the_two_lifts_are_canonical
#print axioms liftS_edgeCross
#print axioms edge_move
#print axioms face_move
#print axioms cross_move
#print axioms c_is_w_conj_e
#print axioms cornerStep_period
#print axioms ef_cube
#print axioms every_corner_returns_on_the_other_lift
#print axioms the_canonical_doubled_cube_returns_every_corner_on_the_other_sheet

end RET.Convergence.TheCanonicalDoubledCubeReturnsEveryCornerOnTheOtherSheet
