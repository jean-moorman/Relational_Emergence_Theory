/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCubesFlagsLiftToTheFortyEightAndTheCornerLiftIsForced — read the three steps as any frame of three
  signed axes of the depth-2 elements, no two equal or opposite, writing `ι a` for a signed step's reading;
  then the turn by `1 + ι a · ι b` carries every signed step's reading to the reading of its image under
  the forced transition from `a` to `b`, for every two faces on distinct steps. Read through the frame
  `(i, j, k)`, every element of the forty-eight carries each signed step's reading onto a signed step's
  reading, by a rotation of the signed steps. For every cube flag `x` an element `liftS x` of the
  forty-eight turns the base flag to `x`, and the turn at a corner moves it by `w = −1 − i − j − k`, which
  closes in three steps; the corner's turn has exactly two lifts, `w` and its negative, and only `w` closes
  in three steps, so any such lift that the turn at a corner moves by one element is moved by `w`. Under
  the native crossing the lift moves by `i + j` or its negative, whose normalized square is `−1`; under
  the face turn by `1 − k` or its negative, whose normalized fourth power is `−1` and whose turn is the
  transition about the base flag's face step on its other leg, of order four

## §1 — the forty-eight turn the signed steps

`allSteps`; `mem_allSteps`; `axes`; `Frame`; `axF`; `turnBy`; `every_frame_reads_the_transitions`; `f0`;
`ax`; `turnS`; `f0_frame`; `turnS_spec`; `turnS_rotation`; `liftH`; `the_transition_is_the_turn_by_its_lift`.

## §2 — the cube flags' lift and the corner

`wS`; `baseL`; `liftS`; `liftS_spec`; `liftL`; `wL`; `wL_cube`; `liftL_turn`; `the_base_flags_lifts`;
`the_corner_turns_lifts`; `corner_cases`; `the_cube_corner_lift_is_forced`.

## §3 — the crossing and the face turn

`cS`; `fS`; `liftS_cross`; `cS_sq`; `liftS_faceTurn`; `fS_four`; `fS_turn`; `fS_turn_order`.

## Capstone

`the_cubes_flags_lift_to_the_forty_eight_and_the_corner_lift_is_forced`.

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheStarsLiftedHolonomiesCloseOnce
import RET.Convergence.TheTransitionsGenerateTheTwentyFourRotations
import RET.Convergence.TheMeshFrontIsItsCellsSurfacesCollapsed
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace RET.Convergence.TheCubesFlagsLiftToTheFortyEightAndTheCornerLiftIsForced

open Function Equiv Equiv.Perm
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)
open RET.Convergence.TheLegsForceTheDoubling (legSwap)
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (HH)
open RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels (mk rotOn levelElements)
open RET.Convergence.TheWholeLevelsDoubleCoverTheTurns (comp cpow)
open RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce (inv)
open RET.Convergence.TheAmbientIsForcedByItsEquilibriumAndItsWeld (SignedStep)
open RET.Convergence.TheTransitionsGenerateTheTwentyFourRotations
  (Rotation actF stepMap rev flipPar faceRd)
open RET.Convergence.TheGluingIsForcedByTheFacesComposite (transition aboutStep)
open RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange (SFlag base turn cross turn_cube)
open RET.Convergence.TheStarsLiftedHolonomiesCloseOnce (Lv mul_val inv_val one_val pow_val m1)

/-! ## §1 — the forty-eight turn the signed steps -/

/-- The six signed steps, listed. -/
def allSteps : List SignedStep :=
  [(0, .forward), (0, .back), (1, .forward), (1, .back), (2, .forward), (2, .back)]

theorem mem_allSteps : ∀ a : SignedStep, a ∈ allSteps := by decide

/-- The six signed axes of the depth-2 elements. -/
def axes : List HH :=
  [mk 0 1 0 0, mk 0 (-1) 0 0, mk 0 0 1 0, mk 0 0 (-1) 0, mk 0 0 0 1, mk 0 0 0 (-1)]

/-- **A frame**: three signed axes, no two equal or opposite. -/
def Frame (x y z : HH) : Prop := x ≠ y ∧ x ≠ -y ∧ x ≠ z ∧ x ≠ -z ∧ y ≠ z ∧ y ≠ -z

instance (x y z : HH) : Decidable (Frame x y z) := by unfold Frame; infer_instance

/-- A signed step read through `f`: its step's axis, negated on the return leg. -/
def axF (f : Fin 3 → HH) (a : SignedStep) : HH :=
  match a.2 with
  | .forward => f a.1
  | .back => -f a.1

/-- **The turn by `u`, read through `f`**: the first listed signed step whose reading is the turn of `a`'s
reading, and `a` if there is none. -/
def turnBy (f : Fin 3 → HH) (u : HH) (a : SignedStep) : SignedStep :=
  (allSteps.find? fun b => decide (rotOn u (axF f a) = axF f b)).getD a

set_option maxHeartbeats 0 in
theorem every_frame_reads_the_transitions_aux : ∀ x ∈ axes, ∀ y ∈ axes, ∀ z ∈ axes, Frame x y z →
    ∀ a ∈ allSteps, ∀ b ∈ allSteps, a.1 ≠ b.1 → ∀ c ∈ allSteps,
      rotOn (mk 1 0 0 0 + axF ![x, y, z] a * axF ![x, y, z] b) (axF ![x, y, z] c) =
        axF ![x, y, z] (transition a b c) := by
  decide +kernel

/-- **F — EVERY FRAME READS THE FORCED TRANSITIONS.** For every frame of signed axes and every two faces on
distinct steps, the turn by `1 + ι a · ι b` carries each signed step's reading through the frame to the
reading of its image under the forced transition from `a` to `b`. -/
theorem every_frame_reads_the_transitions (x y z : HH) (hx : x ∈ axes) (hy : y ∈ axes) (hz : z ∈ axes)
    (hf : Frame x y z) (a b : SignedStep) (hab : a.1 ≠ b.1) (c : SignedStep) :
    rotOn (mk 1 0 0 0 + axF ![x, y, z] a * axF ![x, y, z] b) (axF ![x, y, z] c) =
      axF ![x, y, z] (transition a b c) :=
  every_frame_reads_the_transitions_aux x hx y hy z hz hf a (mem_allSteps a) b (mem_allSteps b) hab c
    (mem_allSteps c)

/-- The frame `(i, j, k)`. -/
def f0 : Fin 3 → HH := ![mk 0 1 0 0, mk 0 0 1 0, mk 0 0 0 1]

/-- A signed step read through `(i, j, k)`. -/
def ax (a : SignedStep) : HH := axF f0 a

/-- The turn by `u`, read through `(i, j, k)`. -/
def turnS (u : HH) : SignedStep → SignedStep := turnBy f0 u

theorem f0_frame : f0 0 ∈ axes ∧ f0 1 ∈ axes ∧ f0 2 ∈ axes ∧ Frame (f0 0) (f0 1) (f0 2) := by decide

set_option maxHeartbeats 0 in
theorem turnS_spec_aux : ∀ u ∈ levelElements, ∀ a ∈ allSteps, rotOn u (ax a) = ax (turnS u a) := by
  decide +kernel

/-- **F — every element of the forty-eight turns each signed step's reading onto a signed step's
reading.** -/
theorem turnS_spec (u : HH) (hu : u ∈ levelElements) (a : SignedStep) : rotOn u (ax a) = ax (turnS u a) :=
  turnS_spec_aux u hu a (mem_allSteps a)

set_option maxHeartbeats 0 in
theorem turnS_swap : ∀ u ∈ levelElements, ∀ i : Fin 3, ∀ l : Leg,
    turnS u (i, legSwap l) = ((turnS u (i, l)).1, legSwap (turnS u (i, l)).2) := by decide +kernel

set_option maxHeartbeats 0 in
theorem turnS_bij : ∀ u ∈ levelElements, Bijective (stepMap (turnS u)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem turnS_orient : ∀ u ∈ levelElements, rev (stepMap (turnS u)) = flipPar (turnS u) := by
  decide +kernel

/-- **F — EVERY ELEMENT OF THE FORTY-EIGHT TURNS THE SIGNED STEPS BY A ROTATION.** -/
theorem turnS_rotation (u : HH) (hu : u ∈ levelElements) : Rotation (turnS u) :=
  ⟨turnS_swap u hu, turnS_bij u hu, turnS_orient u hu⟩

/-- The lift of the transition from `a` to `b`, for faces on distinct steps: the product of their readings
added to the real unit. -/
def liftH (a b : SignedStep) : HH := mk 1 0 0 0 + ax a * ax b

set_option maxHeartbeats 0 in
theorem liftH_mem : ∀ a ∈ allSteps, ∀ b ∈ allSteps, a.1 ≠ b.1 → liftH a b ∈ levelElements := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem turnS_liftH_aux : ∀ a ∈ allSteps, ∀ b ∈ allSteps, a.1 ≠ b.1 → ∀ c ∈ allSteps,
    turnS (liftH a b) c = transition a b c := by
  decide +kernel

/-- **F — THE FORCED TRANSITION IS THE TURN BY ITS LIFT**, an element of the forty-eight. -/
theorem the_transition_is_the_turn_by_its_lift (a b : SignedStep) (hab : a.1 ≠ b.1) :
    liftH a b ∈ levelElements ∧ turnS (liftH a b) = transition a b :=
  ⟨liftH_mem a (mem_allSteps a) b (mem_allSteps b) hab,
   funext fun c => turnS_liftH_aux a (mem_allSteps a) b (mem_allSteps b) hab c (mem_allSteps c)⟩

/-! ## §2 — the cube flags' lift and the corner -/

/-- The corner's lift, `−1 − i − j − k`. -/
def wS : HH := mk (-1) (-1) (-1) (-1)

/-- The first element of the forty-eight whose turn carries the base flag to `x`. -/
def baseL (x : SFlag) : HH :=
  (levelElements.find? fun u => decide (actF (turnS u) base = x)).getD (mk 1 0 0 0)

/-- **The cube flags' lift**, by a rule: at each corner, the lift of the flag on the step `0`, then the
corner's lift once and twice for the flags the turn reaches from it. -/
def liftS (x : SFlag) : HH :=
  if x.2 = 0 then baseL x
  else if (turn.symm x).2 = 0 then comp (baseL (turn.symm x)) wS
  else comp (baseL (turn.symm (turn.symm x))) (comp wS wS)

set_option maxHeartbeats 0 in
/-- **F — THE LIFT LIFTS EVERY CUBE FLAG'S FRAME, AND THE TURN AT A CORNER MOVES IT BY `w`.** -/
theorem liftS_spec : ∀ x : SFlag, liftS x ∈ levelElements ∧ actF (turnS (liftS x)) base = x ∧
    liftS (turn x) = comp (liftS x) wS := by
  decide +kernel

/-- A cube flag's lift, in the forty-eight. -/
def liftL (x : SFlag) : Lv := ⟨liftS x, (liftS_spec x).1⟩

/-- The corner's lift, in the forty-eight. -/
def wL : Lv := ⟨wS, by decide⟩

/-- **F — the corner's lift closes in three steps.** -/
theorem wL_cube : wL ^ 3 = 1 := Subtype.ext (by rw [pow_val, one_val]; decide)

theorem liftL_turn (x : SFlag) : liftL (turn x) = liftL x * wL := Subtype.ext (liftS_spec x).2.2

set_option maxHeartbeats 0 in
/-- **F — the elements whose turn keeps the base flag are exactly the real unit and its negative.** -/
theorem the_base_flags_lifts : ∀ x ∈ levelElements, actF (turnS x) base = base ↔
    x = mk 1 0 0 0 ∨ x = mk (-1) 0 0 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- **F — THE CORNER'S TURN HAS EXACTLY TWO LIFTS, `w` AND ITS NEGATIVE, AND ONLY `w` CLOSES IN THREE
STEPS.** -/
theorem the_corner_turns_lifts : (∀ y ∈ levelElements, actF (turnS y) base = turn base ↔
    y = wS ∨ y = mk 1 1 1 1) ∧ cpow wS 3 = mk 1 0 0 0 ∧ cpow (mk 1 1 1 1) 3 = mk (-1) 0 0 0 := by
  refine ⟨by decide +kernel, by decide, by decide⟩

set_option maxHeartbeats 0 in
theorem corner_cases : ∀ x ∈ [mk 1 0 0 0, mk (-1) 0 0 0], ∀ y ∈ levelElements,
    actF (turnS y) base = turn base → cpow (comp (inv x) y) 3 = mk 1 0 0 0 → comp (inv x) y = wS := by
  decide +kernel

/-- **F — THE CORNER'S LIFT IS FORCED.** Any assignment of an element of the forty-eight to each cube flag,
turning the base flag to it, that the turn at a corner moves by one element `w'`, has `w' = w`. -/
theorem the_cube_corner_lift_is_forced (g : SFlag → Lv) (w' : Lv)
    (h1 : ∀ x, actF (turnS (g x).1) base = x) (h2 : ∀ x, g (turn x) = g x * w') : w' = wL := by
  have e1 := h2 base
  have e2 := h2 (turn base)
  have e3 := h2 (turn (turn base))
  rw [turn_cube] at e3
  have hw3 : w' ^ 3 = 1 := by
    rw [e2, e1, mul_assoc, mul_assoc] at e3
    have := mul_left_cancel (a := g base) (b := w' * (w' * w')) (c := 1) (by rw [mul_one]; exact e3.symm)
    rw [pow_succ', pow_succ', pow_one]; exact this
  have hw : w' = (g base)⁻¹ * g (turn base) := by rw [e1]; group
  have href := (the_base_flags_lifts _ (g base).2).mp (h1 base)
  have hx : (g base).1 ∈ [mk 1 0 0 0, mk (-1) 0 0 0] := by
    rcases href with h | h <;> simp [h]
  apply Subtype.ext
  have hc := corner_cases _ hx _ (g (turn base)).2 (h1 _)
    (by rw [← inv_val, ← mul_val, ← hw, ← pow_val, hw3]; rfl)
  rw [hw, mul_val, inv_val, hc]; rfl

/-! ## §3 — the crossing and the face turn -/

/-- The crossing's lift, `i + j`. -/
def cS : HH := mk 0 1 1 0

/-- The face turn's lift, `1 − k`. -/
def fS : HH := mk 1 0 0 (-1)

set_option maxHeartbeats 0 in
/-- **F — UNDER THE NATIVE CROSSING THE LIFT MOVES BY `i + j` OR ITS NEGATIVE.** -/
theorem liftS_cross : ∀ x : SFlag,
    liftS (cross x) = comp (liftS x) cS ∨ liftS (cross x) = comp (liftS x) (-cS) := by
  decide +kernel

/-- **F — whose normalized square is `−1`.** -/
theorem cS_sq : comp cS cS = mk (-1) 0 0 0 := by decide

set_option maxHeartbeats 0 in
/-- **F — UNDER THE FACE TURN THE LIFT MOVES BY `1 − k` OR ITS NEGATIVE.** -/
theorem liftS_faceTurn : ∀ x : SFlag,
    liftS (RET.Convergence.TheMeshFrontIsItsCellsSurfacesCollapsed.faceTurn x) = comp (liftS x) fS ∨
      liftS (RET.Convergence.TheMeshFrontIsItsCellsSurfacesCollapsed.faceTurn x) = comp (liftS x) (-fS) := by
  decide +kernel

/-- **F — whose normalized fourth power is `−1`.** -/
theorem fS_four : cpow fS 4 = mk (-1) 0 0 0 := by decide

theorem fS_turn_aux : ∀ a ∈ allSteps,
    turnS fS a = aboutStep (faceRd base).1 (legSwap (faceRd base).2) a := by decide +kernel

/-- **F — AND WHOSE TURN IS THE TRANSITION ABOUT THE BASE FLAG'S FACE STEP, ON ITS OTHER LEG.** -/
theorem fS_turn : turnS fS = aboutStep (faceRd base).1 (legSwap (faceRd base).2) :=
  funext fun a => fS_turn_aux a (mem_allSteps a)

theorem fS_turn_order_aux : (∀ a ∈ allSteps, (turnS fS)^[4] a = a) ∧ ∃ a ∈ allSteps, (turnS fS)^[2] a ≠ a := by
  decide +kernel

/-- **F — that turn has order four.** -/
theorem fS_turn_order : (turnS fS)^[4] = id ∧ (turnS fS)^[2] ≠ id := by
  obtain ⟨h4, a, -, ha⟩ := fS_turn_order_aux
  exact ⟨funext fun b => h4 b (mem_allSteps b), fun h => ha (by rw [h]; rfl)⟩

/-! ## Capstone -/

/-- **F (capstone) — THE CUBE'S FLAGS LIFT TO THE FORTY-EIGHT, AND THE CORNER'S LIFT IS FORCED.**
(i) For every frame of signed axes and every two faces on distinct steps, the turn by `1 + ι a · ι b`
carries each signed step's reading through the frame to the reading of its image under the forced
transition from `a` to `b`.
(ii) Read through `(i, j, k)`, every element of the forty-eight carries each signed step's reading onto the
reading of `turnS`'s image, `turnS` is a rotation, and the lift `1 + ι a · ι b` of each forced transition
between distinct steps is in the forty-eight and turns as that transition.
(iii) For every cube flag `x`, `liftL x` turns the base flag to `x`, and the turn at a corner moves it by
`w`, with `w³ = 1`; the corner's turn has exactly the lifts `±w`, and `(−w)³ = −1`.
(iv) Any assignment of an element of the forty-eight to each cube flag, turning the base flag to it, that
the turn at a corner moves by one element `w'`, has `w' = w`.
(v) Under the native crossing the lift moves by `±(i + j)`, whose normalized square is `−1`; under the face
turn by `±(1 − k)`, whose normalized fourth power is `−1` and whose turn is the transition about the base
flag's face step on its other leg, of order four. -/
theorem the_cubes_flags_lift_to_the_forty_eight_and_the_corner_lift_is_forced :
    (∀ x y z : HH, x ∈ axes → y ∈ axes → z ∈ axes → Frame x y z → ∀ a b : SignedStep, a.1 ≠ b.1 →
      ∀ c : SignedStep, rotOn (mk 1 0 0 0 + axF ![x, y, z] a * axF ![x, y, z] b) (axF ![x, y, z] c) =
        axF ![x, y, z] (transition a b c)) ∧
    (∀ u ∈ levelElements, (∀ a, rotOn u (ax a) = ax (turnS u a)) ∧ Rotation (turnS u)) ∧
    (∀ a b : SignedStep, a.1 ≠ b.1 → liftH a b ∈ levelElements ∧ turnS (liftH a b) = transition a b) ∧
    (∀ x : SFlag, actF (turnS (liftL x).1) base = x ∧ liftL (turn x) = liftL x * wL) ∧ wL ^ 3 = 1 ∧
    ((∀ y ∈ levelElements, actF (turnS y) base = turn base ↔ y = wS ∨ y = mk 1 1 1 1) ∧
      cpow wS 3 = mk 1 0 0 0 ∧ cpow (mk 1 1 1 1) 3 = mk (-1) 0 0 0) ∧
    (∀ (g : SFlag → Lv) (w' : Lv), (∀ x, actF (turnS (g x).1) base = x) →
      (∀ x, g (turn x) = g x * w') → w' = wL) ∧
    (∀ x : SFlag, liftS (cross x) = comp (liftS x) cS ∨ liftS (cross x) = comp (liftS x) (-cS)) ∧
    comp cS cS = mk (-1) 0 0 0 ∧
    (∀ x : SFlag,
      liftS (RET.Convergence.TheMeshFrontIsItsCellsSurfacesCollapsed.faceTurn x) = comp (liftS x) fS ∨
        liftS (RET.Convergence.TheMeshFrontIsItsCellsSurfacesCollapsed.faceTurn x) = comp (liftS x) (-fS)) ∧
    cpow fS 4 = mk (-1) 0 0 0 ∧ turnS fS = aboutStep (faceRd base).1 (legSwap (faceRd base).2) ∧
    ((turnS fS)^[4] = id ∧ (turnS fS)^[2] ≠ id) :=
  ⟨every_frame_reads_the_transitions, fun u hu => ⟨turnS_spec u hu, turnS_rotation u hu⟩,
   the_transition_is_the_turn_by_its_lift,
   fun x => ⟨(liftS_spec x).2.1, liftL_turn x⟩, wL_cube, the_corner_turns_lifts,
   the_cube_corner_lift_is_forced, liftS_cross, cS_sq, liftS_faceTurn, fS_four, fS_turn, fS_turn_order⟩

/-! ## Axiom footprint -/

#print axioms every_frame_reads_the_transitions
#print axioms turnS_spec
#print axioms turnS_rotation
#print axioms the_transition_is_the_turn_by_its_lift
#print axioms liftS_spec
#print axioms wL_cube
#print axioms liftL_turn
#print axioms the_base_flags_lifts
#print axioms the_corner_turns_lifts
#print axioms the_cube_corner_lift_is_forced
#print axioms fS_turn_order
#print axioms liftS_cross
#print axioms cS_sq
#print axioms liftS_faceTurn
#print axioms fS_four
#print axioms fS_turn
#print axioms the_cubes_flags_lift_to_the_forty_eight_and_the_corner_lift_is_forced

end RET.Convergence.TheCubesFlagsLiftToTheFortyEightAndTheCornerLiftIsForced
