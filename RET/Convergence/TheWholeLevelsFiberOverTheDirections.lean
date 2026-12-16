/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheWholeLevelsFiberOverTheDirections — sending the first axis forward through a whole-level element
  and back through its conjugate reaches exactly the six signed axes, which are the six faces of the
  subsets; the elements reaching the first axis itself are exactly the whole-level elements of the
  previous doubling, the eight powers of `1 + i`; every direction is reached by a translate of those
  eight; so the forty-eight are six directions times eight

## §1 — the directions

`hopf s` is where the turn by `s` sends the first axis (`hopf`). Over the forty-eight whole-level elements
its values are exactly the six signed axes (`hopf_lands_on_a_signed_axis`, `every_signed_axis_is_reached`).
The signed axes are the faces of the subsets: face `(v, b)` is axis `v` signed by `b`, a bijection
(`faceAxis_bijective`), and the opposite face is the negated axis (`opposite_face_is_the_negated_axis`).

## §2 — the fiber over the first axis is the previous doubling

A whole-level element sends the first axis to itself exactly when its adjoined half is zero
(`fiber_iff_previous_level`): it lies in the previous doubling's level. There are eight
(`fiber_card`), and they are the powers of `1 + i` (`fiber_is_the_powers_of_one_plus_i`), each a different
power for the first eight exponents (`the_eight_powers_are_distinct`). The negative of a fiber element is
in the fiber (`fiber_closed_under_negation`).

## §3 — every fiber is a translate

Over every signed axis there are exactly eight whole-level elements (`each_fiber_has_eight`), and for any
element reaching a direction, composing it with the eight of the first fiber gives exactly the eight
reaching that direction (`fiber_is_a_translate`). So `48 = 6 · 8` (`forty_eight_is_six_times_eight`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheWholeLevelsDoubleCoverTheTurns
import Mathlib

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace RET.Convergence.TheWholeLevelsFiberOverTheDirections

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (HH)
open RET.Convergence.ElementaryOperationsAreTheTrinarySubsets (TrinaryVertex)
open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Face opposite)
open RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels
  (mk levelElements rotOn axis sAxis vD vS vB)
open RET.Convergence.TheWholeLevelsDoubleCoverTheTurns (comp cpow)

/-! ## §1 — the directions -/

/-- **Where a whole-level element sends the first axis**: forward through it and back through its
conjugate, magnitude divided out. -/
def hopf (s : HH) : HH := rotOn s (axis vD)

/-- The six signed axes. -/
def signedAxes : List HH :=
  [axis vD, -axis vD, axis vS, -axis vS, axis vB, -axis vB]

/-- **F — every whole-level element sends the first axis to a signed axis.** -/
theorem hopf_lands_on_a_signed_axis : ∀ s ∈ levelElements, hopf s ∈ signedAxes := by decide

/-- **F — and every signed axis is reached.** -/
theorem every_signed_axis_is_reached : ∀ d ∈ signedAxes, ∃ s ∈ levelElements, hopf s = d := by
  decide

/-- The signed axis of a face: its vertex's axis, signed by its side. -/
def faceAxis (f : Face) : HH := sAxis f.1 f.2

/-- **F — the faces are the signed axes, one to one.** -/
theorem faceAxis_bijective :
    Function.Injective faceAxis ∧ ∀ d ∈ signedAxes, ∃ f : Face, faceAxis f = d := by
  refine ⟨by decide, by decide⟩

/-- **F — the opposite face is the negated axis.** -/
theorem opposite_face_is_the_negated_axis (f : Face) : faceAxis (opposite f) = -faceAxis f := by
  revert f; decide

/-! ## §2 — the fiber over the first axis is the previous doubling -/

/-- The whole-level elements sending the first axis to itself. -/
def fiber : List HH := levelElements.filter (fun s => hopf s = axis vD)

/-- **F — THE FIBER IS THE PREVIOUS DOUBLING.** A whole-level element sends the first axis to itself
exactly when its adjoined half is zero. -/
theorem fiber_iff_previous_level : ∀ s ∈ levelElements, (hopf s = axis vD ↔ s.im = 0) := by
  decide

/-- **F — there are eight.** -/
theorem fiber_card : fiber.length = 8 := by decide

/-- **F — they are the powers of `1 + i`.** -/
theorem fiber_is_the_powers_of_one_plus_i :
    ∀ s ∈ fiber, ∃ n ∈ [0, 1, 2, 3, 4, 5, 6, 7], cpow (mk 1 1 0 0) n = s := by
  decide

/-- **F — and the first eight powers are distinct, all in the fiber.** -/
theorem the_eight_powers_are_distinct :
    ([0, 1, 2, 3, 4, 5, 6, 7].map (cpow (mk 1 1 0 0))).Nodup ∧
    ∀ n ∈ [0, 1, 2, 3, 4, 5, 6, 7], cpow (mk 1 1 0 0) n ∈ fiber := by
  refine ⟨by decide, by decide⟩

/-- **F — the negative of a fiber element is in the fiber.** -/
theorem fiber_closed_under_negation : ∀ s ∈ fiber, -s ∈ fiber := by decide

/-! ## §3 — every fiber is a translate -/

/-- The whole-level elements reaching a direction. -/
def fiberOver (d : HH) : List HH := levelElements.filter (fun s => hopf s = d)

/-- **F — over every signed axis there are exactly eight.** -/
theorem each_fiber_has_eight : ∀ d ∈ signedAxes, (fiberOver d).length = 8 := by decide

/-- **F — EVERY FIBER IS A TRANSLATE OF THE FIRST.** For any element reaching a direction, composing it
with the first fiber gives exactly the elements reaching that direction. -/
theorem fiber_is_a_translate : ∀ s ∈ levelElements,
    (fiber.map (comp s)).Perm (fiberOver (hopf s)) := by
  decide +kernel

/-- **F — so the forty-eight are six directions times eight.** -/
theorem forty_eight_is_six_times_eight :
    levelElements.length = signedAxes.length * fiber.length ∧ signedAxes.Nodup := by
  refine ⟨by decide, by decide⟩

/-! ## §4 — capstone -/

/-- **F (capstone) — the whole levels fiber over the directions.**

(i) Sending the first axis through a whole-level element and back reaches exactly the six signed axes,
which are the six faces, the opposite face being the negated axis.
(ii) The elements reaching the first axis are exactly those of the previous doubling — eight, the powers
of `1 + i`, closed under negation.
(iii) Over every direction there are eight, a translate of the first fiber, and `48 = 6 · 8`. -/
theorem the_whole_levels_fiber_over_the_directions :
    (∀ s ∈ levelElements, hopf s ∈ signedAxes) ∧
    (∀ d ∈ signedAxes, ∃ s ∈ levelElements, hopf s = d) ∧
    (Function.Injective faceAxis ∧ ∀ d ∈ signedAxes, ∃ f : Face, faceAxis f = d) ∧
    (∀ f : Face, faceAxis (opposite f) = -faceAxis f) ∧
    (∀ s ∈ levelElements, (hopf s = axis vD ↔ s.im = 0)) ∧
    (∀ s ∈ fiber, ∃ n ∈ [0, 1, 2, 3, 4, 5, 6, 7], cpow (mk 1 1 0 0) n = s) ∧
    fiber.length = 8 ∧
    (∀ d ∈ signedAxes, (fiberOver d).length = 8) ∧
    (∀ s ∈ levelElements, (fiber.map (comp s)).Perm (fiberOver (hopf s))) ∧
    levelElements.length = signedAxes.length * fiber.length :=
  ⟨hopf_lands_on_a_signed_axis, every_signed_axis_is_reached, faceAxis_bijective,
   opposite_face_is_the_negated_axis, fiber_iff_previous_level, fiber_is_the_powers_of_one_plus_i,
   fiber_card, each_fiber_has_eight, fiber_is_a_translate, forty_eight_is_six_times_eight.1⟩

/-! ## Axiom footprint -/

#print axioms hopf_lands_on_a_signed_axis
#print axioms every_signed_axis_is_reached
#print axioms faceAxis_bijective
#print axioms opposite_face_is_the_negated_axis
#print axioms fiber_iff_previous_level
#print axioms fiber_card
#print axioms fiber_is_the_powers_of_one_plus_i
#print axioms the_eight_powers_are_distinct
#print axioms fiber_closed_under_negation
#print axioms each_fiber_has_eight
#print axioms fiber_is_a_translate
#print axioms forty_eight_is_six_times_eight
#print axioms the_whole_levels_fiber_over_the_directions

end RET.Convergence.TheWholeLevelsFiberOverTheDirections
