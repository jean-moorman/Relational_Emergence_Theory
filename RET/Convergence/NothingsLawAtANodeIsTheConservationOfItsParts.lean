/-
Copyright (c) 2026 RET program. GPL-3.0.

# NothingsLawAtANodeIsTheConservationOfItsParts — a cover's completed passage, read through a character
  pair on the fold, is tilted between its two legs by exactly the granular-ambient coupling's radial
  coordinate of the character; so the passages are balanced exactly where the coupling's section and
  retraction agree; and at a vanishing, the ambient's law on the vanishing's reading, the agreement of the
  coupling's legs, and the balance of every passage are one statement

## §1 — the tilt is the coupling's radial coordinate

Cover `n`'s completed passage is the doubled cover `n·n`. On the fold its forward leg is read at `w` and its
return leg at `½ − w`. The two readings' moduli differ by exactly `n^{−2·radialDisp (2w)}`, where
`radialDisp` is `GranularAmbientViewAsPointing`'s radial coordinate (`the_passage_tilt`). Every passage is
balanced — the two legs read with one modulus — exactly when that coordinate vanishes
(`every_passage_is_balanced_iff`).

## §2 — the coupling's two vertices

The coupling's section is faithful and its retraction is the collapse
(`GranularAmbientViewAsPointing`); at the ambient vertex out-and-back is the identity, at the view vertex
it is the collapse (`SigmaTLegsOnTheWeldLine`). Section and retraction agree on a character exactly when
its radial coordinate vanishes (`the_legs_agree_iff_no_radial`), so the passages are balanced at `s/2`
exactly when the coupling's legs agree at `s` (`balance_iff_the_legs_agree`).

## §3 — at a vanishing

At a vanishing `z` (`TheArenasSymmetryIsTheEndsExchange.Vanishing`), with `s` the quarter-turned position,
the total's reading of the binary orbit is positive Nothing
(`TheVanishingsReadingIsNothing.the_vanishings_reading_is_positive_nothing`). Three statements are
equivalent there (`at_a_vanishing_the_three_are_one`):

* the ambient's law on the vanishing's reading: a forward leg out of it returns each end as itself;
* the coupling's section and retraction agree at `s`;
* every cover's completed passage is read balanced at `s/2`.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheVanishingsReadingIsNothing
import RET.Convergence.SigmaTLegsOnTheWeldLine
import RET.Convergence.TheCoversReadThroughTheirCharacters
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.NothingsLawAtANodeIsTheConservationOfItsParts

open Complex
open RET.Convergence.GranularAmbientViewAsPointing
  (transmit radialDisp collapse_eq_transmit_iff_onLine closure_is_radial_vanishing)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.TheCoversReadThroughTheirCharacters
  (the_radial_face_is_the_weight the_covers_are_neutral_iff)
open RET.Convergence.TheQuarterTurnReadsTheWeldAsTheReal (quarterTurn)
open RET.Convergence.TheArenasSymmetryIsTheEndsExchange (Vanishing binaryOrbit)
open RET.Convergence.TheVanishingsReadingIsNothing
  (readingCarrier ret the_vanishings_reading_is_positive_nothing a_forward_leg_exists_iff)
open RET.Philosophy.Q1ImpossibilityOfAbsencePositive (PositiveNothing)

/-! ## §1 — the tilt is the coupling's radial coordinate -/

theorem radialDisp_two_mul (w : ℂ) : radialDisp (2 * w) = 2 * w.re - 1 / 2 := by
  simp [radialDisp]

/-- **F — THE PASSAGE TILT.** For every cover `n ≥ 1`, the forward leg's reading `(n·n)^{−w}` and the
return leg's reading `(n·n)^{−(½−w)}` differ in modulus by `n^{−2·radialDisp (2w)}`. -/
theorem the_passage_tilt {n : ℕ} (hn : 1 ≤ n) (w : ℂ) :
    ‖((((n : ℝ) ^ 2 : ℝ)) : ℂ) ^ (-w)‖
      = ‖((((n : ℝ) ^ 2 : ℝ)) : ℂ) ^ (-(1 / 2 - w))‖ * (n : ℝ) ^ (-2 * radialDisp (2 * w)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [the_radial_face_is_the_weight ha, the_radial_face_is_the_weight ha, radialDisp_two_mul]
  have hsq : ((n : ℝ) ^ 2) = (n : ℝ) ^ (2 : ℝ) := by norm_cast
  rw [hsq, ← Real.rpow_mul hn0.le, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
  congr 1
  simp
  ring

/-- **F — EVERY PASSAGE IS BALANCED EXACTLY WHEN THE CHARACTER'S RADIAL COORDINATE VANISHES.** -/
theorem every_passage_is_balanced_iff (w : ℂ) :
    (∀ n : ℕ, 1 ≤ n →
      ‖((((n : ℝ) ^ 2 : ℝ)) : ℂ) ^ (-w)‖ = ‖((((n : ℝ) ^ 2 : ℝ)) : ℂ) ^ (-(1 / 2 - w))‖) ↔
      radialDisp (2 * w) = 0 := by
  rw [the_covers_are_neutral_iff, radialDisp_two_mul]
  constructor <;> intro h <;> linarith

/-! ## §2 — the coupling's two vertices -/

/-- **F — the coupling's section and retraction agree on a character exactly when its radial coordinate
vanishes.** -/
theorem the_legs_agree_iff_no_radial (s : ℂ) : gccCollapse s = transmit s ↔ radialDisp s = 0 := by
  rw [collapse_eq_transmit_iff_onLine, closure_is_radial_vanishing]

/-- **F — THE PASSAGES ARE BALANCED AT `s/2` EXACTLY WHEN THE COUPLING'S LEGS AGREE AT `s`.** -/
theorem balance_iff_the_legs_agree (s : ℂ) :
    (∀ n : ℕ, 1 ≤ n →
      ‖((((n : ℝ) ^ 2 : ℝ)) : ℂ) ^ (-(s / 2))‖ =
        ‖((((n : ℝ) ^ 2 : ℝ)) : ℂ) ^ (-(1 / 2 - s / 2))‖) ↔
      gccCollapse s = transmit s := by
  rw [every_passage_is_balanced_iff, the_legs_agree_iff_no_radial,
    show 2 * (s / 2) = s by ring]

/-- **F (re-exported) — at the ambient vertex the coupling is the identity; at the view vertex it is the
collapse.** -/
theorem the_two_vertices :
    (∀ a : RET.Convergence.SigmaTLegsOnTheWeldLine.AmbientRegister,
      RET.Convergence.SigmaTLegsOnTheWeldLine.sigmaTLegs.fwd
        (RET.Convergence.SigmaTLegsOnTheWeldLine.sigmaTLegs.ret a) = a) ∧
    (∀ s : ℂ, (RET.Convergence.SigmaTLegsOnTheWeldLine.sigmaTLegs.ret
        (RET.Convergence.SigmaTLegsOnTheWeldLine.sigmaTLegs.fwd (s - 1 / 2)) : ℂ) + 1 / 2 =
      gccCollapse s) :=
  ⟨RET.Convergence.SigmaTLegsOnTheWeldLine.section_then_retraction_is_the_identity,
   RET.Convergence.SigmaTLegsOnTheWeldLine.retraction_then_section_is_the_collapse⟩

/-! ## §3 — at a vanishing -/

/-- **F — AT A VANISHING THE THREE ARE ONE.** At a vanishing `z`, with `s = quarterTurn z`: a forward leg
out of the vanishing's reading returning each end as itself exists exactly when the coupling's section
and retraction agree at `s`, exactly when every cover's completed passage is read balanced at `s/2`. -/
theorem at_a_vanishing_the_three_are_one {z : ℂ} (hz : Vanishing z) :
    PositiveNothing (readingCarrier z) ∧
    ((∃ fwd : readingCarrier z → binaryOrbit z, ∀ w, fwd (ret z w) = w) ↔
      gccCollapse (quarterTurn z) = transmit (quarterTurn z)) ∧
    (gccCollapse (quarterTurn z) = transmit (quarterTurn z) ↔
      ∀ n : ℕ, 1 ≤ n →
        ‖((((n : ℝ) ^ 2 : ℝ)) : ℂ) ^ (-(quarterTurn z / 2))‖ =
          ‖((((n : ℝ) ^ 2 : ℝ)) : ℂ) ^ (-(1 / 2 - quarterTurn z / 2))‖) := by
  refine ⟨the_vanishings_reading_is_positive_nothing hz, ?_, (balance_iff_the_legs_agree _).symm⟩
  rw [a_forward_leg_exists_iff hz, collapse_eq_transmit_iff_onLine,
    RET.Convergence.TheNodesFormTheKleinOrbits.a_node_is_fixed_by_conjugation_iff_on_the_weld]

/-! ## §4 — capstone -/

/-- **F (capstone) — Nothing's law at a node is the conservation of its parts.**

(i) A cover's completed passage, read through the fold's character pair, is tilted between its legs by
`n^{−2·radialDisp (2w)}`; every passage is balanced exactly when that radial coordinate vanishes.
(ii) The granular-ambient coupling's section and retraction agree on a character exactly when its radial
coordinate vanishes; so the passages are balanced at `s/2` exactly when the coupling's legs agree at `s`;
at the ambient vertex the coupling is the identity and at the view vertex the collapse.
(iii) At a vanishing the total's reading is positive Nothing, and the ambient's law on that reading, the
agreement of the coupling's legs, and the balance of every passage are one statement. -/
theorem nothings_law_at_a_node_is_the_conservation_of_its_parts :
    (∀ (n : ℕ), 1 ≤ n → ∀ w : ℂ,
      ‖((((n : ℝ) ^ 2 : ℝ)) : ℂ) ^ (-w)‖
        = ‖((((n : ℝ) ^ 2 : ℝ)) : ℂ) ^ (-(1 / 2 - w))‖ * (n : ℝ) ^ (-2 * radialDisp (2 * w))) ∧
    (∀ s : ℂ, gccCollapse s = transmit s ↔ radialDisp s = 0) ∧
    (∀ s : ℂ, (∀ n : ℕ, 1 ≤ n →
      ‖((((n : ℝ) ^ 2 : ℝ)) : ℂ) ^ (-(s / 2))‖ =
        ‖((((n : ℝ) ^ 2 : ℝ)) : ℂ) ^ (-(1 / 2 - s / 2))‖) ↔ gccCollapse s = transmit s) ∧
    (∀ z : ℂ, Vanishing z →
      PositiveNothing (readingCarrier z) ∧
      ((∃ fwd : readingCarrier z → binaryOrbit z, ∀ w, fwd (ret z w) = w) ↔
        gccCollapse (quarterTurn z) = transmit (quarterTurn z))) :=
  ⟨fun _ hn w => the_passage_tilt hn w, the_legs_agree_iff_no_radial, balance_iff_the_legs_agree,
   fun _ hz => ⟨(at_a_vanishing_the_three_are_one hz).1, (at_a_vanishing_the_three_are_one hz).2.1⟩⟩

/-! ## Axiom footprint -/

#print axioms the_passage_tilt
#print axioms every_passage_is_balanced_iff
#print axioms the_legs_agree_iff_no_radial
#print axioms balance_iff_the_legs_agree
#print axioms the_two_vertices
#print axioms at_a_vanishing_the_three_are_one
#print axioms nothings_law_at_a_node_is_the_conservation_of_its_parts

end RET.Convergence.NothingsLawAtANodeIsTheConservationOfItsParts
