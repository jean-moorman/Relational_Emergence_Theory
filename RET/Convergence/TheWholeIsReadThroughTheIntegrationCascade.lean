/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheWholeIsReadThroughTheIntegrationCascade — the integration coupling, realized on the closure
  coordinate, sends a character to the collapse of its faithful transmission; the whole read through
  it reads the covers' completed passages balanced, its output sits where the granular-ambient
  coupling's two legs agree, and at every one of its nodes the ambient's law holds on the vanishing's
  reading; the faithful section's reading meets it exactly on the weld

## §1 — the integration coupling's output

Realized on the closure coordinate, the generator acts as the collapse of the faithful transmission
(`TheRealizationIsTheSpiral.spiral_intertwines_the_generator`; on the cover realization,
`TheReturnIsRealizedOnTheCover.the_radial_presentation_on_the_cover`). So the **integration output**
of a character `s` is defined as `gccCollapse (transmit s)` (`integrationOutput`), the point `½ + i·Im s`
(`integrationOutput_eq`), and the realized generator lands exactly there
(`the_realized_generator_is_the_integration_output`).

## §2 — the whole read through the integration cascade

`wholeReading s` is the spectral pole's reading of the covers' trace at the integration output. At that
output: the radial coordinate vanishes (`the_output_has_no_radial`); every cover's completed passage is
read balanced (`the_passages_are_balanced_at_the_output`); the granular-ambient coupling's section and
retraction agree (`the_legs_agree_at_the_output`); the output is a content of the whole family's carry
realization at height `Im s` (`the_output_is_a_whole_content`); and there the return leg's reading is the
forward leg's conjugated, the whole reading twice the forward leg's real part
(`the_whole_reading_is_twice_the_forward_real_part`).

## §3 — the ambient's law at every node of the whole reading

A **node of the whole reading** is a character at which it reads Nothing (`WholeNode`). Its output is a
node of the total (`the_output_of_a_whole_node_is_a_node`), it is a vanishing in the quarter-turned
coordinate at the real height `Im s` (`a_whole_node_is_a_vanishing_at_its_height`), and the ambient's law
holds on that vanishing's reading — a forward leg out of it returns each end as itself
(`the_ambient_law_holds_at_every_whole_node`).

## §4 — where the faithful section's reading meets it

The total's reading `spectralPoleReading` is read at the character itself, through the faithful section
alone. The two readings agree on the weld (`the_readings_agree_on_the_weld`). Every node of the section's
reading is a node of the whole reading at its own position exactly when every node of the section's
reading has depth `½` (`every_section_node_is_a_whole_node_at_its_position_iff`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.NothingsLawAtANodeIsTheConservationOfItsParts
import RET.Convergence.TheWholeFamilyCarryRealization
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheWholeIsReadThroughTheIntegrationCascade

open Complex
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.GranularAmbientViewAsPointing (transmit transmit_faithful radialDisp)
open RET.Convergence.TheSpectralPoleReadingIsUnique (spectralPoleReading)
open RET.Convergence.TheTotalsZeroIsTheClosure (totalNode)
open RET.Convergence.TheQuarterTurnReadsTheWeldAsTheReal (quarterTurn)
open RET.Convergence.TheArenasSymmetryIsTheEndsExchange (Vanishing binaryOrbit)
open RET.Convergence.TheVanishingsReadingIsNothing (readingCarrier ret a_forward_leg_exists_iff)
open RET.Convergence.NothingsLawAtANodeIsTheConservationOfItsParts
  (balance_iff_the_legs_agree the_legs_agree_iff_no_radial)
open RET.Convergence.TheWholeFamilyCarryRealization
  (realize realize_point forwardExponent at_a_content_the_total_is_twice_the_forward_real_part)
open RET.Convergence.TheTotalIsThePassage (legReading)

/-! ## §1 — the integration coupling's output -/

/-- The **integration output** of a character: the collapse of its faithful transmission. -/
noncomputable def integrationOutput (s : ℂ) : ℂ := gccCollapse (transmit s)

/-- **F — the integration output is `½ + i·Im s`.** -/
theorem integrationOutput_eq (s : ℂ) : integrationOutput s = 1 / 2 + (s.im : ℂ) * I := by
  unfold integrationOutput
  rw [transmit_faithful]
  apply Complex.ext <;> simp [gccCollapse]

theorem integrationOutput_re (s : ℂ) : (integrationOutput s).re = 1 / 2 := by
  rw [integrationOutput_eq]; simp

theorem integrationOutput_im (s : ℂ) : (integrationOutput s).im = s.im := by
  rw [integrationOutput_eq]; simp

/-- **F — THE REALIZED GENERATOR IS THE INTEGRATION OUTPUT.** On the closure coordinate the generator
`integrationF` acts as the collapse of the faithful transmission, at every winding and every bedrock
scale. -/
theorem the_realized_generator_is_the_integration_output {α : Type} (c : ℝ)
    (q : RET.Convergence.GPNStrongFullCouplingLaws.GenF α)
    (g : RET.Convergence.GPNStrongReturnFlow.GenC α) :
    RET.Convergence.TheRealizationIsTheSpiral.spiral c
        (RET.Convergence.GPNStrongFullCouplingLaws.integrationF q) g =
      integrationOutput (RET.Convergence.TheRealizationIsTheSpiral.spiral c q g) :=
  RET.Convergence.TheRealizationIsTheSpiral.spiral_intertwines_the_generator c g q

/-! ## §2 — the whole read through the integration cascade -/

/-- The **whole read through the integration cascade**: the spectral pole's reading of the covers' trace
at the integration output. -/
noncomputable def wholeReading (s : ℂ) : ℂ := spectralPoleReading (integrationOutput s)

/-- **F — the output carries no radial coordinate.** -/
theorem the_output_has_no_radial (s : ℂ) : radialDisp (integrationOutput s) = 0 := by
  simp [radialDisp, integrationOutput_re]

/-- **F — THE COVERS' COMPLETED PASSAGES ARE READ BALANCED AT THE OUTPUT.** -/
theorem the_passages_are_balanced_at_the_output (s : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    ‖((((n : ℝ) ^ 2 : ℝ)) : ℂ) ^ (-(integrationOutput s / 2))‖ =
      ‖((((n : ℝ) ^ 2 : ℝ)) : ℂ) ^ (-(1 / 2 - integrationOutput s / 2))‖ :=
  (balance_iff_the_legs_agree _).mpr ((the_legs_agree_iff_no_radial _).mpr (the_output_has_no_radial s))
    n hn

/-- **F — THE COUPLING'S SECTION AND RETRACTION AGREE AT THE OUTPUT.** -/
theorem the_legs_agree_at_the_output (s : ℂ) :
    gccCollapse (integrationOutput s) = transmit (integrationOutput s) :=
  (the_legs_agree_iff_no_radial _).mpr (the_output_has_no_radial s)

/-- **F — the output is a content of the whole family's carry realization, at height `Im s`.** -/
theorem the_output_is_a_whole_content (s : ℂ) (n : ℕ) :
    (realize (n, s.im)).2 = integrationOutput s := by
  rw [realize_point, integrationOutput_eq]

/-- **F — at the output the whole reading is twice the forward leg's real part.** -/
theorem the_whole_reading_is_twice_the_forward_real_part (s : ℂ) :
    wholeReading s = ((2 * (legReading (forwardExponent (0, s.im))).re : ℝ) : ℂ) := by
  unfold wholeReading
  rw [← the_output_is_a_whole_content s 0]
  exact at_a_content_the_total_is_twice_the_forward_real_part (0, s.im)

/-! ## §3 — the ambient's law at every node of the whole reading -/

/-- A **node of the whole reading**: the whole, read through the integration cascade, reads Nothing. -/
def WholeNode (s : ℂ) : Prop := wholeReading s = 0

theorem integrationOutput_ne_zero (s : ℂ) : integrationOutput s ≠ 0 := by
  intro h; have := congrArg Complex.re h; rw [integrationOutput_re] at this; norm_num at this

theorem integrationOutput_ne_one (s : ℂ) : integrationOutput s ≠ 1 := by
  intro h; have := congrArg Complex.re h; rw [integrationOutput_re] at this; norm_num at this

/-- **F — the output of a node of the whole reading is a node of the total.** -/
theorem the_output_of_a_whole_node_is_a_node {s : ℂ} (h : WholeNode s) :
    totalNode (integrationOutput s) :=
  ⟨integrationOutput_ne_zero s, integrationOutput_ne_one s, h⟩

theorem quarterTurn_height (s : ℂ) : quarterTurn (s.im : ℂ) = integrationOutput s := by
  rw [integrationOutput_eq]; unfold quarterTurn; ring

/-- **F — a node of the whole reading is a vanishing at its real height.** -/
theorem a_whole_node_is_a_vanishing_at_its_height {s : ℂ} (h : WholeNode s) :
    Vanishing (s.im : ℂ) := by
  show totalNode (quarterTurn (s.im : ℂ))
  rw [quarterTurn_height]
  exact the_output_of_a_whole_node_is_a_node h

/-- **F — THE AMBIENT'S LAW HOLDS AT EVERY NODE OF THE WHOLE READING.** The vanishing's reading is
positive Nothing, and a forward leg out of it returns each end of the binary orbit as itself. -/
theorem the_ambient_law_holds_at_every_whole_node {s : ℂ} (h : WholeNode s) :
    ∃ fwd : readingCarrier (s.im : ℂ) → binaryOrbit (s.im : ℂ), ∀ w, fwd (ret (s.im : ℂ) w) = w :=
  (a_forward_leg_exists_iff (a_whole_node_is_a_vanishing_at_its_height h)).mpr (Complex.conj_ofReal _)

/-! ## §4 — where the faithful section's reading meets it -/

/-- **F — on the weld the integration output is the character itself, and the two readings agree.** -/
theorem the_readings_agree_on_the_weld {s : ℂ} (hs : s.re = 1 / 2) :
    integrationOutput s = s ∧ wholeReading s = spectralPoleReading s := by
  have h : integrationOutput s = s := by
    apply Complex.ext
    · rw [integrationOutput_re, hs]
    · rw [integrationOutput_im]
  exact ⟨h, by unfold wholeReading; rw [h]⟩

/-- **F — the integration output is the character exactly on the weld.** -/
theorem integrationOutput_eq_self_iff (s : ℂ) : integrationOutput s = s ↔ s.re = 1 / 2 := by
  constructor
  · intro h; rw [← h, integrationOutput_re]
  · intro hs; exact (the_readings_agree_on_the_weld hs).1

/-- **F — every node of the section's reading is a node of the whole reading at its own position
exactly when every node of the section's reading has depth `½`.** -/
theorem every_section_node_is_a_whole_node_at_its_position_iff :
    (∀ s, totalNode s → WholeNode s ∧ integrationOutput s = s) ↔ ∀ s, totalNode s → s.re = 1 / 2 := by
  constructor
  · intro h s hs; exact (integrationOutput_eq_self_iff s).mp (h s hs).2
  · intro h s hs
    obtain ⟨heq, hread⟩ := the_readings_agree_on_the_weld (h s hs)
    exact ⟨by unfold WholeNode; rw [hread]; exact hs.2.2, heq⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — the whole is read through the integration cascade.**

(i) The integration coupling's realized generator is the collapse of the faithful transmission, whose
output is `½ + i·Im s`.
(ii) At the output the radial coordinate vanishes, every cover's completed passage is read balanced, the
granular-ambient coupling's legs agree, the output is a whole content, and the whole reading is twice the
forward leg's real part.
(iii) At every node of the whole reading the output is a node of the total, a vanishing at its real
height, and the ambient's law holds on the vanishing's reading.
(iv) The faithful section's reading agrees with the whole reading on the weld, and every node of the
section's reading is a node of the whole reading at its own position exactly when every such node has
depth `½`. -/
theorem the_whole_is_read_through_the_integration_cascade :
    (∀ s : ℂ, integrationOutput s = 1 / 2 + (s.im : ℂ) * I) ∧
    (∀ s : ℂ, radialDisp (integrationOutput s) = 0 ∧
      gccCollapse (integrationOutput s) = transmit (integrationOutput s)) ∧
    (∀ s : ℂ, ∀ n : ℕ, 1 ≤ n →
      ‖((((n : ℝ) ^ 2 : ℝ)) : ℂ) ^ (-(integrationOutput s / 2))‖ =
        ‖((((n : ℝ) ^ 2 : ℝ)) : ℂ) ^ (-(1 / 2 - integrationOutput s / 2))‖) ∧
    (∀ s : ℂ, wholeReading s = ((2 * (legReading (forwardExponent (0, s.im))).re : ℝ) : ℂ)) ∧
    (∀ s : ℂ, WholeNode s →
      totalNode (integrationOutput s) ∧ Vanishing (s.im : ℂ) ∧
      ∃ fwd : readingCarrier (s.im : ℂ) → binaryOrbit (s.im : ℂ), ∀ w, fwd (ret (s.im : ℂ) w) = w) ∧
    (∀ s : ℂ, s.re = 1 / 2 → wholeReading s = spectralPoleReading s) ∧
    ((∀ s, totalNode s → WholeNode s ∧ integrationOutput s = s) ↔ ∀ s, totalNode s → s.re = 1 / 2) :=
  ⟨integrationOutput_eq,
   fun s => ⟨the_output_has_no_radial s, the_legs_agree_at_the_output s⟩,
   the_passages_are_balanced_at_the_output,
   the_whole_reading_is_twice_the_forward_real_part,
   fun _ h => ⟨the_output_of_a_whole_node_is_a_node h, a_whole_node_is_a_vanishing_at_its_height h,
     the_ambient_law_holds_at_every_whole_node h⟩,
   fun _ hs => (the_readings_agree_on_the_weld hs).2,
   every_section_node_is_a_whole_node_at_its_position_iff⟩

/-! ## Axiom footprint -/

#print axioms integrationOutput_eq
#print axioms the_realized_generator_is_the_integration_output
#print axioms the_passages_are_balanced_at_the_output
#print axioms the_legs_agree_at_the_output
#print axioms the_whole_reading_is_twice_the_forward_real_part
#print axioms the_ambient_law_holds_at_every_whole_node
#print axioms the_readings_agree_on_the_weld
#print axioms every_section_node_is_a_whole_node_at_its_position_iff
#print axioms the_whole_is_read_through_the_integration_cascade

end RET.Convergence.TheWholeIsReadThroughTheIntegrationCascade
