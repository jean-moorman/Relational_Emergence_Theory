/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheLegIsTheReadingDirection — a corner's leg is the direction its body's passage is read in: forward
  from the source, built from vertices, or in return from the sink, cut by faces; it is the unique
  direction in which the flex keeps what is read first; and so the dual, reversing the passage, flips
  the leg, and the flex keeps it, as consequences

## §1 — reading a passage in a direction

A body's reading on the four-advance passage (`TheDualIsThePassageReversed.bodyReading`) is read in a
direction (`readIn`): the forward leg reads it from the source end, the return leg from the sink end, which
is the reversed reading. Read forward, the first count after the end is the vertices; read in return, it
is the faces (`the_first_count_read`). Reading the reversed passage in a direction is reading the passage
in the switched direction (`readIn_reverse`).

## §2 — the leg is the direction the flex keeps

The flex **keeps** a direction at a corner when the corner's body and its flexed body have the same first
count read in that direction (`FlexKeeps`).

  > **`flexKeeps_iff`** — at every corner the flex keeps exactly one direction, and it is the corner's
  > leg.

What is kept is the twelve: read on its leg, every corner's first count is `12`
(`what_the_flex_keeps_is_twelve`). The cycle's first corner is read forward
(`the_cycle_begins_forward`).

## §3 — the dual flips the leg, and the flex keeps it

The dual reverses each body's reading and commutes with the flex, so it carries the kept direction at a
corner to the switched direction at the dual corner (`flexKeeps_dualOp`); the flex carries the kept
direction at a corner to itself at the flexed corner (`flexKeeps_flexOp`). Hence, for **any** assignment
of legs that is the kept direction at every corner:

  > **`the_dual_flips_the_kept_leg`** — the dual's leg is the leg swapped;
  > **`the_flex_keeps_the_kept_leg`** — the flex's leg is the same leg;

and `cornerLeg_dualOp`, `cornerLeg_flexOp` follow (`cornerLeg_dualOp_from_the_passage`,
`cornerLeg_flexOp_from_the_passage`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheDualIsThePassageReversed
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheLegIsTheReadingDirection

open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)
open RET.Convergence.TheLegsForceTheDoubling (legSwap legSwap_involutive)
open RET.Convergence.JitterbugHalfSystolePassage
  (PolyCount Corner flexOp dualOp ops_involutive commuting_square)
open RET.Convergence.TheDualIsThePassageReversed
  (bodyReading reverseReading reverseReading_involutive the_corner_dual_is_reversal_and_leg_switch)
open RET.Convergence.TheCornersAreTheLegPresentations (cornerLeg)

/-! ## §1 — reading a passage in a direction -/

/-- A reading **read in a direction**: forward from the source end, in return from the sink end. -/
def readIn : Leg → (Fin 5 → ℕ) → (Fin 5 → ℕ)
  | .forward, r => r
  | .back, r => reverseReading r

/-- **F — read forward, the first count is the vertices; read in return, the faces.** -/
theorem the_first_count_read (p : PolyCount) :
    readIn .forward (bodyReading p) 1 = p.V ∧ readIn .back (bodyReading p) 1 = p.F :=
  ⟨rfl, rfl⟩

/-- **F — reading the reversed passage in a direction is reading it in the switched direction.** -/
theorem readIn_reverse (l : Leg) (r : Fin 5 → ℕ) :
    readIn l (reverseReading r) = readIn (legSwap l) r := by
  cases l
  · rfl
  · exact reverseReading_involutive r

/-! ## §2 — the leg is the direction the flex keeps -/

/-- The flex **keeps** the direction `l` at the corner `c`: the first count read in `l` is the same on
the corner's body and on its flexed body. -/
def FlexKeeps (c : Corner) (l : Leg) : Prop :=
  readIn l (bodyReading (flexOp c).count) 1 = readIn l (bodyReading c.count) 1

instance (c : Corner) (l : Leg) : Decidable (FlexKeeps c l) := by
  unfold FlexKeeps; infer_instance

/-- **F — AT EVERY CORNER THE FLEX KEEPS EXACTLY ONE DIRECTION, AND IT IS THE CORNER'S LEG.** -/
theorem flexKeeps_iff (c : Corner) (l : Leg) : FlexKeeps c l ↔ l = cornerLeg c := by
  cases c <;> cases l <;> decide

/-- **F — what the flex keeps is the twelve.** -/
theorem what_the_flex_keeps_is_twelve (c : Corner) :
    readIn (cornerLeg c) (bodyReading c.count) 1 = 12 := by
  cases c <;> rfl

/-- **F — the cycle's first corner is read forward.** -/
theorem the_cycle_begins_forward : FlexKeeps .equilibriumPrimal .forward := by decide

/-! ## §3 — the dual flips the leg, and the flex keeps it -/

theorem reading_dualOp (c : Corner) :
    bodyReading (dualOp c).count = reverseReading (bodyReading c.count) :=
  (the_corner_dual_is_reversal_and_leg_switch c).1

/-- **F — the dual carries the kept direction to the switched direction.** -/
theorem flexKeeps_dualOp (c : Corner) (l : Leg) :
    FlexKeeps (dualOp c) (legSwap l) ↔ FlexKeeps c l := by
  unfold FlexKeeps
  rw [← commuting_square, reading_dualOp, reading_dualOp, readIn_reverse, readIn_reverse,
    legSwap_involutive]

/-- **F — the flex carries the kept direction to itself.** -/
theorem flexKeeps_flexOp (c : Corner) (l : Leg) : FlexKeeps (flexOp c) l ↔ FlexKeeps c l := by
  unfold FlexKeeps
  rw [(ops_involutive c).1]
  exact eq_comm

/-- **F — THE DUAL FLIPS THE LEG.** For any assignment of legs that is the kept direction at every
corner, the dual's leg is the leg swapped. -/
theorem the_dual_flips_the_kept_leg (leg : Corner → Leg)
    (h : ∀ c l, FlexKeeps c l ↔ l = leg c) (c : Corner) : leg (dualOp c) = legSwap (leg c) := by
  have hc : FlexKeeps c (leg c) := (h c (leg c)).mpr rfl
  exact ((h (dualOp c) (legSwap (leg c))).mp ((flexKeeps_dualOp c (leg c)).mpr hc)).symm

/-- **F — THE FLEX KEEPS THE LEG.** -/
theorem the_flex_keeps_the_kept_leg (leg : Corner → Leg)
    (h : ∀ c l, FlexKeeps c l ↔ l = leg c) (c : Corner) : leg (flexOp c) = leg c := by
  have hc : FlexKeeps c (leg c) := (h c (leg c)).mpr rfl
  exact ((h (flexOp c) (leg c)).mp ((flexKeeps_flexOp c (leg c)).mpr hc)).symm

/-- **F — so `cornerLeg_dualOp` is a consequence of the passage.** -/
theorem cornerLeg_dualOp_from_the_passage (c : Corner) :
    cornerLeg (dualOp c) = legSwap (cornerLeg c) :=
  the_dual_flips_the_kept_leg cornerLeg flexKeeps_iff c

/-- **F — and so is `cornerLeg_flexOp`.** -/
theorem cornerLeg_flexOp_from_the_passage (c : Corner) : cornerLeg (flexOp c) = cornerLeg c :=
  the_flex_keeps_the_kept_leg cornerLeg flexKeeps_iff c

/-- **F — any two assignments of the kept direction agree.** -/
theorem the_kept_leg_is_unique (leg leg' : Corner → Leg)
    (h : ∀ c l, FlexKeeps c l ↔ l = leg c) (h' : ∀ c l, FlexKeeps c l ↔ l = leg' c) :
    leg = leg' := by
  funext c
  exact (h' c (leg c)).mp ((h c (leg c)).mpr rfl)

/-! ## §4 — capstone -/

/-- **F (capstone) — the leg is the reading direction.**

(i) Read forward the first count is the vertices, in return the faces; reading the reversed passage is
reading in the switched direction.
(ii) At every corner the flex keeps exactly one direction — the corner's leg — and what it keeps is the
twelve; the cycle's first corner is read forward.
(iii) The dual carries the kept direction to the switched one and the flex to itself, so for any
assignment of the kept direction the dual flips the leg and the flex keeps it; the assignment is unique,
and `cornerLeg`'s laws follow. -/
theorem the_leg_is_the_reading_direction :
    (∀ (l : Leg) (r : Fin 5 → ℕ), readIn l (reverseReading r) = readIn (legSwap l) r) ∧
    (∀ (c : Corner) (l : Leg), FlexKeeps c l ↔ l = cornerLeg c) ∧
    (∀ c : Corner, readIn (cornerLeg c) (bodyReading c.count) 1 = 12) ∧
    (∀ leg : Corner → Leg, (∀ c l, FlexKeeps c l ↔ l = leg c) →
      ∀ c, leg (dualOp c) = legSwap (leg c) ∧ leg (flexOp c) = leg c) ∧
    (∀ leg leg' : Corner → Leg, (∀ c l, FlexKeeps c l ↔ l = leg c) →
      (∀ c l, FlexKeeps c l ↔ l = leg' c) → leg = leg') :=
  ⟨readIn_reverse, flexKeeps_iff, what_the_flex_keeps_is_twelve,
   fun leg h c => ⟨the_dual_flips_the_kept_leg leg h c, the_flex_keeps_the_kept_leg leg h c⟩,
   the_kept_leg_is_unique⟩

/-! ## Axiom footprint -/

#print axioms readIn_reverse
#print axioms flexKeeps_iff
#print axioms flexKeeps_dualOp
#print axioms flexKeeps_flexOp
#print axioms the_dual_flips_the_kept_leg
#print axioms cornerLeg_dualOp_from_the_passage
#print axioms cornerLeg_flexOp_from_the_passage
#print axioms the_leg_is_the_reading_direction

end RET.Convergence.TheLegIsTheReadingDirection
