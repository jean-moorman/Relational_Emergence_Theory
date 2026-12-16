/-
Copyright (c) 2026 RET program. GPL-3.0.

# The weld carries one conjunct per register, and the pair carrier's three conditions nest strictly —
  separated by the deck's full turn and its half turn

## ⚠ The filename and namespace are legacy

This module was first written to attribute an identification to **position V** of the coupling
passage, by a complementarity argument: the granular carry was said to convey the radial and the
internal face to convey the isometric, so each left the other register free. **That argument is
withdrawn.** `transmit_faithful` proves the carry is the *identity map*, which conveys both registers
and eliminates neither, so the complementarity had only one genuine half and could not type anything.

The mathematics below never depended on that argument and stands unchanged. It is a result about the
**pair carrier**, not about any position of the passage. The filename and namespace are retained only
because renaming would mean deleting a Lean file; nothing in the module now claims what they say.

## The weld's two conjuncts differ in strictness

`PairedSpiralTension.weld_is_both_registers` splits the weld, and the halves are **not** the same kind
of condition:

  > `Welded P → P.hi.re = P.lo.re  ∧  ∃ n : ℤ, P.hi.im − P.lo.im = n · pitch`

The radial conjunct is **exact agreement**; the isometric conjunct is agreement **modulo the deck**.
One predicate, two registers, two grades of strictness.

## Three conditions, nested strictly

  > `P.hi = P.lo`  ⊊  `Welded P`  ⊊  `P.hi.re = P.lo.re`

Both inclusions are strict, and neither witness is arbitrary:

  * the **full turn** — tension `pitch · i`, reading `1` — is welded and not coincident;
  * the **half turn** — tension `(pitch/2) · i`, reading `−1` (`mirror_at_half_deck`) — agrees
    radially and is not welded.

And the quarter turn is the mediator whose square is the half (`mediator_at_quarter_deck`,
`mediator_sq_is_mirror` : `i² = −1`). Those three deck facts are what
`TheCycleInstantiatedAtTheInnerLevels` records as a level "exhibiting the isometric half-turn together
with the quarter it is the square of"; here they are the **separations between the three conditions**.

So the three are not unrelated predicates. They are one weld read at three strictnesses, with the
deck's own subdivisions as the steps between them.

## Honest scope

F (0-sorry, no `native_decide`, this module): the weld's two register-typed conjuncts; the radial
conjunct as a condition in its own right; the half-turn witness, its radial agreement and its failure
to be welded; the three-fold nesting with both inclusions strict; the separating readings `1` and
`−1`; and the quarter-squares-to-the-half relation.

**Not claimed**: that any of the three is the identification at any particular position of the
passage. The complementarity argument that once supported such an attribution is withdrawn, and
nothing has replaced it here. Nor is it claimed that these are the only conditions available on the
carrier.
-/

import RET.Neuro.PositionThreeIdentifiesOnTheDeck
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.PositionFiveIdentifiesRadially

open RET.Neuro.PairedSpiralTension
  (Pair tension Welded welded_iff_deck weld_is_both_registers weld_forces_radial_agreement
   mirror_at_half_deck mediator_at_quarter_deck mediator_sq_is_mirror)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (pitch spiralRead deckGen_ne_zero)
open RET.Neuro.PositionThreeIdentifiesOnTheDeck
  (oneWindingApart oneWindingApart_tension oneWindingApart_welded oneWindingApart_not_coincident
   exact_coincidence_is_welded)

/-! ## §1 — the weld's two register-typed conjuncts -/

/-- **F (re-exported) — THE WELD IS TWO CONJUNCTS, ONE PER REGISTER**, and they differ in
strictness: the radial is exact agreement, the isometric is agreement modulo the deck. -/
theorem the_weld_is_two_register_conjuncts (P : Pair) (h : Welded P) :
    P.hi.re = P.lo.re ∧ ∃ n : ℤ, P.hi.im - P.lo.im = (n : ℝ) * pitch :=
  weld_is_both_registers P h

/-- The **radial conjunct** alone, as a condition in its own right: exact agreement in the measured
register, isometric unconstrained. -/
def RadialAgree (P : Pair) : Prop := P.hi.re = P.lo.re

/-- **F (re-exported) — every weld satisfies the radial conjunct.** -/
theorem welded_implies_radialAgree (P : Pair) (h : Welded P) : RadialAgree P :=
  weld_forces_radial_agreement P h

/-! ## §2 — the half-turn point: radially agreeing, not welded -/

/-- The pair separating the radial conjunct from the weld: its two sides differ by **half** a
winding. -/
noncomputable def halfWindingApart : Pair := ⟨((pitch / 2 : ℝ) : ℂ) * Complex.I, 0⟩

/-- **F — its tension is the half-deck point.** -/
theorem halfWindingApart_tension :
    tension halfWindingApart = ((pitch / 2 : ℝ) : ℂ) * Complex.I := by
  show ((pitch / 2 : ℝ) : ℂ) * Complex.I - 0 = _
  ring

/-- **F — it agrees radially**: a deck point is purely isometric, so both real parts are zero. -/
theorem halfWindingApart_radialAgree : RadialAgree halfWindingApart := by
  show (((pitch / 2 : ℝ) : ℂ) * Complex.I).re = (0 : ℂ).re
  simp

/-- **F — but it is NOT welded**: its reading is the mirror `−1`, not the unit. -/
theorem halfWindingApart_not_welded : ¬ Welded halfWindingApart := by
  intro h
  have hread : spiralRead (tension halfWindingApart) = 1 := h
  rw [halfWindingApart_tension, mirror_at_half_deck] at hread
  exact absurd hread (by norm_num)

/-! ## §3 — the three conditions are nested, strictly -/

/-- **F — the nesting.** Exact coincidence implies the weld, and the weld implies radial
agreement. -/
theorem the_three_are_nested (P : Pair) :
    (P.hi = P.lo → Welded P) ∧ (Welded P → RadialAgree P) :=
  ⟨exact_coincidence_is_welded P, welded_implies_radialAgree P⟩

/-- **F — and both inclusions are STRICT.** The full-turn point is welded and not coincident; the
half-turn point agrees radially and is not welded. Three distinct conditions, not one predicate under
three names. -/
theorem the_nesting_is_strict :
    (Welded oneWindingApart ∧ oneWindingApart.hi ≠ oneWindingApart.lo) ∧
    (RadialAgree halfWindingApart ∧ ¬ Welded halfWindingApart) :=
  ⟨⟨oneWindingApart_welded, oneWindingApart_not_coincident⟩,
   ⟨halfWindingApart_radialAgree, halfWindingApart_not_welded⟩⟩

/-! ## §4 — the separations are the deck's full turn and half turn -/

/-- **F — the separations, with their readings.** The full turn reads `1` and separates exact
coincidence from the weld; the half turn reads `−1` and separates the weld from radial agreement. The
two steps between the three conditions are the deck's own subdivision. -/
theorem the_separations_are_deck_subdivisions :
    spiralRead (tension oneWindingApart) = 1 ∧
    spiralRead (tension halfWindingApart) = -1 := by
  refine ⟨oneWindingApart_welded, ?_⟩
  rw [halfWindingApart_tension]
  exact mirror_at_half_deck

/-- **F (re-exported) — and the quarter turn is the mediator whose square is the half.** -/
theorem the_quarter_mediates :
    spiralRead (((pitch / 4 : ℝ) : ℂ) * Complex.I) = Complex.I ∧
    spiralRead (((pitch / 2 : ℝ) : ℂ) * Complex.I) = -1 ∧
    Complex.I ^ 2 = -1 :=
  ⟨mediator_at_quarter_deck, mirror_at_half_deck, mediator_sq_is_mirror⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — one weld, three strictnesses, two deck steps.**

(i) The weld carries **one conjunct per register**, and they differ in strictness: the radial is exact
agreement, the isometric is agreement modulo the deck.
(ii) The three conditions nest — `hi = lo` ⊊ `Welded` ⊊ `hi.re = lo.re` — and both inclusions are
strict.
(iii) The separating witnesses are the deck's **full turn** (reading `1`) and its **half turn**
(reading `−1`), with the quarter turn the mediator whose square is the half. -/
theorem one_weld_three_strictnesses :
    (∀ P : Pair, Welded P →
      P.hi.re = P.lo.re ∧ ∃ n : ℤ, P.hi.im - P.lo.im = (n : ℝ) * pitch) ∧
    (∀ P : Pair, (P.hi = P.lo → Welded P) ∧ (Welded P → RadialAgree P)) ∧
    (Welded oneWindingApart ∧ oneWindingApart.hi ≠ oneWindingApart.lo) ∧
    (RadialAgree halfWindingApart ∧ ¬ Welded halfWindingApart) ∧
    (spiralRead (tension oneWindingApart) = 1 ∧
      spiralRead (tension halfWindingApart) = -1) ∧
    (Complex.I ^ 2 = -1) :=
  ⟨the_weld_is_two_register_conjuncts, the_three_are_nested,
   the_nesting_is_strict.1, the_nesting_is_strict.2,
   the_separations_are_deck_subdivisions, mediator_sq_is_mirror⟩

/-! ## Axiom footprint -/

#print axioms the_weld_is_two_register_conjuncts
#print axioms welded_implies_radialAgree
#print axioms halfWindingApart_tension
#print axioms halfWindingApart_radialAgree
#print axioms halfWindingApart_not_welded
#print axioms the_three_are_nested
#print axioms the_nesting_is_strict
#print axioms the_separations_are_deck_subdivisions
#print axioms the_quarter_mediates
#print axioms one_weld_three_strictnesses

end RET.Neuro.PositionFiveIdentifiesRadially
