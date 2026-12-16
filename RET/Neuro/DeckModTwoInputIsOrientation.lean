/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.DeckModTwoInputIsOrientation — the deck's mod-2 register can receive a closure's
  orientation and provably cannot receive its rotational sense; the two are independent
  coordinates of one position, each with its own register

`AmbientDeckIsSixfold` gives the ambient's deck two refinements — orientation at modulus `2`,
aspect at modulus `3` — and the ratified grammar drives the aspect by the closure count. This
module settles what drives the modulus-2 coordinate, between the two candidate per-closure signs:

  * the **inverse-pair sense** (`SignedStepFromOrder.stepSign` / `step12 < 0`): which of the two
    generators of its cyclic subgroup a modulation is — clockwise or counterclockwise against the
    deck's own advance;
  * the **orientation character** (`sign Re`, MODEL.md §5's shaft product
    `sign(Re(q_basal · q_apical))`): the sector structure `MirrorSectorsOfModulation` ships as
    preserving / fixed / reversing.

The answer is not a selection between two candidates for one role. By
`real_part_is_cos_of_step`, `Re q = cos (2π · step q)`: the sense is the **sine-side** of the
composite's position (which way round) and the orientation is its **cosine-side** (which pole of
the minimal binary it sits nearer). They are independent coordinates of one position
(`same_sense_different_orientation`, `same_orientation_opposite_sense`), and the register's own
type does the selecting:

  1. **A `ZMod 2` register has no direction.** `(1 : ZMod 2) = −1` — every nonzero step is the
     involution, so the only receivable per-closure content is *flip or no-flip*.
  2. **The signed step dies at that register.** Its mod-2 shadow is conjugation-blind
     (`stepShadow_conj_blind` — `−x = x` kills exactly the inverse-pair distinction) and
     mirror-blind (`stepShadow_mirror_blind`); what survives is only the mediator indicator
     (`stepShadow_is_the_mediator_indicator`). The sense is *not receivable*: its content is the
     kernel of the map into the register. Consistently, its own reference direction is the unit's
     intrinsic advance (`SignedStepFromOrder`'s scope note) — a within-level, per-channel object:
     it is what types inhibition (`InhibitionIsTheNegativeGenerator`), and it does not cross the
     coupling (emission is a function of winding alone; the composite hides its constituents,
     `DrivenUnit.composite_hides_afferents`).
  3. **The orientation character is exactly what the register receives.** It is pole-valued
     (`orientChar_at_the_poles` — its nonzero values are anchored by the two central elements, the
     minimal binary itself), **conjugation-invariant** (`orientChar_conj_invariant` — well-defined
     on a closure regardless of which generator composed it), and **mirror-equivariant**
     (`orientChar_mirror_equivariant` — it flips exactly with the involution the register's
     dynamic is). Reversing composite → flip; preserving composite → no flip. Its zero locus is
     the mediator class, and that zero is the *half-flip*, not an absence: an order-4 composite
     squares to the mirror (`mediator_is_the_half_flip`), so mediator-class closures deliver the
     exchange only in pairs — `MirrorPoleSynchrony`'s event structure appearing at the deck.

`orientChar_is_pole_proximity` states the cosine-side content with no analysis: on the `ℤ/12`
circle the two poles sit six apart, so three twelfths (the quarter) is the equidistant point;
the character is `+1` strictly nearer the identity pole, `−1` strictly nearer the mirror pole,
`0` at equidistance. At the count register the same character is the half-turn parity
(`OrientationBinaryAndSystoleDoubling.halfTurn_eq_orient`, values `e^{iπk} = ±1` — the poles
again); `CouplingLegsAndAmbientFaces.face_is_orientation` says the ambient's two faces *are* this
character, which is the input-side coherence of `AmbientDeckIsSixfold`'s role-exchange reading:
the only closure character the modulus-2 register can receive is the one the ambient's faces
already carry.

## Honest scope

Derived here (0-sorry, no `native_decide`, decided over the constructed group): the register's
two-state/no-direction type; the death of the signed step at that register (conj-blind,
mirror-blind, mediator-indicator residue); the orientation character's counts `9/6/9`, its two
invariances, its pole anchoring and pole-proximity content, the half-flip at its zero, and the
independence of the two characters.

Carried, not established here: that the argument the character is evaluated on is the closing
coincidence's composite modulation (`DrivenUnit`'s aggregate — one element of the same group);
the attachment of the deck's modulus-2 to the ambient's role exchange
(`AmbientDeckIsSixfold`'s identified step — this module adds input-side coherence, not a proof).
Flagged for the instrument: the implementation's `orad · oiso` proxy is *not* shown to compute
`sign (Re composite)`; making the act read the composite's own real-part sign is the
implementation step this module licenses.
-/

import RET.Neuro.SignedStepFromOrder
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.DeckModTwoInputIsOrientation

open RET.Neuro.BinaryTetrahedralUnits RET.Neuro.TwoTGateWidths
open RET.Neuro.SignedStepFromOrder (step12 stepClass)

/-! ## §1 — a `ZMod 2` register has no direction, so a sense is not receivable -/

/-- **The mod-2 register's one nonzero step is its own negative.** There is no clockwise or
counterclockwise in `ZMod 2`; the only receivable content is flip / no-flip. -/
theorem modTwo_has_no_direction : (1 : ZMod 2) = -1 := by decide

/-- **And it has exactly the two states.** -/
theorem modTwo_two_states : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

/-- The signed step's **shadow** in the mod-2 register. -/
def stepShadow (q : HQ) : ZMod 2 := ((step12 q : ℤ) : ZMod 2)

/-- **The shadow is conjugation-blind.** `step12 (conj q) = −step12 q` and `−x = x` in `ZMod 2`:
the map into the register kills exactly the inverse-pair distinction. The sense cannot arrive. -/
theorem stepShadow_conj_blind : ∀ q ∈ units, stepShadow (conj q) = stepShadow q := by decide

/-- **The shadow is mirror-blind too.** Composing with the centre moves order `6 ↔ 3` and
`1 ↔ 2`, leaving the shadow unchanged on every element. -/
theorem stepShadow_mirror_blind :
    ∀ q ∈ units, stepShadow (mul negOne q) = stepShadow q := by decide

/-- **What survives of a signed step in the mod-2 register is only the mediator indicator.**
The shadow is `1` exactly on the order-4 class — blind to sense, blind to the mirror, retaining
only "quarter-turn or not". A register fed the signed step receives this and nothing else. -/
theorem stepShadow_is_the_mediator_indicator :
    ∀ q ∈ units, (stepShadow q = 1 ↔ order q = 4) := by decide

/-! ## §2 — the orientation character: pole-valued, conj-invariant, mirror-equivariant -/

/-- The **orientation character**: the sign of the real part — `MirrorSectorsOfModulation`'s
sector structure as a signed label, and the value MODEL.md §5's shaft product
`sign(Re(q_basal · q_apical))` takes on a composite. -/
def orientChar (q : HQ) : ℤ := Int.sign q.a

/-- **The character splits the repertoire `9 / 6 / 9`** — the orientation sectors
(`MirrorSectorsOfModulation.sector_counts`), rederived on the signed label. -/
theorem orientChar_counts :
    (units.filter (fun q => decide (orientChar q = 1))).length = 9 ∧
    (units.filter (fun q => decide (orientChar q = 0))).length = 6 ∧
    (units.filter (fun q => decide (orientChar q = -1))).length = 9 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **Conjugation-invariant.** A modulation and its inverse carry the same orientation, so the
character is well-defined on a closure event regardless of which generator composed it — the
invariance the signed step exactly lacks. -/
theorem orientChar_conj_invariant : ∀ q ∈ units, orientChar (conj q) = orientChar q := by decide

/-- **Mirror-equivariant.** `Re (−q) = −Re q`: the character flips exactly with the register's
own involution. The input that flips with the flip is the input a flip-register can read. -/
theorem orientChar_mirror_equivariant :
    ∀ q ∈ units, orientChar (mul negOne q) = - orientChar q := by decide

/-- **The character is anchored by the poles themselves.** The two central elements — the
minimal binary — carry the two values, so the character reads position against the poles rather
than against any channel's axis. -/
theorem orientChar_at_the_poles : orientChar one = 1 ∧ orientChar negOne = -1 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- Distance of a step from the identity pole, on the `ℤ/12` circle. -/
def poleDist (q : HQ) : ℕ := min (step12 q).natAbs (12 - (step12 q).natAbs)

/-- **The orientation character is pole proximity, with no analysis.** The poles sit six apart,
so three twelfths — the quarter turn — is the equidistant point: the character is `+1` strictly
nearer the identity pole, `0` at equidistance (the mediator class), `−1` strictly nearer the
mirror pole. This is `real_part_is_cos_of_step`'s cosine-sign, read as counting. -/
theorem orientChar_is_pole_proximity :
    ∀ q ∈ units,
      (orientChar q = 1 ↔ poleDist q < 3) ∧
      (orientChar q = 0 ↔ poleDist q = 3) ∧
      (orientChar q = -1 ↔ 3 < poleDist q) := by decide

/-- **The character's zero is the half-flip, not an absence.** An equidistant (order-4)
composite squares to the mirror: mediator-class closures deliver the exchange exactly in
pairs — the register's flip realized as an event structure, `MirrorPoleSynchrony`'s silent
bilateral class appearing at the deck. -/
theorem mediator_is_the_half_flip :
    ∀ q ∈ units, (orientChar q = 0 ↔ mul q q = negOne) := by decide

/-! ## §3 — the two characters are independent coordinates of one position -/

/-- **Same sense, different orientation.** Two forward steps can sit nearer opposite poles: the
sense does not determine the orientation. -/
theorem same_sense_different_orientation :
    ∃ q ∈ units, ∃ p ∈ units,
      0 < step12 q ∧ 0 < step12 p ∧ orientChar q = 1 ∧ orientChar p = -1 := by decide

/-- **Same orientation, opposite sense.** An inverse pair shares its orientation while its two
members run opposite ways: the orientation does not determine the sense. -/
theorem same_orientation_opposite_sense :
    ∃ q ∈ units, 0 < step12 q ∧ step12 (conj q) < 0 ∧ orientChar (conj q) = orientChar q := by
  decide

/-! ## §4 — capstone -/

/-- **The deck's mod-2 input is the orientation character, and provably cannot be the sense.**
(i) A `ZMod 2` register has no direction — its one nonzero step is its own negative — so the
only receivable per-closure content is flip / no-flip.
(ii) The signed step's shadow in that register is conjugation-blind and mirror-blind, retaining
only the mediator indicator: the inverse-pair sense is in the kernel of the map into the
register.
(iii) The orientation character is pole-anchored, conjugation-invariant (well-defined on the
closure event) and mirror-equivariant (flips with the register's involution), splitting the
repertoire `9/6/9`; its zero is the mediator's half-flip, delivered in pairs.
(iv) The two characters are independent coordinates of one position — sense to the channels
within the level, orientation to the ambient's mod-2 register. -/
theorem deck_mod_two_input_is_orientation :
    ((1 : ZMod 2) = -1) ∧
    (∀ q ∈ units, stepShadow (conj q) = stepShadow q) ∧
    (∀ q ∈ units, (stepShadow q = 1 ↔ order q = 4)) ∧
    (∀ q ∈ units, orientChar (conj q) = orientChar q) ∧
    (∀ q ∈ units, orientChar (mul negOne q) = - orientChar q) ∧
    (orientChar one = 1 ∧ orientChar negOne = -1) ∧
    (∀ q ∈ units, (orientChar q = 0 ↔ mul q q = negOne)) ∧
    (∃ q ∈ units, ∃ p ∈ units,
      0 < step12 q ∧ 0 < step12 p ∧ orientChar q = 1 ∧ orientChar p = -1) :=
  ⟨modTwo_has_no_direction, stepShadow_conj_blind, stepShadow_is_the_mediator_indicator,
   orientChar_conj_invariant, orientChar_mirror_equivariant, orientChar_at_the_poles,
   mediator_is_the_half_flip, same_sense_different_orientation⟩

/-! ## Axiom footprint -/

#print axioms modTwo_has_no_direction
#print axioms stepShadow_conj_blind
#print axioms stepShadow_mirror_blind
#print axioms stepShadow_is_the_mediator_indicator
#print axioms orientChar_counts
#print axioms orientChar_conj_invariant
#print axioms orientChar_mirror_equivariant
#print axioms orientChar_at_the_poles
#print axioms orientChar_is_pole_proximity
#print axioms mediator_is_the_half_flip
#print axioms same_sense_different_orientation
#print axioms same_orientation_opposite_sense
#print axioms deck_mod_two_input_is_orientation

end RET.Neuro.DeckModTwoInputIsOrientation
