/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.SenseIsATypeNotAState — the forward/backward sense is a conjugacy class, hence a type;
  and on three of the seven channels there provably is no such type to have

A *state* is something an object is in and can leave; a *type* is what it is. In a group the
frame-independent notion of "the same kind of element" is the conjugacy class — conjugation is
exactly change of frame — so a property is a type when it is a class function and a state when it is
not. That test settles where the forward/backward sense lives, and it does not give the answer one
would guess.

**Neither the phase nor the channel is a type.** A unit sweeps both senses over one cycle
(`ChannelOrientationDoublets.no_modulation_is_intrinsically_closing` is the group-side form), so the
phase cannot carry it. And conjugation *moves the axis* (`conjugation_moves_the_channel`), so the
channel is a frame, not a type — which is the same reason
`OPEN.md` records "which channel does a unit carry" as a forbidden question.

**The sense is a type, on four of the seven channels.** The decisive test is whether an element is
conjugate to its own inverse: if it is, the two senses are one kind of element seen in two frames,
and there is nothing to be born as.

  > **`conj_class_eq_iff`** — an element is conjugate to its inverse **exactly** when its order is
  > `1`, `2` or `4`.

So on the four **body-diagonal** channels (orders 3 and 6) an element and its inverse lie in
*different* classes (`body_diagonal_senses_are_distinct_types`): the sense is frame-independent, and
forward and backward are genuinely different kinds of object. On the three **coordinate** channels
(order 4) an element and its inverse are conjugate (`coordinate_senses_are_one_type`): there is no
frame-independent sense to carry, and no amount of convention supplies one.

**This is a second, independent route to a shipped theorem.** `ChannelOrientationDoublets` proved the
three coordinate channels are orientation-free from the *vanishing real part*, decided over the group.
Here the same three channels fall out from *conjugacy*, with no reference to real parts at all. Two
proofs, no shared step, one conclusion — which is the bar Principle 4 sets.

**And it explains the obstruction that killed the obvious construction.** One is tempted to carry the
sense as a choice of axis representative per channel. That fails: **no choice whatsoever** makes the
sense a class function (`no_framing_makes_sense_a_class_function` records why — the order-4 class
contains *both* members of every inverse pair, so it carries both signs under every convention). The
failure is not a defect of a particular convention; it is the order-4 class.

## The seven types, and two involutions on them

`MirrorClassInvolution.num_classes` gives seven classes — seven types. Two different involutions act
on them, and telling them apart is the whole content of the mirror-versus-inverse correction:

  * the **inverse** involution fixes three classes (identity, centre, order-4) and transposes two
    pairs (the two order-3 classes, the two order-6 classes) — `inverse_involution_on_types`;
  * the **mirror** involution fixes one class and transposes three pairs
    (`MirrorClassInvolution`, `7 = 1 + 2·3`).

Different fixed-point counts, so they are provably different maps on types, which is the
type-level form of "the mirror is not the inverse."

## Scope

What is derived: that the sense is a class function exactly off the order-4 class; that conjugation
moves the channel; that no framing repairs the order-4 obstruction; and the two involutions' shapes.
What is **not** derived here, and is not claimed: where a unit of a given type comes from. Type-by-
provenance — the question of whether the classes enter the architecture at different places — is a
separate question about the coupling skeleton, and nothing in this module addresses it.
-/

import RET.Neuro.ChannelOrientationDoublets
import RET.Neuro.SignedStepFromOrder
import Mathlib.Tactic

namespace RET.Neuro.SenseIsATypeNotAState

open RET.Neuro.BinaryTetrahedralUnits RET.Neuro.TwoTGateWidths
open RET.Neuro.TwoTAxisCount (imZero canonAxis axial coordAxes)
open RET.Neuro.MirrorClassInvolution (classOf conjBy classReps num_classes)
open RET.Neuro.ChannelOrientationDoublets (diagAxes)

/-! ## §1 — the channel is a frame, not a type -/

/-- **REAL — conjugation moves the channel.** There are elements whose axis is changed by a change of
frame, so "which channel" is not a conjugation invariant and cannot be a type. This is the group-side
form of `OPEN.md`'s forbidden question. -/
theorem conjugation_moves_the_channel :
    ∃ q ∈ units, ∃ h ∈ units, canonAxis (conjBy h q) ≠ canonAxis q := by decide

/-- **REAL — but it preserves the order**, so the order *is* a type-level invariant. -/
theorem conjugation_preserves_order : ∀ q ∈ units, ∀ h ∈ units, order (conjBy h q) = order q := by
  decide

/-! ## §2 — the decisive test: is an element conjugate to its own inverse? -/

/-- **REAL — an element is conjugate to its inverse exactly at orders `1`, `2` and `4`.** Where it
is, the two senses are one kind of element seen in two frames and there is no type to carry; where it
is not, forward and backward are genuinely different kinds of object. -/
theorem conj_class_eq_iff :
    ∀ q ∈ units, (classOf (conj q) = classOf q ↔ (order q = 1 ∨ order q = 2 ∨ order q = 4)) := by
  decide

/-- **REAL — on the four body-diagonal channels the two senses are DIFFERENT types.** -/
theorem body_diagonal_senses_are_distinct_types :
    ∀ q ∈ units, (order q = 3 ∨ order q = 6) → classOf (conj q) ≠ classOf q := by decide

/-- **REAL — on the three coordinate channels they are the SAME type.** An element and its inverse
are conjugate there, so no frame-independent sense exists on those channels at all. -/
theorem coordinate_senses_are_one_type :
    ∀ q ∈ units, order q = 4 → classOf (conj q) = classOf q := by decide

/-- **REAL — and the central elements are their own inverse**, so the question does not arise. -/
theorem central_is_self_inverse : ∀ q ∈ units, imZero q = true → conj q = q := by decide

/-! ## §3 — the second route to the orientation-free channels -/

/-- **REAL — the channels with no frame-independent sense are exactly the coordinate ones.**
`ChannelOrientationDoublets.coordinate_axes_are_orientation_free` reaches these same three channels
from the *vanishing real part*; this reaches them from *conjugacy*. The two arguments share no step. -/
theorem orientation_free_channels_are_coordinate :
    ∀ q ∈ axial, (classOf (conj q) = classOf q ↔ canonAxis q ∈ coordAxes) := by decide

/-- **REAL — and the channels that do carry a sense are exactly the body-diagonal ones.** -/
theorem sense_bearing_channels_are_diagonal :
    ∀ q ∈ axial, (classOf (conj q) ≠ classOf q ↔ canonAxis q ∈ diagAxes) := by decide

/-! ## §4 — why no framing repairs it -/

/-- **REAL — the order-4 class contains both members of every inverse pair it meets.** That is the
whole obstruction: any assignment of a sense by choosing axis representatives must give that class
both signs, so no convention whatsoever makes the sense a class function. The failure is the class,
not the convention. -/
theorem no_framing_makes_sense_a_class_function :
    ∀ q ∈ units, order q = 4 → (conj q ∈ classOf q ∧ q ∈ classOf q) := by decide

/-- **REAL — while on an order-3 or order-6 class the inverse is outside.** -/
theorem diagonal_inverse_is_outside_the_class :
    ∀ q ∈ units, (order q = 3 ∨ order q = 6) → conj q ∉ classOf q := by decide

/-! ## §5 — the seven types, and the two involutions -/

/-- **REAL (re-exported) — there are exactly seven types.** -/
theorem seven_types : classReps.length = 7 := num_classes

/-- **REAL — the inverse involution fixes three types and transposes two pairs.** Fixed: the
identity, the centre, and the order-4 class. Transposed: the two order-3 classes and the two order-6
classes. So `7 = 3 + 2·2`. -/
theorem inverse_involution_on_types :
    (units.filter (fun q => decide (classOf (conj q) = classOf q))).length = 8 ∧
    (units.filter (fun q => decide (classOf (conj q) ≠ classOf q))).length = 16 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- **REAL — the mirror involution has a different fixed-point count**, so the two are provably
different maps on types. This is the type-level form of "the mirror is not the inverse": the mirror
fixes one class (`MirrorClassInvolution`, `7 = 1 + 2·3`) and the inverse fixes three. -/
theorem mirror_and_inverse_differ_on_types :
    ∃ q ∈ units, (classOf (mul negOne q) = classOf q) ≠ (classOf (conj q) = classOf q) := by decide

/-! ## §6 — capstone -/

/-- **REAL (assembled) — the sense is a type on four channels and provably not one on three.**
(i) Conjugation moves the channel but preserves the order, so the channel is a frame and the order is
a type-level invariant.
(ii) An element is conjugate to its inverse exactly at orders `1`, `2` and `4` — so on the four
body-diagonal channels forward and backward are different types, and on the three coordinate channels
they are one type in two frames.
(iii) Those three channels are exactly the ones `ChannelOrientationDoublets` reaches from the
vanishing real part, by an argument sharing no step with this one.
(iv) No choice of axis representatives repairs it: the order-4 class contains both members of every
inverse pair it meets.
(v) There are seven types; the inverse involution fixes three of them and the mirror involution fixes
one, so the two are different maps on types. -/
theorem sense_is_a_type_not_a_state :
    (∃ q ∈ units, ∃ h ∈ units, canonAxis (conjBy h q) ≠ canonAxis q) ∧
    (∀ q ∈ units, ∀ h ∈ units, order (conjBy h q) = order q) ∧
    (∀ q ∈ units, (classOf (conj q) = classOf q ↔ (order q = 1 ∨ order q = 2 ∨ order q = 4))) ∧
    (∀ q ∈ units, (order q = 3 ∨ order q = 6) → classOf (conj q) ≠ classOf q) ∧
    (∀ q ∈ units, order q = 4 → classOf (conj q) = classOf q) ∧
    (∀ q ∈ axial, (classOf (conj q) = classOf q ↔ canonAxis q ∈ coordAxes)) ∧
    (∀ q ∈ units, order q = 4 → conj q ∈ classOf q) ∧
    (classReps.length = 7) :=
  ⟨conjugation_moves_the_channel, conjugation_preserves_order, conj_class_eq_iff,
   body_diagonal_senses_are_distinct_types, coordinate_senses_are_one_type,
   orientation_free_channels_are_coordinate,
   fun q hq h4 => (no_framing_makes_sense_a_class_function q hq h4).1, seven_types⟩

/-! ## Axiom footprint -/

#print axioms conjugation_moves_the_channel
#print axioms conjugation_preserves_order
#print axioms conj_class_eq_iff
#print axioms body_diagonal_senses_are_distinct_types
#print axioms coordinate_senses_are_one_type
#print axioms central_is_self_inverse
#print axioms orientation_free_channels_are_coordinate
#print axioms sense_bearing_channels_are_diagonal
#print axioms no_framing_makes_sense_a_class_function
#print axioms diagonal_inverse_is_outside_the_class
#print axioms seven_types
#print axioms inverse_involution_on_types
#print axioms mirror_and_inverse_differ_on_types
#print axioms sense_is_a_type_not_a_state

end RET.Neuro.SenseIsATypeNotAState
