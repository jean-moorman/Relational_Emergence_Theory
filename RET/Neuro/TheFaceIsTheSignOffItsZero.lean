/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheFaceIsTheSignOffItsZero — the orientation is a SIGN, three-valued, flipped by the
  mirror; its zero set is exactly the mediator; and no frame-independent binary exists there,
  because on the mediator the mirror IS a change of frame

The exchange on the repertoire is `q ↦ −q`, and `MirrorBlindIdentification.mirror_negates_re` makes
its action on the real coordinate a **sign flip**. A sign flip has three values and a fixed set, not
two values: `+`, `0`, `−`, with the zero fixed. So the exchange's shape is not "two poles and a third
thing of the same kind" — it is **two poles and the zero between them**, and the binary is what
remains once the zero is removed.

**The zero set is exactly the mediator**, by two shipped routes: it is the order-four class
(`zero_set_iff_order_four`) and it is the emission locus (`zero_set_iff_emission`, with
`LocusFollowsTheChannelClass.emission_is_orientation_free` running the same identification the other
way).

**And here is the mechanism, which is the module's point.**

  > `the_mirror_is_a_conjugation_on_the_zero_set` — on the mediator, for every element, there is a
  > frame in which the mirror partner *is* the element.
  >
  > `the_mirror_is_no_conjugation_off_the_zero_set` — and off the mediator, at **no** frame
  > whatsoever is the mirror partner the element.

So on the mediator the mirror is a change of frame, and off it the mirror is provably not one. Since
a type is what survives a change of frame (`SenseIsATypeNotAState`), that settles both directions at
once:

  * **no** frame-invariant binary separates a mirror pair on the zero set
    (`no_type_level_face_on_the_zero_set`, for *every* such binary, not for a chosen one);
  * and one **does** off it — the sign itself, which is frame-invariant because the real coordinate
    is (`face_is_type_level`, `face_flips_off_the_zero_set`).

**A representative choice separates everywhere, and that is exactly the contrast.**
`MirrorBlindIdentification.pair_split` picks one of each `±` pair, at every element including the
mediator. But that convention is **not** frame-invariant (`the_framing_is_not_type_level`;
conjugating `i` by `j` gives `−i`), so it is a framing and not a type — the same distinction
`no_framing_makes_sense_a_class_function` draws for the sense, reached here from the sign. What
separates the pair on the mediator is a convention; what cannot is a type.

  > **The face is the sign restricted off its zero, and the zero is where the face has no value
  > because that is exactly where the two members of a pair are one element in two frames.**

## What is proved (0-sorry, no `native_decide`)

The sign's three values and counts `9 / 6 / 9`; the mirror's flipping of it; the zero set's identity
with the order-four class and with the emission locus; the conjugation mechanism in both directions;
that no frame-invariant binary separates on the zero set and that the sign does off it; that the sign
is frame-invariant and the representative convention is not. Six variants are refuted in §6.

No domain term occurs in any statement.
-/

import RET.Neuro.TheDualInstantiated
import RET.Neuro.MirrorBlindIdentification
import RET.Neuro.LocusFollowsTheChannelClass
import RET.Neuro.SenseIsATypeNotAState
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheFaceIsTheSignOffItsZero

open RET.Neuro.BinaryTetrahedralUnits (HQ units one negOne mul conj)
open RET.Neuro.TwoTGateWidths (order)
open RET.Neuro.MirrorClassInvolution (conjBy classOf)
open RET.Neuro.LocusFollowsTheChannelClass (Locus locusOf)
open RET.Neuro.MirrorBlindIdentification (mirror_negates_re isPosRep pair_split)

/-! ## §1 — the orientation is a SIGN: three values, flipped by the mirror -/

/-- The **orientation sign** of a modulation, read off the (doubled) real coordinate. Three values,
because a sign has three. -/
def sign (q : HQ) : ℤ := if 0 < q.a then 1 else if q.a = 0 then 0 else -1

/-- **F — it takes exactly three values on the repertoire.** -/
theorem sign_values : ∀ q ∈ units, sign q = 1 ∨ sign q = 0 ∨ sign q = -1 := by decide

/-- **F — with counts `9 / 6 / 9`.** The middle class is not a boundary case: it is a quarter of the
repertoire. -/
theorem sign_counts :
    (units.filter (fun q => decide (sign q = 1))).length = 9 ∧
    (units.filter (fun q => decide (sign q = 0))).length = 6 ∧
    (units.filter (fun q => decide (sign q = -1))).length = 9 := by decide

/-- **F — the mirror flips the sign.** So the exchange acts on the orientation as negation, whose
fixed set is the zero — three values with the middle one fixed. -/
theorem the_mirror_flips_the_sign : ∀ q ∈ units, sign (mul negOne q) = - sign q := by decide

/-- **F (re-exported) — the shipped form of the same fact**, on the coordinate rather than on the
sign. -/
theorem the_mirror_negates_the_real_part : ∀ q ∈ units, (mul negOne q).a = - q.a :=
  mirror_negates_re

/-! ## §2 — the zero set is exactly the mediator, by two routes -/

/-- **F — the sign vanishes exactly on the order-four class.** -/
theorem zero_set_iff_order_four : ∀ q ∈ units, (sign q = 0 ↔ order q = 4) := by decide

/-- **F — and exactly on the emission locus.** Two shipped classifications, one set. -/
theorem zero_set_iff_emission :
    ∀ q ∈ units, (sign q = 0 ↔ locusOf q = Locus.emission) := by decide

/-- **F (re-exported) — the same identification, run the other way.** -/
theorem emission_forces_the_zero :
    ∀ q ∈ units, locusOf q = Locus.emission → q.a = 0 :=
  RET.Neuro.LocusFollowsTheChannelClass.emission_is_orientation_free

/-- **F — the zero set has six elements.** -/
theorem zero_set_card : (units.filter (fun q => decide (sign q = 0))).length = 6 :=
  sign_counts.2.1

/-! ## §3 — THE MECHANISM: on the zero set the mirror is a change of frame, off it it is not -/

/-- **F — ON THE ZERO SET THE MIRROR IS A CONJUGATION.** For every element whose sign vanishes there
is a frame in which its mirror partner *is* the element. The two members of the pair are one element
seen twice. -/
theorem the_mirror_is_a_conjugation_on_the_zero_set :
    ∀ q ∈ units, sign q = 0 → ∃ h ∈ units, conjBy h q = mul negOne q := by decide

/-- **F — AND OFF IT, AT NO FRAME WHATSOEVER.** For every element with nonvanishing sign and every
frame, the mirror partner is not the element. So the mirror is a change of frame exactly on the
mediator, and the statement is universally quantified over frames rather than exhibited at one. -/
theorem the_mirror_is_no_conjugation_off_the_zero_set :
    ∀ q ∈ units, sign q ≠ 0 → ∀ h ∈ units, conjBy h q ≠ mul negOne q := by decide

/-- **F (assembled) — the mechanism, both directions.** -/
theorem the_mirror_is_a_frame_change_exactly_on_the_zero_set :
    (∀ q ∈ units, sign q = 0 → ∃ h ∈ units, conjBy h q = mul negOne q) ∧
    (∀ q ∈ units, sign q ≠ 0 → ∀ h ∈ units, conjBy h q ≠ mul negOne q) :=
  ⟨the_mirror_is_a_conjugation_on_the_zero_set, the_mirror_is_no_conjugation_off_the_zero_set⟩

/-! ## §4 — hence no frame-invariant binary on the zero set, and one off it -/

/-- A binary reading is **type-level** when a change of frame does not move it. This is
`SenseIsATypeNotAState`'s criterion, at `ZMod 2` values. -/
def IsTypeLevel (f : HQ → ZMod 2) : Prop := ∀ q ∈ units, ∀ h ∈ units, f (conjBy h q) = f q

/-- **F — NO type-level binary separates a mirror pair on the zero set.** For *every* such binary,
not for a chosen one: the mirror is a conjugation there, and a type-level reading is by definition
unmoved by conjugation. This is "there is nothing to distinguish", as a theorem. -/
theorem no_type_level_face_on_the_zero_set (f : HQ → ZMod 2) (hf : IsTypeLevel f) :
    ∀ q ∈ units, sign q = 0 → f (mul negOne q) = f q := by
  intro q hq h0
  obtain ⟨h, hh, hconj⟩ := the_mirror_is_a_conjugation_on_the_zero_set q hq h0
  rw [← hconj]
  exact hf q hq h hh

/-- The **face**: the sign as a binary, `0` on the positive sector and `1` otherwise. -/
def face (q : HQ) : ZMod 2 := if 0 < q.a then 0 else 1

/-- **F — the face IS type-level.** The real coordinate is conjugation-invariant, so the sign is,
so the face is. Decided over every element and every frame. -/
theorem face_is_type_level : IsTypeLevel face := by
  unfold IsTypeLevel; decide

/-- **F — and off the zero set it FLIPS under the mirror.** So a frame-invariant binary separating
the pair exists exactly where the mirror is not a frame change. -/
theorem face_flips_off_the_zero_set :
    ∀ q ∈ units, sign q ≠ 0 → face (mul negOne q) = face q + 1 := by decide

/-- **F — while on the zero set it does not.** The face is not merely uninformative there; it takes
the same value on both members, as §4's general theorem requires of every type-level binary. -/
theorem face_does_not_flip_on_the_zero_set :
    ∀ q ∈ units, sign q = 0 → face (mul negOne q) = face q := by decide

/-! ## §5 — a representative CHOICE separates everywhere, and it is not a type -/

/-- **F (re-exported) — a sign convention picks one of each pair, at every element.** Including on
the zero set: the two members *are* distinguishable, by a convention. -/
theorem a_framing_separates_everywhere :
    ∀ q ∈ units, isPosRep q ≠ isPosRep (mul negOne q) := pair_split

/-- **F — but the convention is NOT type-level.** Conjugating moves it: there is an element and a
frame at which the convention's value changes. So what separates the pair on the mediator is a
framing, and what provably cannot is a type — the same distinction
`SenseIsATypeNotAState.no_framing_makes_sense_a_class_function` draws for the sense, reached here
from the sign. -/
theorem the_framing_is_not_type_level :
    ¬ IsTypeLevel (fun q => if isPosRep q then (0 : ZMod 2) else 1) := by
  unfold IsTypeLevel; decide

/-- **F (re-exported) — and the order-four class is where the inverse is inside the class**, which
is the same obstruction seen through conjugacy rather than through the mirror. -/
theorem the_inverse_is_inside_the_class_there :
    ∀ q ∈ units, order q = 4 → (conj q ∈ classOf q ∧ q ∈ classOf q) :=
  RET.Neuro.SenseIsATypeNotAState.no_framing_makes_sense_a_class_function

/-- **F (re-exported) — while on the swapped kinds the inverse is outside it.** -/
theorem the_inverse_is_outside_the_class_off_it :
    ∀ q ∈ units, (order q = 3 ∨ order q = 6) → conj q ∉ classOf q :=
  RET.Neuro.SenseIsATypeNotAState.diagonal_inverse_is_outside_the_class

/-! ## §6 — the false variants, REFUTED -/

/-- **F — the sign is not two-valued on the repertoire.** A quarter of it sits at the zero, so
treating the orientation as a bare `ZMod 2` on the whole repertoire discards that class. -/
theorem refutes_the_sign_is_two_valued : ∃ q ∈ units, sign q = 0 := by decide

/-- **F — the face does not flip everywhere.** So `face_flips_off_the_zero_set`'s hypothesis is
doing work rather than decorating. -/
theorem refutes_the_face_flips_everywhere :
    ¬ (∀ q ∈ units, face (mul negOne q) = face q + 1) := by decide

/-- **F — the mirror is not a conjugation everywhere.** So §3's first half is confined to the zero
set and is not a fact about the group. -/
theorem refutes_the_mirror_is_always_a_conjugation :
    ¬ (∀ q ∈ units, ∃ h ∈ units, conjBy h q = mul negOne q) := by decide

/-- **F — nor is it a conjugation nowhere.** So §3's second half is confined too, and the two halves
genuinely partition. -/
theorem refutes_the_mirror_is_never_a_conjugation :
    ∃ q ∈ units, ∃ h ∈ units, conjBy h q = mul negOne q := by decide

/-- **F — the zero set is not empty and is not everything.** -/
theorem refutes_a_degenerate_zero_set :
    (∃ q ∈ units, sign q = 0) ∧ (∃ q ∈ units, sign q ≠ 0) := by decide

/-- **F — and a type-level binary that separated on the zero set would contradict the mechanism.**
Stated as the impossibility, so the general theorem of §4 is visibly not vacuous. -/
theorem refutes_a_type_level_separator_on_the_zero_set :
    ¬ ∃ f : HQ → ZMod 2, IsTypeLevel f ∧
      ∃ q ∈ units, sign q = 0 ∧ f (mul negOne q) ≠ f q := by
  rintro ⟨f, hf, q, hq, h0, hne⟩
  exact hne (no_type_level_face_on_the_zero_set f hf q hq h0)

/-! ## §7 — capstone -/

/-- **F (capstone) — the face is the sign restricted off its zero.**

(i) The orientation is a **sign**: three values on the repertoire, `9 / 6 / 9`, and the mirror acts
on it as negation — so the exchange has two poles and a zero, not three poles.
(ii) The zero set is exactly the mediator, identified twice: it is the order-four class and it is the
emission locus.
(iii) **On the zero set the mirror is a change of frame**, for every element; **off it, at no frame
whatsoever**. That is the mechanism, quantified over frames in both directions.
(iv) Hence no type-level binary separates a mirror pair on the zero set — for *every* such binary —
while the sign itself does off it, being frame-invariant because the real coordinate is.
(v) A representative convention separates everywhere and is provably not frame-invariant. So what
distinguishes the pair on the mediator is a framing, and what cannot is a type: the mediator is
where the two members are one element in two frames, which is why the face has no value there. -/
theorem the_face_is_the_sign_off_its_zero :
    (∀ q ∈ units, sign q = 1 ∨ sign q = 0 ∨ sign q = -1) ∧
    ((units.filter (fun q => decide (sign q = 1))).length = 9 ∧
      (units.filter (fun q => decide (sign q = 0))).length = 6 ∧
      (units.filter (fun q => decide (sign q = -1))).length = 9) ∧
    (∀ q ∈ units, sign (mul negOne q) = - sign q) ∧
    (∀ q ∈ units, (sign q = 0 ↔ order q = 4)) ∧
    (∀ q ∈ units, (sign q = 0 ↔ locusOf q = Locus.emission)) ∧
    (∀ q ∈ units, sign q = 0 → ∃ h ∈ units, conjBy h q = mul negOne q) ∧
    (∀ q ∈ units, sign q ≠ 0 → ∀ h ∈ units, conjBy h q ≠ mul negOne q) ∧
    (∀ f : HQ → ZMod 2, IsTypeLevel f → ∀ q ∈ units, sign q = 0 →
      f (mul negOne q) = f q) ∧
    IsTypeLevel face ∧
    (∀ q ∈ units, sign q ≠ 0 → face (mul negOne q) = face q + 1) ∧
    (∀ q ∈ units, isPosRep q ≠ isPosRep (mul negOne q)) ∧
    (¬ IsTypeLevel (fun q => if isPosRep q then (0 : ZMod 2) else 1)) :=
  ⟨sign_values, sign_counts, the_mirror_flips_the_sign, zero_set_iff_order_four,
   zero_set_iff_emission, the_mirror_is_a_conjugation_on_the_zero_set,
   the_mirror_is_no_conjugation_off_the_zero_set, no_type_level_face_on_the_zero_set,
   face_is_type_level, face_flips_off_the_zero_set, a_framing_separates_everywhere,
   the_framing_is_not_type_level⟩

/-! ## Axiom footprint -/

#print axioms sign_values
#print axioms sign_counts
#print axioms the_mirror_flips_the_sign
#print axioms the_mirror_negates_the_real_part
#print axioms zero_set_iff_order_four
#print axioms zero_set_iff_emission
#print axioms emission_forces_the_zero
#print axioms zero_set_card
#print axioms the_mirror_is_a_conjugation_on_the_zero_set
#print axioms the_mirror_is_no_conjugation_off_the_zero_set
#print axioms the_mirror_is_a_frame_change_exactly_on_the_zero_set
#print axioms no_type_level_face_on_the_zero_set
#print axioms face_is_type_level
#print axioms face_flips_off_the_zero_set
#print axioms face_does_not_flip_on_the_zero_set
#print axioms a_framing_separates_everywhere
#print axioms the_framing_is_not_type_level
#print axioms the_inverse_is_inside_the_class_there
#print axioms the_inverse_is_outside_the_class_off_it
#print axioms refutes_the_sign_is_two_valued
#print axioms refutes_the_face_flips_everywhere
#print axioms refutes_the_mirror_is_always_a_conjugation
#print axioms refutes_the_mirror_is_never_a_conjugation
#print axioms refutes_a_degenerate_zero_set
#print axioms refutes_a_type_level_separator_on_the_zero_set
#print axioms the_face_is_the_sign_off_its_zero

end RET.Neuro.TheFaceIsTheSignOffItsZero
