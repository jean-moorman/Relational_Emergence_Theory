/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheOrientationDriverIsNotATransposition — the orientation argument quantifies over the
  repertoire and over `ZMod 2`, a closing composite is an element of the repertoire, and the binary
  is unique; so applying the argument at a level's own register is INSTANTIATION, and there is no
  transposition to license

The claim was recorded as an identification: "`orientChar` of the composite that closed a given unit
drives that unit's register — `DeckModTwoInputIsOrientation` establishes it for the ambient's deck,
and carrying it to a unit's own register is a level transposition." That is not an identification and
it is not a transposition. It is the instantiation of a universally quantified theorem at an element
of its own domain, and this module states each step.

## §1 — the two characters are one function

`DeckModTwoInputIsOrientation.orientChar q = Int.sign q.a` and
`TheFaceIsTheSignOffItsZero.sign q = if 0 < q.a then 1 else if q.a = 0 then 0 else −1` are the same
function on the repertoire (`orientChar_eq_sign`), so nothing is being carried between two objects
here either — as with `pitch` and `gapScale`, there were two names.

## §2 — the argument's premises carry no level index

Every statement `DeckModTwoInputIsOrientation` proves has the form `∀ q ∈ units, …`:
`orientChar_conj_invariant`, `orientChar_mirror_equivariant`, `orientChar_at_the_poles`,
`orientChar_counts`, `mediator_is_the_half_flip`, and the three `stepShadow` blindnesses. The
register facts — `modTwo_has_no_direction`, `modTwo_two_states` — are about `ZMod 2`. **No level
parameter occurs in any premise**, so no level-indexed reading is being made when they are used.
`the_premises_are_repertoire_quantified` re-exports them in that form.

## §3 — a closing composite is an element of the repertoire

`ChannelLevelAggregatesToOneModulation.aggregate_mem`: the composite of **any** population of units
is a unit. So whatever composed a closure, the thing that composed it lies in the domain the §2
statements quantify over (`the_composite_is_in_the_domain`). Applying a `∀ q ∈ units` statement to an
element of `units` is instantiation.

## §4 — and the register is not level-indexed, because there is exactly one such binary

This is the step that does the real work, and it is a uniqueness theorem rather than a reading.

  > `WhichBinaryTheFaceIs.the_narrower_criterion_determines_the_face` — **any** `f : HQ → ZMod 2`
  > that flips under the mirror off the zero set and vanishes on the narrower member **equals** the
  > face, off the zero set.

So "a unit's mod-2 register" and "the ambient's mod-2 register" cannot be two different binaries: any
binary satisfying the conditions a mod-2 register imposes is *the* one
(`any_level_register_is_the_face`). `BridgeIsTheSelfDualBody.no_second_binary` says the same at the
coupling level — a register hosts exactly one binary.

And on the zero set there is nothing for a level to differ about either:
`TheFaceIsTheSignOffItsZero.no_type_level_face_on_the_zero_set` — **no** type-level binary separates
the mirror pair there. So the register is fixed off the zero set and empty on it, at every level.

## §5 — hence the driver, with no level appearing

`the_driver_is_the_composites_character`: for an arbitrary population of units, the orientation
character of its composite is conjugation-invariant (well-defined on the closure event regardless of
which generator composed it), mirror-equivariant, and zero exactly when the composite squares to the
mirror. Every clause is an instantiation of §2 at §3's element.

`nothing_is_transposed` assembles it: the premise set is level-free, the composite is in its domain,
and the register is unique — so there is no step between "the ambient's deck" and "a unit's
register" to license, because there is one register and one repertoire.

## Honest scope

F (0-sorry, no `native_decide`): every theorem below. Nothing is identified anywhere in this module.

What remains genuinely open is separate and is not a reading: whether a given closure's composite is
one population's aggregate or several. That is a question about what the model computes, not about
whether the character applies.

No domain term occurs in any statement.
-/

import RET.Neuro.DeckModTwoInputIsOrientation
import RET.Neuro.WhichBinaryTheFaceIs
import RET.Neuro.ChannelLevelAggregatesToOneModulation
import RET.Convergence.BridgeIsTheSelfDualBody
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheOrientationDriverIsNotATransposition

open RET.Neuro.BinaryTetrahedralUnits (HQ units one negOne mul conj)
open RET.Neuro.TheFaceIsTheSignOffItsZero (sign face IsTypeLevel)
open RET.Neuro.DeckModTwoInputIsOrientation
  (orientChar stepShadow modTwo_has_no_direction modTwo_two_states orientChar_conj_invariant
   orientChar_mirror_equivariant orientChar_at_the_poles orientChar_counts
   mediator_is_the_half_flip stepShadow_conj_blind stepShadow_is_the_mediator_indicator)
open RET.Neuro.ChannelLevelAggregatesToOneModulation (aggregate aggregate_mem)
open RET.Neuro.WhichBinaryTheFaceIs (ZeroOnTheNarrower the_narrower_criterion_determines_the_face)

/-! ## §1 — the two characters are one function -/

/-- **F — `orientChar` and `sign` are the same function on the repertoire.** Two names, one object,
as with `pitch` and `gapScale`; so nothing is carried between two characters either. -/
theorem orientChar_eq_sign : ∀ q ∈ units, orientChar q = sign q := by decide

/-! ## §2 — the premises carry no level index -/

/-- **F (re-exported) — the register facts are facts about `ZMod 2`.** A two-state register with no
direction: the only receivable per-event content is flip or no-flip, whatever the register belongs
to. -/
theorem the_register_facts_are_about_the_binary :
    ((1 : ZMod 2) = -1) ∧ (∀ x : ZMod 2, x = 0 ∨ x = 1) :=
  ⟨modTwo_has_no_direction, modTwo_two_states⟩

/-- **F (re-exported) — and the character facts are quantified over the repertoire.** Each is
`∀ q ∈ units, …`; no level parameter occurs in any of them, so using them introduces no
level-indexed reading. -/
theorem the_premises_are_repertoire_quantified :
    (∀ q ∈ units, orientChar (conj q) = orientChar q) ∧
    (∀ q ∈ units, orientChar (mul negOne q) = - orientChar q) ∧
    (orientChar one = 1 ∧ orientChar negOne = -1) ∧
    (∀ q ∈ units, (orientChar q = 0 ↔ mul q q = negOne)) ∧
    (∀ q ∈ units, stepShadow (conj q) = stepShadow q) :=
  ⟨orientChar_conj_invariant, orientChar_mirror_equivariant, orientChar_at_the_poles,
   mediator_is_the_half_flip, stepShadow_conj_blind⟩

/-! ## §3 — a closing composite is an element of that domain -/

/-- **F (re-exported) — the composite of ANY population of units is a unit.** Whatever composed a
closure lies in the domain the §2 statements quantify over. -/
theorem the_composite_is_in_the_domain (L : List HQ) (h : ∀ x ∈ L, x ∈ units) :
    aggregate L ∈ units :=
  aggregate_mem L h

/-! ## §4 — the register is unique, hence not level-indexed -/

/-- **F (re-exported) — THE UNIQUENESS. Any `ZMod 2` meeting a mod-2 register's own conditions IS
the face.** A binary that flips under the mirror off the zero set and vanishes on the narrower member
agrees with `face` everywhere off the zero set. So there is no such thing as a level's *own*
different binary. -/
theorem any_level_register_is_the_face (f : HQ → ZMod 2)
    (hflip : ∀ q ∈ units, sign q ≠ 0 → f (mul negOne q) = f q + 1)
    (hn : ZeroOnTheNarrower f) :
    ∀ q ∈ units, sign q ≠ 0 → f q = face q :=
  the_narrower_criterion_determines_the_face f hflip hn

/-- **F (re-exported) — and a register hosts exactly one binary**, at the coupling level: two
binaries flipped by the register half-turn and preserved by the radial one differ by a constant. -/
theorem no_second_binary
    (f g : RET.Convergence.JitterbugHalfSystolePassage.Corner → ZMod 2)
    (hf : (∀ c, f (RET.Convergence.JitterbugHalfSystolePassage.dualOp c) = f c + 1) ∧
          (∀ c, f (RET.Convergence.JitterbugHalfSystolePassage.flexOp c) = f c))
    (hg : (∀ c, g (RET.Convergence.JitterbugHalfSystolePassage.dualOp c) = g c + 1) ∧
          (∀ c, g (RET.Convergence.JitterbugHalfSystolePassage.flexOp c) = g c))
    (c : RET.Convergence.JitterbugHalfSystolePassage.Corner) :
    f c - g c = f RET.Convergence.JitterbugHalfSystolePassage.Corner.equilibriumPrimal
              - g RET.Convergence.JitterbugHalfSystolePassage.Corner.equilibriumPrimal :=
  RET.Convergence.BridgeIsTheSelfDualBody.no_second_binary f g hf hg c

/-- **F (re-exported) — and on the zero set no type-level binary separates the pair at all.** So the
register is fixed off the zero set and there is nothing on it for a level to differ about. -/
theorem nothing_to_differ_about_on_the_zero_set (f : HQ → ZMod 2) (hf : IsTypeLevel f) :
    ∀ q ∈ units, sign q = 0 → f (mul negOne q) = f q :=
  RET.Neuro.TheFaceIsTheSignOffItsZero.no_type_level_face_on_the_zero_set f hf

/-! ## §5 — the driver, derived, with no level appearing -/

/-- **F — THE DERIVATION. For an arbitrary population of units, the orientation character of its
composite is conjugation-invariant, mirror-equivariant, and zero exactly when the composite squares
to the mirror.** Every clause is §2 instantiated at §3's element: the composite is in `units`, and
the statements quantify over `units`. -/
theorem the_driver_is_the_composites_character (L : List HQ) (h : ∀ x ∈ L, x ∈ units) :
    orientChar (conj (aggregate L)) = orientChar (aggregate L) ∧
    orientChar (mul negOne (aggregate L)) = - orientChar (aggregate L) ∧
    (orientChar (aggregate L) = 0 ↔ mul (aggregate L) (aggregate L) = negOne) ∧
    orientChar (aggregate L) = sign (aggregate L) := by
  have hm : aggregate L ∈ units := the_composite_is_in_the_domain L h
  exact ⟨orientChar_conj_invariant _ hm, orientChar_mirror_equivariant _ hm,
    mediator_is_the_half_flip _ hm, orientChar_eq_sign _ hm⟩

/-- **F — and the character is well-defined on the closure EVENT.** Conjugation-invariance means the
value does not depend on which of an inverse pair composed the closure, so it is a property of what
happened rather than of how it was labelled. -/
theorem the_character_is_a_property_of_the_event (L : List HQ) (h : ∀ x ∈ L, x ∈ units) :
    orientChar (conj (aggregate L)) = orientChar (aggregate L) :=
  orientChar_conj_invariant _ (the_composite_is_in_the_domain L h)

/-- **F (assembled) — NOTHING IS TRANSPOSED.**
The premise set is quantified over the repertoire and over `ZMod 2`, with no level parameter; the
composite of any population is an element of the repertoire; and any binary meeting a mod-2
register's conditions is the face, with nothing on the zero set to differ about. So there is no step
between "the ambient's deck" and "a level's own register" requiring a licence: there is one
repertoire and one binary, and the application is instantiation. -/
theorem nothing_is_transposed :
    (((1 : ZMod 2) = -1) ∧ (∀ x : ZMod 2, x = 0 ∨ x = 1)) ∧
    (∀ q ∈ units, orientChar (conj q) = orientChar q) ∧
    (∀ q ∈ units, orientChar (mul negOne q) = - orientChar q) ∧
    (∀ q ∈ units, (orientChar q = 0 ↔ mul q q = negOne)) ∧
    (∀ L : List HQ, (∀ x ∈ L, x ∈ units) → aggregate L ∈ units) ∧
    (∀ f : HQ → ZMod 2,
      (∀ q ∈ units, sign q ≠ 0 → f (mul negOne q) = f q + 1) → ZeroOnTheNarrower f →
      ∀ q ∈ units, sign q ≠ 0 → f q = face q) :=
  ⟨the_register_facts_are_about_the_binary, orientChar_conj_invariant,
   orientChar_mirror_equivariant, mediator_is_the_half_flip,
   fun L h => the_composite_is_in_the_domain L h,
   fun f hflip hn => any_level_register_is_the_face f hflip hn⟩

/-! ## §6 — false variants, refuted -/

/-- **F (re-exported) — the inverse-pair sense cannot drive the register.** Its shadow there is
conjugation-blind, so it cannot distinguish what it would have to distinguish. -/
theorem refutes_the_sense_as_the_driver : ∀ q ∈ units, stepShadow (conj q) = stepShadow q :=
  stepShadow_conj_blind

/-- **F (re-exported) — and what survives of it is only the mediator indicator**, which carries no
orientation content. -/
theorem refutes_the_sense_carries_orientation :
    ∀ q ∈ units, (stepShadow q = 1 ↔ RET.Neuro.TwoTGateWidths.order q = 4) :=
  stepShadow_is_the_mediator_indicator

/-- **F — a level-specific register distinct from the face is impossible off the zero set.** If one
existed it would meet the register's conditions and therefore equal the face, contradicting
distinctness. Stated as the contrapositive of the uniqueness. -/
theorem refutes_a_level_specific_register (f : HQ → ZMod 2)
    (hflip : ∀ q ∈ units, sign q ≠ 0 → f (mul negOne q) = f q + 1)
    (hn : ZeroOnTheNarrower f)
    (hdiff : ∃ q ∈ units, sign q ≠ 0 ∧ f q ≠ face q) : False := by
  obtain ⟨q, hq, hs, hne⟩ := hdiff
  exact hne (any_level_register_is_the_face f hflip hn q hq hs)

/-- **F — and the composite's character is not a free per-level assignment.** It is the sign of the
composite's own real part, so once the population is fixed the value is determined. -/
theorem refutes_a_free_assignment (L : List HQ) (h : ∀ x ∈ L, x ∈ units) :
    orientChar (aggregate L) = Int.sign (aggregate L).a := rfl

/-! ## §7 — capstone -/

/-- **F (capstone) — the driver is derived, not transposed.**

(i) `orientChar` and `sign` are the same function on the repertoire: two names, one object.
(ii) The register facts are facts about `ZMod 2`; the character facts are `∀ q ∈ units`. No level
parameter occurs in any premise.
(iii) The composite of any population of units is a unit, so it lies in the domain those statements
quantify over.
(iv) Any `ZMod 2` meeting a mod-2 register's own conditions equals the face off the zero set, and no
type-level binary separates the pair on it — so the register is not level-indexed.
(v) Therefore, for an arbitrary population, the orientation character of its composite is
conjugation-invariant, mirror-equivariant and zero exactly at the mediator class — each clause an
instantiation, with no level appearing and nothing licensed.
(vi) The sense provably cannot drive the register, a level-specific alternative register is
impossible, and the character is not a free assignment. -/
theorem the_orientation_driver_is_not_a_transposition :
    (∀ q ∈ units, orientChar q = sign q) ∧
    (((1 : ZMod 2) = -1) ∧ (∀ x : ZMod 2, x = 0 ∨ x = 1)) ∧
    (∀ L : List HQ, (∀ x ∈ L, x ∈ units) → aggregate L ∈ units) ∧
    (∀ f : HQ → ZMod 2,
      (∀ q ∈ units, sign q ≠ 0 → f (mul negOne q) = f q + 1) → ZeroOnTheNarrower f →
      ∀ q ∈ units, sign q ≠ 0 → f q = face q) ∧
    (∀ L : List HQ, (∀ x ∈ L, x ∈ units) →
      orientChar (conj (aggregate L)) = orientChar (aggregate L) ∧
      orientChar (mul negOne (aggregate L)) = - orientChar (aggregate L) ∧
      (orientChar (aggregate L) = 0 ↔ mul (aggregate L) (aggregate L) = negOne)) ∧
    (∀ q ∈ units, stepShadow (conj q) = stepShadow q) :=
  ⟨orientChar_eq_sign, the_register_facts_are_about_the_binary,
   fun L h => the_composite_is_in_the_domain L h,
   fun f hflip hn => any_level_register_is_the_face f hflip hn,
   fun L h => ⟨(the_driver_is_the_composites_character L h).1,
               (the_driver_is_the_composites_character L h).2.1,
               (the_driver_is_the_composites_character L h).2.2.1⟩,
   stepShadow_conj_blind⟩

/-! ## Axiom footprint -/

#print axioms orientChar_eq_sign
#print axioms the_register_facts_are_about_the_binary
#print axioms the_premises_are_repertoire_quantified
#print axioms the_composite_is_in_the_domain
#print axioms any_level_register_is_the_face
#print axioms no_second_binary
#print axioms nothing_to_differ_about_on_the_zero_set
#print axioms the_driver_is_the_composites_character
#print axioms the_character_is_a_property_of_the_event
#print axioms nothing_is_transposed
#print axioms refutes_the_sense_as_the_driver
#print axioms refutes_the_sense_carries_orientation
#print axioms refutes_a_level_specific_register
#print axioms refutes_a_free_assignment
#print axioms the_orientation_driver_is_not_a_transposition

end RET.Neuro.TheOrientationDriverIsNotATransposition
