/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheMeshHasOneOutside — a carrier bearing no distinguishing structure is a subsingleton, so an outside
  that bears none and is reached is the sink, uniquely; completing a mesh by it, every boundary face steps
  into it by the return leg, all to one point; no step leaves a face in place; every chord meets it twice
  or never, its two ends the legs' swap; and it is entered as often as it is left, two ends per open chord

## §1 — the outside

A carrier bears no distinguishing structure exactly when it is a subsingleton
(`subsingleton_iff_no_distinguishing`, from `Q3SelfRelation` and `Q2Undifferentiated`). So a carrier that
bears none and is inhabited is equivalent to `Sink`, and the equivalence is unique
(`the_outside_is_the_sink`). Every carrier has exactly one map into it, the return leg
(`the_return_leg_is_the_only_way_in`).

## §2 — the completion

`Completed M := (M × Face) ⊕ Sink`. A step crosses a cell, or passes through the face's gluing
(`glueOut`): to the face across where the face is glued, by the return leg into `Sink` where it is not
(`CStep`). No step leaves a face in place (`nothing_rests`), and `Sink` takes no step of its own
(`the_outside_takes_no_step`). Every boundary face steps into the outside by the return leg
(`a_boundary_face_steps_out_by_the_return_leg`), all to one point (`all_step_out_to_one_point`), so any two
boundary faces are joined through it (`joined_through_the_outside`).

## §3 — each chord meets the outside twice or never

The faces of a chord stepping into the outside are its boundary faces (`steps_out_iff_boundary`), so they
number two or none (`each_chord_meets_the_outside_twice_or_never`). A boundary face's partner is the other
end of its own chord, and labelling the two ends by the two legs, either way, carries the pairing to the
legs' swap (`the_two_ends_are_the_legs_swap`).

## §4 — entered as often as left

Boundary faces in one chord form parts of exactly two (`part_sameChord`, `part_card_two`), so the faces
stepping into the outside are twice the open chords (`entered_as_often_as_left`), and even
(`the_boundary_is_even`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheBoundarysPairingClosesEveryChord
import RET.Philosophy.Q2Undifferentiated
import RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.TheMeshHasOneOutside

open RET.Philosophy.PriorityFromInitiality (Sink terminalMap terminalMap_unique sinkPoint sink_subsingleton)
open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped (DistinguishingStructure)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)
open RET.Convergence.TheLegsForceTheDoubling (legSwap)
open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Face)
open RET.Convergence.TheChordsCloseOrEndOnTheBoundaryInPairs
  (Gluing cross crossing_never_rests chord mem_chord)
open RET.Convergence.EveryChordHasTwoBoundaryFacesOrNone
  (two_boundary_faces_or_none each_boundary_face_has_one_partner the_partner_relation_is_symmetric)
open RET.Convergence.TheBoundarysPairingClosesEveryChord
  (Bd partner partner_ne partner_mem_chord the_pairing_is_the_legs_swap)
open RET.Convergence.TheExchangesThatConnectMustReturn (part parts mem_part)

/-! ## §1 — the outside -/

/-- **F — A CARRIER BEARS NO DISTINGUISHING STRUCTURE EXACTLY WHEN IT IS A SUBSINGLETON.** -/
theorem subsingleton_iff_no_distinguishing (O : Type) :
    Subsingleton O ↔ ¬ Nonempty (DistinguishingStructure O) :=
  ⟨fun h => @RET.Philosophy.Q3SelfRelation.Q3_no_DistinguishingStructure_under_undetermined O h,
   fun h => RET.Philosophy.Q2Undifferentiated.Q2_no_DS_implies_Undifferentiated O h⟩

/-- **F — AN OUTSIDE THAT BEARS NO DISTINGUISHING STRUCTURE AND IS REACHED IS THE SINK, UNIQUELY.** -/
theorem the_outside_is_the_sink (O : Type) (hO : ¬ Nonempty (DistinguishingStructure O)) (o : O) :
    Nonempty (O ≃ Sink.{0}) ∧ Subsingleton (O ≃ Sink.{0}) := by
  haveI : Subsingleton O := (subsingleton_iff_no_distinguishing O).mpr hO
  exact ⟨⟨⟨fun _ => sinkPoint, fun _ => o, fun x => Subsingleton.elim _ _,
      fun u => @Subsingleton.elim _ sink_subsingleton _ _⟩⟩,
    ⟨fun e f => Equiv.ext fun x => Subsingleton.elim _ _⟩⟩

/-- **F — the sink bears no distinguishing structure.** -/
theorem the_sink_bears_none : ¬ Nonempty (DistinguishingStructure Sink.{0}) :=
  RET.Philosophy.Q3SelfRelation.Q3_no_DistinguishingStructure_under_undetermined

/-- **F — every carrier has exactly one map into the sink: the return leg.** -/
theorem the_return_leg_is_the_only_way_in (β : Type) (f : β → Sink.{0}) : f = terminalMap β :=
  (terminalMap_unique β).elim _ _

/-! ## §2 — the completion -/

/-- The **completion**: the faces of the cells, and the sink. -/
abbrev Completed (M : Type) : Type := (M × Face) ⊕ Sink.{0}

variable {M : Type} [Fintype M] [DecidableEq M] (g : Gluing M)

/-- The step through a face's gluing: to the face across where it is glued, into the sink by the return
leg where it is not. -/
def glueOut (y : M × Face) : Completed M :=
  if g.glue y = y then .inr (terminalMap (M × Face) y) else .inl (g.glue y)

/-- A **step** of the completion: across a cell, or through a face's gluing. -/
def CStep (a b : Completed M) : Prop :=
  ∃ y, a = .inl y ∧ (b = .inl (cross y) ∨ b = glueOut g y)

/-- **F — NO STEP LEAVES A FACE IN PLACE.** -/
theorem nothing_rests (y : M × Face) : ¬ CStep g (.inl y) (.inl y) := by
  rintro ⟨z, hz, h⟩
  have hyz := Sum.inl_injective hz
  subst hyz
  rcases h with h | h
  · exact crossing_never_rests y (Sum.inl_injective h).symm
  · by_cases hb : g.glue y = y
    · rw [glueOut, if_pos hb] at h
      exact Sum.inl_ne_inr h
    · rw [glueOut, if_neg hb] at h
      exact hb (Sum.inl_injective h).symm

/-- **F — the sink takes no step of its own.** -/
theorem the_outside_takes_no_step (o : Sink.{0}) (b : Completed M) : ¬ CStep g (.inr o) b := by
  rintro ⟨z, hz, -⟩
  exact Sum.inr_ne_inl hz

/-- **F — a face steps into the sink exactly when it is a boundary face.** -/
theorem steps_out_iff_boundary (y : M × Face) :
    glueOut g y = .inr sinkPoint ↔ g.glue y = y := by
  by_cases hb : g.glue y = y
  · rw [glueOut, if_pos hb]
    exact ⟨fun _ => hb, fun _ => rfl⟩
  · rw [glueOut, if_neg hb]
    exact ⟨fun h => absurd h Sum.inl_ne_inr, fun h => absurd h hb⟩

/-- **F — A BOUNDARY FACE STEPS OUT BY THE RETURN LEG.** -/
theorem a_boundary_face_steps_out_by_the_return_leg (y : M × Face) (hy : g.glue y = y) :
    glueOut g y = .inr (terminalMap (M × Face) y) := by
  unfold glueOut; rw [if_pos hy]

/-- **F — ALL BOUNDARY FACES STEP OUT TO ONE POINT.** -/
theorem all_step_out_to_one_point (x y : M × Face) (hx : g.glue x = x) (hy : g.glue y = y) :
    glueOut g x = glueOut g y := by
  rw [(steps_out_iff_boundary g x).mpr hx, (steps_out_iff_boundary g y).mpr hy]

/-- **F — so any two boundary faces are joined through the outside.** -/
theorem joined_through_the_outside (x y : M × Face) (hx : g.glue x = x) (hy : g.glue y = y) :
    Relation.EqvGen (CStep g) (.inl x) (.inl y) := by
  have h1 : CStep g (.inl x) (.inr sinkPoint) :=
    ⟨x, rfl, Or.inr ((steps_out_iff_boundary g x).mpr hx).symm⟩
  have h2 : CStep g (.inl y) (.inr sinkPoint) :=
    ⟨y, rfl, Or.inr ((steps_out_iff_boundary g y).mpr hy).symm⟩
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h1)
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h2))

/-- **F — the completion changes nothing within the mesh.** -/
theorem the_mesh_is_unchanged (y : M × Face) (hy : g.glue y ≠ y) : glueOut g y = .inl (g.glue y) := by
  unfold glueOut; rw [if_neg hy]

/-! ## §3 — each chord meets the outside twice or never -/

/-- **F — EVERY CHORD MEETS THE OUTSIDE TWICE OR NEVER.** -/
theorem each_chord_meets_the_outside_twice_or_never (x : M × Face) :
    ((chord g x).filter fun y => glueOut g y = .inr sinkPoint).card = 0 ∨
    ((chord g x).filter fun y => glueOut g y = .inr sinkPoint).card = 2 := by
  have h : ((chord g x).filter fun y => glueOut g y = .inr sinkPoint) =
      (chord g x).filter fun y => g.glue y = y :=
    Finset.filter_congr fun y _ => steps_out_iff_boundary g y
  rw [h]
  exact two_boundary_faces_or_none g x

/-- **F — a boundary face's partner is the other end of its own chord, and steps out to the same
point.** -/
theorem the_partner_is_the_other_end (x : Bd g) :
    (partner g x).val ∈ chord g x.val ∧ partner g x ≠ x ∧
      glueOut g x.val = glueOut g (partner g x).val :=
  ⟨partner_mem_chord g x, partner_ne g x,
   all_step_out_to_one_point g _ _ x.property (partner g x).property⟩

/-- **F — THE TWO ENDS ARE THE LEGS' SWAP.** -/
theorem the_two_ends_are_the_legs_swap (x : Bd g) (f : Leg → Bd g)
    (hf : (f .forward = x ∧ f .back = partner g x) ∨ (f .forward = partner g x ∧ f .back = x)) :
    ∀ l : Leg, partner g (f l) = f (legSwap l) :=
  the_pairing_is_the_legs_swap g x f hf

/-! ## §4 — entered as often as left -/

/-- Two boundary faces lie in one chord. -/
def SameChord (x y : Bd g) : Prop := y.val ∈ chord g x.val

noncomputable instance : DecidableRel (SameChord g) := fun x y => by unfold SameChord; infer_instance

theorem sameChord_equivalence : Equivalence (SameChord g) := by
  refine ⟨fun x => ?_, fun {x y} h => the_partner_relation_is_symmetric g h, fun {x y z} h1 h2 => ?_⟩
  · show x.val ∈ chord g x.val
    rw [mem_chord]; exact Relation.EqvGen.refl _
  · show z.val ∈ chord g x.val
    unfold SameChord at h1 h2
    rw [mem_chord] at *
    exact Relation.EqvGen.trans _ _ _ h1 h2

/-- **F — a boundary face's part is itself and its partner.** -/
theorem part_sameChord (x : Bd g) : part (SameChord g) x = {x, partner g x} := by
  ext y
  rw [mem_part, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hy
    by_cases hyx : y = x
    · exact Or.inl hyx
    · right
      apply Subtype.ext
      exact (each_boundary_face_has_one_partner g x.val x.property).unique
        ⟨hy, y.property, fun h => hyx (Subtype.ext h)⟩
        ⟨partner_mem_chord g x, (partner g x).property, fun h => partner_ne g x (Subtype.ext h)⟩
  · rintro (rfl | rfl)
    · exact (sameChord_equivalence g).refl y
    · exact partner_mem_chord g x

/-- **F — every part has exactly two faces.** -/
theorem part_card_two (x : Bd g) : (part (SameChord g) x).card = 2 := by
  rw [part_sameChord]
  exact Finset.card_pair (partner_ne g x).symm

/-- **F — ENTERED AS OFTEN AS LEFT.** The faces stepping into the outside are twice the open chords: each
open chord has one end entering and one leaving. -/
theorem entered_as_often_as_left : Fintype.card (Bd g) = 2 * parts (SameChord g) :=
  RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo.card_eq_mul_parts
    (sameChord_equivalence g) 2 (part_card_two g)

/-- **F — so the faces stepping into the outside are even in number.** -/
theorem the_boundary_is_even : Even (Fintype.card (Bd g)) :=
  ⟨parts (SameChord g), by rw [entered_as_often_as_left]; ring⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — the mesh has one outside.**

(i) A carrier bears no distinguishing structure exactly when it is a subsingleton, so one that bears
none and is reached is the sink, uniquely; every carrier has exactly one map into it.
(ii) In the completion, no step leaves a face in place and the sink takes no step of its own; a face steps
into the sink exactly when it is a boundary face, and all boundary faces step to one point.
(iii) Every chord meets the outside twice or never, its two ends the legs' swap.
(iv) The faces stepping into the outside are twice the open chords. -/
theorem the_mesh_has_one_outside :
    (∀ O : Type, ¬ Nonempty (DistinguishingStructure O) → ∀ o : O,
      Nonempty (O ≃ Sink.{0}) ∧ Subsingleton (O ≃ Sink.{0})) ∧
    (∀ (β : Type) (f : β → Sink.{0}), f = terminalMap β) ∧
    (∀ (N : Type) [Fintype N] [DecidableEq N] (h : Gluing N) (y : N × Face),
      ¬ CStep h (.inl y) (.inl y)) ∧
    (∀ (N : Type) [Fintype N] [DecidableEq N] (h : Gluing N) (y : N × Face),
      glueOut h y = .inr sinkPoint ↔ h.glue y = y) ∧
    (∀ (N : Type) [Fintype N] [DecidableEq N] (h : Gluing N) (x y : N × Face),
      h.glue x = x → h.glue y = y → Relation.EqvGen (CStep h) (.inl x) (.inl y)) ∧
    (∀ (N : Type) [Fintype N] [DecidableEq N] (h : Gluing N) (x : N × Face),
      ((chord h x).filter fun y => glueOut h y = .inr sinkPoint).card = 0 ∨
      ((chord h x).filter fun y => glueOut h y = .inr sinkPoint).card = 2) ∧
    (∀ (N : Type) [Fintype N] [DecidableEq N] (h : Gluing N),
      Fintype.card (Bd h) = 2 * parts (SameChord h)) :=
  ⟨the_outside_is_the_sink, the_return_leg_is_the_only_way_in,
   fun N _ _ h y => nothing_rests h y, fun N _ _ h y => steps_out_iff_boundary h y,
   fun N _ _ h x y hx hy => joined_through_the_outside h x y hx hy,
   fun N _ _ h x => each_chord_meets_the_outside_twice_or_never h x,
   fun N _ _ h => entered_as_often_as_left h⟩

/-! ## Axiom footprint -/

#print axioms subsingleton_iff_no_distinguishing
#print axioms the_outside_is_the_sink
#print axioms the_return_leg_is_the_only_way_in
#print axioms nothing_rests
#print axioms the_outside_takes_no_step
#print axioms steps_out_iff_boundary
#print axioms all_step_out_to_one_point
#print axioms joined_through_the_outside
#print axioms each_chord_meets_the_outside_twice_or_never
#print axioms the_two_ends_are_the_legs_swap
#print axioms part_sameChord
#print axioms entered_as_often_as_left
#print axioms the_boundary_is_even
#print axioms the_mesh_has_one_outside

end RET.Convergence.TheMeshHasOneOutside
