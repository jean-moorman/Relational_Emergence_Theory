/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheChordsCloseOrEndOnTheBoundaryInPairs — a chord crosses each cell from a face to its opposite and
  passes to the next cell through the gluing; the opposite fixes no face, so no chord stops inside a cell;
  every chord holds an even number of the faces the gluing fixes; so the boundary is even

## §1 — the step within a cell

The faces of a cell are `TheClosingFigureAndItsMirrorAreTheDoublingsHalves.Face`, and the step across a
cell is `opposite`: the same vertex, the other side, the face the mirror carries a face onto
(`mirror_maps_face_to_opposite`). It is an involution with no fixed face, so it admits no return face
(`the_crossing_admits_no_return_face`, from `ReturnFaceIsTheSymmetrization.no_returnFace_of_fixedPointFree`):
nothing inside a cell retracts a chord onto a resting place.

## §2 — a mesh, its boundary, its chords

A **mesh** is a finite set of cells and a **gluing**: an involution on the cells' faces pairing each face
with the face across from it (`Gluing`). A face the gluing fixes has no other side within the mesh: it is
a **boundary** face (`Boundary`, the gluing's `Weld`). The step across a cell is `cross`, `opposite` on the
face. A **chord** is what crossing and gluing reach from a face (`chord`), and it is closed under both
(`chord_cross_mem`, `chord_glue_mem`).

## §3 — the parity laws, over an arbitrary carrier

A finite set closed under a fixed-point-free involution has even size (`even_card_of_fixedPointFree`),
and a finite set closed under an involution has as many elements, modulo two, as fixed points
(`card_mod_two_eq_fixed`).

## §4 — the chord law

* **No chord stops inside a cell**: crossing moves every face (`crossing_never_rests`), and the only faces a
  step leaves in place are the ones the gluing fixes, the boundary (`a_step_rests_only_at_the_boundary`).
* **Every chord holds an even number of boundary faces** (`each_chord_meets_the_boundary_evenly`):
  crossing pairs the chord's faces, so the chord is even, and the gluing's fixed faces in it are as many as
  the chord, modulo two. In particular no chord holds exactly one boundary face
  (`no_chord_meets_the_boundary_once`).
* **So the boundary is even** (`the_boundary_is_even`).

Set beside the trinary's cells (`the_two_closures_and_the_legs`): reversal fixes exactly the two
closures, and the cells with exactly one end at Nothing are the two legs.

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves
import RET.Convergence.ReturnFaceIsTheSymmetrization
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.TheChordsCloseOrEndOnTheBoundaryInPairs

open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves
  (Face opposite opposite_involutive opposite_no_fixed_point faceSet mirror
   mirror_maps_face_to_opposite)
open RET.Convergence.ReturnFaceIsTheSymmetrization (IsReturnFace Weld no_returnFace_of_fixedPointFree)

/-! ## §1 — the step within a cell -/

instance : Nonempty Face := ⟨(⟨RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.D, by decide⟩,
  false)⟩

/-- **F — crossing a cell admits no return face**: the opposite fixes no face, so nothing inside a cell
retracts a chord onto a resting place. -/
theorem the_crossing_admits_no_return_face (C : Face → Face) : ¬ IsReturnFace opposite C :=
  no_returnFace_of_fixedPointFree opposite_no_fixed_point C

/-- **F (re-exported) — and the opposite is the face the mirror carries a face onto.** -/
theorem the_opposite_is_the_mirrors (f : Face) : (faceSet f).image mirror = faceSet (opposite f) :=
  mirror_maps_face_to_opposite f

/-! ## §2 — a mesh, its boundary, its chords -/

variable {M : Type} [Fintype M] [DecidableEq M]

/-- A **gluing** of a set of cells: an involution on their faces, pairing each face with the face across
from it. -/
structure Gluing (M : Type) where
  glue : M × Face → M × Face
  involutive : Function.Involutive glue

/-- The step **across a cell**: the opposite face of the same cell. -/
def cross (x : M × Face) : M × Face := (x.1, opposite x.2)

theorem cross_involutive : Function.Involutive (cross (M := M)) := by
  intro x; simp [cross, opposite_involutive]

/-- **F — crossing moves every face.** -/
theorem crossing_never_rests (x : M × Face) : cross x ≠ x := by
  intro h
  exact opposite_no_fixed_point x.2 (congrArg Prod.snd h)

/-- A **boundary** face: one the gluing fixes, with no other side within the mesh. -/
def Boundary (g : Gluing M) (x : M × Face) : Prop := x ∈ Weld g.glue

/-- One step of a chord: across the cell or through the gluing. -/
def Step (g : Gluing M) (x y : M × Face) : Prop := y = cross x ∨ y = g.glue x

/-- The **chord** through a face: every face the steps reach from it, either way. -/
noncomputable def chord (g : Gluing M) (x : M × Face) : Finset (M × Face) := by
  classical
  exact Finset.univ.filter (fun y => Relation.EqvGen (Step g) x y)

theorem mem_chord (g : Gluing M) (x y : M × Face) :
    y ∈ chord g x ↔ Relation.EqvGen (Step g) x y := by
  classical
  simp [chord]

theorem chord_cross_mem (g : Gluing M) {x y : M × Face} (h : y ∈ chord g x) : cross y ∈ chord g x := by
  rw [mem_chord] at *
  exact Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.rel _ _ (Or.inl rfl))

theorem chord_glue_mem (g : Gluing M) {x y : M × Face} (h : y ∈ chord g x) :
    g.glue y ∈ chord g x := by
  rw [mem_chord] at *
  exact Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.rel _ _ (Or.inr rfl))

theorem self_mem_chord (g : Gluing M) (x : M × Face) : x ∈ chord g x := by
  rw [mem_chord]; exact Relation.EqvGen.refl _

/-! ## §3 — the parity laws, over an arbitrary carrier -/

/-- **F — a finite set closed under a fixed-point-free involution has even size.** -/
theorem even_card_of_fixedPointFree {α : Type*} [DecidableEq α] (f : α → α)
    (hf : Function.Involutive f) :
    ∀ S : Finset α, (∀ x ∈ S, f x ∈ S) → (∀ x ∈ S, f x ≠ x) → Even S.card := by
  intro S
  induction h : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    intro hS hne
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp at h; subst h; exact ⟨0, rfl⟩
    · have hfx : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hne x hx, hS x hx⟩
      set T := (S.erase x).erase (f x) with hT
      have hcard : T.card + 2 = n := by
        rw [hT, Finset.card_erase_of_mem hfx, Finset.card_erase_of_mem hx, ← h]
        have : 2 ≤ S.card := by
          have h1 : (S.erase x).card = S.card - 1 := Finset.card_erase_of_mem hx
          have h2 : 0 < (S.erase x).card := Finset.card_pos.mpr ⟨f x, hfx⟩
          omega
        omega
      have hTS : ∀ y ∈ T, y ∈ S ∧ y ≠ x ∧ y ≠ f x := by
        intro y hy
        rw [hT, Finset.mem_erase, Finset.mem_erase] at hy
        exact ⟨hy.2.2, hy.2.1, hy.1⟩
      have hTclosed : ∀ y ∈ T, f y ∈ T := by
        intro y hy
        obtain ⟨hyS, hyx, hyfx⟩ := hTS y hy
        rw [hT, Finset.mem_erase, Finset.mem_erase]
        refine ⟨fun h' => hyx ?_, fun h' => hyfx ?_, hS y hyS⟩
        · have := congrArg f h'; rwa [hf, hf] at this
        · rw [← h', hf]
      have hTne : ∀ y ∈ T, f y ≠ y := fun y hy => hne y (hTS y hy).1
      have := ih T.card (by omega) T rfl hTclosed hTne
      rw [← hcard]
      exact this.add even_two

/-- **F — a finite set closed under an involution has as many elements as fixed points, modulo two.** -/
theorem card_mod_two_eq_fixed {α : Type*} [DecidableEq α] (f : α → α) (hf : Function.Involutive f)
    (S : Finset α) (hS : ∀ x ∈ S, f x ∈ S) :
    S.card % 2 = (S.filter (fun x => f x = x)).card % 2 := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun x => f x = x)
  have hev : Even (S.filter (fun x => ¬ f x = x)).card := by
    apply even_card_of_fixedPointFree f hf
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨hS x hx.1, fun h' => hx.2 ?_⟩
      exact ((hf x).symm.trans h').symm
    · intro x hx; exact (Finset.mem_filter.mp hx).2
  obtain ⟨k, hk⟩ := hev
  omega

/-! ## §4 — the chord law -/

/-- **F — a step leaves a face in place only through the gluing, at the boundary.** Crossing never does;
the gluing does exactly at the boundary faces. -/
theorem a_step_rests_only_at_the_boundary (g : Gluing M) (x : M × Face) :
    Step g x x ↔ Boundary g x := by
  constructor
  · rintro (h | h)
    · exact absurd h.symm (crossing_never_rests x)
    · exact h.symm
  · intro h; exact Or.inr h.symm

/-- **F — EVERY CHORD HOLDS AN EVEN NUMBER OF BOUNDARY FACES.** -/
theorem each_chord_meets_the_boundary_evenly (g : Gluing M) (x : M × Face) :
    Even ((chord g x).filter (fun y => g.glue y = y)).card := by
  have heven : Even (chord g x).card :=
    even_card_of_fixedPointFree cross cross_involutive (chord g x)
      (fun y hy => chord_cross_mem g hy) (fun y _ => crossing_never_rests y)
  have hmod := card_mod_two_eq_fixed g.glue g.involutive (chord g x)
    (fun y hy => chord_glue_mem g hy)
  obtain ⟨k, hk⟩ := heven
  rw [Nat.even_iff]
  omega

/-- **F — so no chord holds exactly one boundary face.** -/
theorem no_chord_meets_the_boundary_once (g : Gluing M) (x : M × Face) :
    ((chord g x).filter (fun y => g.glue y = y)).card ≠ 1 := by
  intro h
  have := each_chord_meets_the_boundary_evenly g x
  rw [h] at this
  exact absurd this (by decide)

/-- **F — THE BOUNDARY IS EVEN.** -/
theorem the_boundary_is_even (g : Gluing M) :
    Even ((Finset.univ : Finset (M × Face)).filter (fun y => g.glue y = y)).card := by
  have heven : Even (Finset.univ : Finset (M × Face)).card :=
    even_card_of_fixedPointFree cross cross_involutive _ (fun y _ => Finset.mem_univ _)
      (fun y _ => crossing_never_rests y)
  have hmod := card_mod_two_eq_fixed g.glue g.involutive (Finset.univ : Finset (M × Face))
    (fun y _ => Finset.mem_univ _)
  obtain ⟨k, hk⟩ := heven
  rw [Nat.even_iff]
  omega

/-! ## §5 — beside the trinary's cells -/

open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
  (Cell rev ambientCell bridgeCell legCell rev_fixes_the_two_closures one_end_at_nothing_iff_leg
   the_two_closures_are_the_two_composites sourceCell sinkCell comp)

/-- **F (re-exported) — the trinary's cells: reversal fixes exactly the two closures, which are the two
composites of the legs, and the cells with exactly one end at Nothing are the two legs.** -/
theorem the_two_closures_and_the_legs :
    (∀ c : Cell, rev c = c ↔ (c = ambientCell ∨ c = bridgeCell)) ∧
    (comp sourceCell sinkCell rfl = ambientCell ∧ comp sinkCell sourceCell rfl = bridgeCell) ∧
    (∀ c : Cell, c.1 ≠ c.2 ↔ ∃ l, legCell l = c) :=
  ⟨rev_fixes_the_two_closures, the_two_closures_are_the_two_composites, one_end_at_nothing_iff_leg⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — the chords close or end on the boundary, in pairs.**

(i) Crossing a cell is the opposite face, which the mirror carries a face onto; it fixes no face and
admits no return face.
(ii) In any mesh — any finite set of cells with a gluing of their faces — a step leaves a face in place
only through the gluing, at a boundary face.
(iii) Every chord holds an even number of boundary faces, never exactly one.
(iv) The boundary faces are even in number.
(v) Beside these, the trinary's cells: reversal fixes exactly the two closures, the two composites of the
legs, and the cells with exactly one end at Nothing are the legs. -/
theorem the_chords_close_or_end_on_the_boundary_in_pairs :
    (∀ C : Face → Face, ¬ IsReturnFace opposite C) ∧
    (∀ f : Face, (faceSet f).image mirror = faceSet (opposite f)) ∧
    (∀ (N : Type) [Fintype N] [DecidableEq N] (g : Gluing N) (x : N × Face),
      Step g x x ↔ Boundary g x) ∧
    (∀ (N : Type) [Fintype N] [DecidableEq N] (g : Gluing N) (x : N × Face),
      Even ((chord g x).filter (fun y => g.glue y = y)).card) ∧
    (∀ (N : Type) [Fintype N] [DecidableEq N] (g : Gluing N),
      Even ((Finset.univ : Finset (N × Face)).filter (fun y => g.glue y = y)).card) ∧
    ((∀ c : Cell, rev c = c ↔ (c = ambientCell ∨ c = bridgeCell)) ∧
      (∀ c : Cell, c.1 ≠ c.2 ↔ ∃ l, legCell l = c)) :=
  ⟨the_crossing_admits_no_return_face, the_opposite_is_the_mirrors,
   fun N _ _ g x => a_step_rests_only_at_the_boundary g x,
   fun N _ _ g x => each_chord_meets_the_boundary_evenly g x,
   fun N _ _ g => the_boundary_is_even g,
   ⟨rev_fixes_the_two_closures, one_end_at_nothing_iff_leg⟩⟩

/-! ## Axiom footprint -/

#print axioms the_crossing_admits_no_return_face
#print axioms crossing_never_rests
#print axioms a_step_rests_only_at_the_boundary
#print axioms even_card_of_fixedPointFree
#print axioms card_mod_two_eq_fixed
#print axioms each_chord_meets_the_boundary_evenly
#print axioms no_chord_meets_the_boundary_once
#print axioms the_boundary_is_even
#print axioms the_two_closures_and_the_legs
#print axioms the_chords_close_or_end_on_the_boundary_in_pairs

end RET.Convergence.TheChordsCloseOrEndOnTheBoundaryInPairs
