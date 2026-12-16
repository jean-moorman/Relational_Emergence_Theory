/-
Copyright (c) 2026 RET program. GPL-3.0.

# EachGluedPairCarriesOneCrossing — a gluing given by one crossing per glued pair, on one of its two
  faces, with the crossing back read as its conjugate: crossing and crossing back return every corner,
  and the frame across is the conjugate of the frame; every lifted gluing is given this way; and every
  mesh gluing's flag gluing is the flag gluing of one given this way

## §1 — the conjugate's three facts

The conjugate of a whole-level element is whole-level (`inv_mem`), its conjugate is the element again
(`inv_inv'`), reading through the element after its conjugate returns every corner (`cmap_inv_right`), and
the conjugate carries the face across back onto the face (`inv_carries`).

## §2 — one crossing per glued pair

`Crossings M`: a gluing of the cells' faces; for each face, whether it carries its pair's crossing
(`carriesSide`), the two faces of a glued pair differing (`sides_differ`); and on a carrying face a
whole-level element carrying the face's corners onto the face across (`forward`, `carries`). The frame
of a face (`frameOf`) is its crossing where it carries one and the conjugate of the crossing across where
it does not.

## §3 — the laws, as theorems

  > **`frameOf_carries`** — every glued face's frame carries its corners onto the face across;
  > **`frameOf_back`** — crossing and crossing back return every corner of the face;
  > **`frameOf_reverse`** — the frame across is the conjugate of the frame.

So a gluing by crossings is a lifted gluing (`toLiftedGluing`).

## §4 — nothing is lost

Every lifted gluing is the lifted gluing of crossings with the same gluing and the same frames
(`ofLifted_glue`, `ofLifted_frame`). Every mesh gluing gives crossings (`ofMesh`) whose lifted gluing has
the same gluing (`ofMesh_glue`) and the same gluing of flags (`ofMesh_glueFlag`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheGluingReadsBackThroughTheConjugate
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace RET.Convergence.EachGluedPairCarriesOneCrossing

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (HH)
open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Sub Face onFace)
open RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels (levelElements)
open RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce (inv)
open RET.Convergence.TheChordsCloseOrEndOnTheBoundaryInPairs (Gluing)
open RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary
  (MeshGluing cmap glueFlag glueFlag_of_fixed glueFlag_of_ne legImage Flag flagFace
   the_leg_lies_in_its_face)
open RET.Convergence.TheGluingReadsBackThroughTheConjugate (LiftedGluing reading_back_undoes_it)

/-! ## §1 — the conjugate's three facts -/

/-- **F — the conjugate of a whole-level element is whole-level.** -/
theorem inv_mem : ∀ x ∈ levelElements, inv x ∈ levelElements := by decide +kernel

/-- **F — the conjugate of the conjugate is the element.** -/
theorem inv_inv' : ∀ x ∈ levelElements, inv (inv x) = x := by decide +kernel

/-- **F — reading through an element after its conjugate returns every corner.** -/
theorem cmap_inv_right : ∀ x ∈ levelElements, ∀ S : Sub, cmap x (cmap (inv x) S) = S := by
  unfold cmap; decide +kernel

/-- **F — the conjugate carries the face across back onto the face.** -/
theorem inv_carries : ∀ x ∈ levelElements, ∀ F F' : Face,
    (∀ S : Sub, onFace F S = true → onFace F' (cmap x S) = true) →
    ∀ S : Sub, onFace F' S = true → onFace F (cmap (inv x) S) = true := by
  unfold cmap; decide +kernel

/-- **F — so reading through a whole-level element is injective.** -/
theorem cmap_injective (x : HH) (hx : x ∈ levelElements) : Function.Injective (cmap x) := by
  intro S T h
  have h1 := reading_back_undoes_it x hx S
  have h2 := reading_back_undoes_it x hx T
  rw [h] at h1
  exact h1.symm.trans h2

/-! ## §2 — one crossing per glued pair -/

/-- A gluing given by **one crossing per glued pair**: the gluing; which face of each pair carries the
crossing, the two faces of a glued pair differing; and on a carrying face a whole-level element carrying
its corners onto the face across. -/
structure Crossings (M : Type) extends Gluing M where
  carriesSide : M × Face → Bool
  sides_differ : ∀ z, glue z ≠ z → carriesSide (glue z) = !carriesSide z
  forward : M × Face → HH
  forward_mem : ∀ z, forward z ∈ levelElements
  carries : ∀ z, glue z ≠ z → carriesSide z = true →
    ∀ S, onFace z.2 S = true → onFace (glue z).2 (cmap (forward z) S) = true

variable {M : Type}

/-- The **frame** of a face: its crossing where it carries one, the conjugate of the crossing across where
it does not. -/
noncomputable def Crossings.frameOf (C : Crossings M) (z : M × Face) : HH :=
  if C.carriesSide z then C.forward z else inv (C.forward (C.glue z))

theorem Crossings.frameOf_mem (C : Crossings M) (z : M × Face) : C.frameOf z ∈ levelElements := by
  unfold Crossings.frameOf
  split_ifs
  · exact C.forward_mem z
  · exact inv_mem _ (C.forward_mem _)

theorem Crossings.glue_ne (C : Crossings M) {z : M × Face} (hz : C.glue z ≠ z) :
    C.glue (C.glue z) ≠ C.glue z := by
  rw [C.involutive z]; exact fun h => hz h.symm

theorem Crossings.across_true (C : Crossings M) {z : M × Face} (hz : C.glue z ≠ z)
    (hs : C.carriesSide z = false) : C.carriesSide (C.glue z) = true := by
  rw [C.sides_differ z hz, hs]; rfl

theorem Crossings.across_false (C : Crossings M) {z : M × Face} (hz : C.glue z ≠ z)
    (hs : C.carriesSide z = true) : C.carriesSide (C.glue z) = false := by
  rw [C.sides_differ z hz, hs]; rfl

/-! ## §3 — the laws, as theorems -/

/-- **F — EVERY GLUED FACE'S FRAME CARRIES ITS CORNERS ONTO THE FACE ACROSS.** -/
theorem Crossings.frameOf_carries (C : Crossings M) (z : M × Face) (hz : C.glue z ≠ z) (S : Sub)
    (hS : onFace z.2 S = true) : onFace (C.glue z).2 (cmap (C.frameOf z) S) = true := by
  unfold Crossings.frameOf
  cases hs : C.carriesSide z
  · rw [if_neg (by simp)]
    have hc := C.carries (C.glue z) (C.glue_ne hz) (C.across_true hz hs)
    rw [C.involutive z] at hc
    exact inv_carries _ (C.forward_mem _) _ _ hc S hS
  · rw [if_pos rfl]
    exact C.carries z hz hs S hS

/-- **F — CROSSING AND CROSSING BACK RETURN EVERY CORNER.** -/
theorem Crossings.frameOf_back (C : Crossings M) (z : M × Face) (hz : C.glue z ≠ z) (S : Sub) :
    cmap (C.frameOf (C.glue z)) (cmap (C.frameOf z) S) = S := by
  unfold Crossings.frameOf
  cases hs : C.carriesSide z
  · have h2 := C.across_true hz hs
    simp only [h2, Bool.false_eq_true, ↓reduceIte]
    exact cmap_inv_right _ (C.forward_mem _) S
  · have h2 := C.across_false hz hs
    simp only [h2, Bool.false_eq_true, ↓reduceIte]
    rw [C.involutive z]
    exact reading_back_undoes_it _ (C.forward_mem _) S

/-- **F — THE FRAME ACROSS IS THE CONJUGATE OF THE FRAME.** -/
theorem Crossings.frameOf_reverse (C : Crossings M) (z : M × Face) (hz : C.glue z ≠ z) :
    C.frameOf (C.glue z) = inv (C.frameOf z) := by
  unfold Crossings.frameOf
  cases hs : C.carriesSide z
  · have h2 := C.across_true hz hs
    simp only [h2, Bool.false_eq_true, ↓reduceIte]
    rw [inv_inv' _ (C.forward_mem _)]
  · have h2 := C.across_false hz hs
    simp only [h2, Bool.false_eq_true, ↓reduceIte]
    rw [C.involutive z]

/-- **The lifted gluing of crossings.** -/
noncomputable def Crossings.toLiftedGluing (C : Crossings M) : LiftedGluing M where
  glue := C.glue
  involutive := C.involutive
  frame := C.frameOf
  frame_mem := C.frameOf_mem
  carries := fun z hz S hS => C.frameOf_carries z hz S hS
  back := fun z hz S _ => C.frameOf_back z hz S
  reverse := fun z hz => C.frameOf_reverse z hz

/-! ## §4 — nothing is lost -/

variable [Fintype M] [DecidableEq M]

/-- Which face of a pair carries the crossing, read off an enumeration of the faces: the earlier one. -/
noncomputable def sideOf (g : M × Face → M × Face) (z : M × Face) : Bool :=
  decide (Fintype.equivFin (M × Face) z ≤ Fintype.equivFin (M × Face) (g z))

theorem sideOf_differs (g : M × Face → M × Face) (hg : Function.Involutive g) (z : M × Face)
    (hz : g z ≠ z) : sideOf g (g z) = !sideOf g z := by
  unfold sideOf
  rw [hg z]
  have hne : Fintype.equivFin (M × Face) z ≠ Fintype.equivFin (M × Face) (g z) :=
    fun h => hz ((Fintype.equivFin (M × Face)).injective h).symm
  rcases lt_or_gt_of_ne hne with h | h
  · rw [decide_eq_false (not_le.mpr h), decide_eq_true h.le]; rfl
  · rw [decide_eq_true h.le, decide_eq_false (not_le.mpr h)]; rfl

/-- **The crossings of a lifted gluing**: the earlier face of each pair carries the pair's frame. -/
noncomputable def ofLifted (G : LiftedGluing M) : Crossings M where
  glue := G.glue
  involutive := G.involutive
  carriesSide := sideOf G.glue
  sides_differ := sideOf_differs G.glue G.involutive
  forward := G.frame
  forward_mem := G.frame_mem
  carries := fun z hz _ S hS => G.carries z hz S hS

/-- **F — the gluing is kept.** -/
theorem ofLifted_glue (G : LiftedGluing M) : (ofLifted G).toLiftedGluing.glue = G.glue := rfl

/-- **F — EVERY LIFTED GLUING IS GIVEN BY ITS CROSSINGS**: the frames are kept, at glued faces and at the
boundary. -/
theorem ofLifted_frame (G : LiftedGluing M) (z : M × Face) :
    (ofLifted G).toLiftedGluing.frame z = G.frame z := by
  show (ofLifted G).frameOf z = G.frame z
  unfold Crossings.frameOf
  by_cases hz : G.glue z = z
  · have hs : (ofLifted G).carriesSide z = true := by
      show sideOf G.glue z = true
      unfold sideOf; rw [hz]; simp
    rw [if_pos hs]; rfl
  · cases hs : (ofLifted G).carriesSide z
    · rw [if_neg (by simp)]
      show inv (G.frame (G.glue z)) = G.frame z
      rw [G.reverse z hz, inv_inv' _ (G.frame_mem z)]
    · rw [if_pos rfl]; rfl

/-- **The crossings of a mesh gluing**: the earlier face of each pair carries the pair's frame. -/
noncomputable def ofMesh (G : MeshGluing M) : Crossings M where
  glue := G.glue
  involutive := G.involutive
  carriesSide := sideOf G.glue
  sides_differ := sideOf_differs G.glue G.involutive
  forward := G.frame
  forward_mem := G.frame_mem
  carries := fun z hz _ S hS => G.carries z hz S hS

theorem ofMesh_glue (G : MeshGluing M) : (ofMesh G).toLiftedGluing.glue = G.glue := rfl

/-- **F — on a glued face's corners the frames agree.** -/
theorem ofMesh_frame_on_face (G : MeshGluing M) (z : M × Face) (hz : G.glue z ≠ z) (S : Sub)
    (hS : onFace z.2 S = true) : cmap ((ofMesh G).frameOf z) S = cmap (G.frame z) S := by
  unfold Crossings.frameOf
  cases hs : (ofMesh G).carriesSide z
  · rw [if_neg (by simp)]
    show cmap (inv (G.frame (G.glue z))) S = cmap (G.frame z) S
    apply cmap_injective (G.frame (G.glue z)) (G.frame_mem _)
    rw [cmap_inv_right _ (G.frame_mem _), G.back z hz S hS]
  · rw [if_pos rfl]; rfl

/-- **F — EVERY MESH GLUING'S FLAGS ARE GLUED AS ITS CROSSINGS GLUE THEM.** -/
theorem ofMesh_glueFlag (G : MeshGluing M) (p : M × Flag) :
    glueFlag (ofMesh G).toLiftedGluing.toMeshGluing p = glueFlag G p := by
  by_cases hz : G.glue (p.1, flagFace p.2) = (p.1, flagFace p.2)
  · rw [glueFlag_of_fixed G p hz]
    exact glueFlag_of_fixed _ p hz
  · rw [glueFlag_of_ne G p hz]
    rw [glueFlag_of_ne (ofMesh G).toLiftedGluing.toMeshGluing p hz]
    have h1 := ofMesh_frame_on_face G _ hz p.2.1 (the_leg_lies_in_its_face p.2).1
    have h2 := ofMesh_frame_on_face G _ hz _ (the_leg_lies_in_its_face p.2).2
    refine Prod.ext rfl (Prod.ext ?_ (Subtype.ext (Prod.ext ?_ rfl)))
    · exact h1
    · show legImage ((ofMesh G).frameOf (p.1, flagFace p.2)) p.2.1 p.2.2.1.1 =
        legImage (G.frame (p.1, flagFace p.2)) p.2.1 p.2.2.1.1
      unfold legImage
      rw [h1, h2]

/-! ## §5 — capstone -/

/-- **F (capstone) — each glued pair carries one crossing.**

(i) A gluing given by one crossing per glued pair, the crossing back read as its conjugate, has every
glued face's frame carrying its corners onto the face across, crossing and crossing back returning every
corner, and the frame across the conjugate of the frame.
(ii) Every lifted gluing is given by its crossings, with the same gluing and the same frames.
(iii) Every mesh gluing's flags are glued as its crossings glue them. -/
theorem each_glued_pair_carries_one_crossing :
    (∀ {N : Type} (C : Crossings N) (z : N × Face), C.glue z ≠ z →
      (∀ S, onFace z.2 S = true → onFace (C.glue z).2 (cmap (C.frameOf z) S) = true) ∧
      (∀ S, cmap (C.frameOf (C.glue z)) (cmap (C.frameOf z) S) = S) ∧
      C.frameOf (C.glue z) = inv (C.frameOf z)) ∧
    (∀ {N : Type} [Fintype N] [DecidableEq N] (G : LiftedGluing N),
      (ofLifted G).toLiftedGluing.glue = G.glue ∧
      ∀ z, (ofLifted G).toLiftedGluing.frame z = G.frame z) ∧
    (∀ {N : Type} [Fintype N] [DecidableEq N] (G : MeshGluing N) (p : N × Flag),
      glueFlag (ofMesh G).toLiftedGluing.toMeshGluing p = glueFlag G p) :=
  ⟨fun C z hz => ⟨fun S hS => C.frameOf_carries z hz S hS, fun S => C.frameOf_back z hz S,
     C.frameOf_reverse z hz⟩,
   fun G => ⟨ofLifted_glue G, ofLifted_frame G⟩,
   fun G p => ofMesh_glueFlag G p⟩

/-! ## Axiom footprint -/

#print axioms inv_mem
#print axioms inv_inv'
#print axioms cmap_inv_right
#print axioms inv_carries
#print axioms Crossings.frameOf_carries
#print axioms Crossings.frameOf_back
#print axioms Crossings.frameOf_reverse
#print axioms ofLifted_frame
#print axioms ofMesh_glueFlag
#print axioms each_glued_pair_carries_one_crossing

end RET.Convergence.EachGluedPairCarriesOneCrossing
