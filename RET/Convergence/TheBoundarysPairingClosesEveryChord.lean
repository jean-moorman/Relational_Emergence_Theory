/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheBoundarysPairingClosesEveryChord — each boundary face is paired with the other end of its chord;
  that pairing is an involution with no fixed face; giving the boundary its pairing as the other side of
  the gluing closes every chord, no step anywhere leaving a face in place; each open chord passes once
  through that other side, entering at one end and leaving at the other; and on any chord's two ends the
  pairing is the swap of the two legs

## §1 — the boundary's pairing

A boundary face has exactly one other boundary face in its chord
(`EveryChordHasTwoBoundaryFacesOrNone.each_boundary_face_has_one_partner`). `partner x` is that face. It
lies in the same chord (`partner_mem_chord`), differs from `x` (`partner_ne`), and the partner of the
partner is `x` (`partner_involutive`).

## §2 — the completion

The faces of the mesh, together with one further side for each boundary face (`Completed`). The step
across is the crossing on the mesh's faces and the pairing on the further side (`cross'`); the gluing is
the mesh's gluing on interior faces and joins each boundary face to its further side (`glue'`). Both are
involutions (`cross'_involutive`, `glue'_involutive`), and neither leaves any face in place
(`nothing_rests`). The completion changes nothing within the mesh: the crossing is the crossing, and an
interior face is glued as before (`the_mesh_is_unchanged`).

## §3 — each open chord passes once through the further side

From a boundary face the completed chord goes to its further side, across it to the partner's further
side, and back to the partner (`through_the_further_side`): it enters at one end and leaves at the
other.

## §4 — the two ends of a chord are the two legs

On a chord's two ends the pairing is the swap: any labelling of the two ends by the two legs carries the
pairing to `legSwap` (`the_pairing_is_the_legs_swap`), and `legSwap` is the only map on the legs that
moves both (`TheLegsForceTheDoubling.fixedPointFree_is_legSwap`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.EveryChordHasTwoBoundaryFacesOrNone
import RET.Convergence.TheLegsForceTheDoubling
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.TheBoundarysPairingClosesEveryChord

open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Face)
open RET.Convergence.TheChordsCloseOrEndOnTheBoundaryInPairs
  (Gluing cross cross_involutive crossing_never_rests chord mem_chord)
open RET.Convergence.EveryChordHasTwoBoundaryFacesOrNone
  (each_boundary_face_has_one_partner the_partner_relation_is_symmetric)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)
open RET.Convergence.TheLegsForceTheDoubling (legSwap fixedPointFree_is_legSwap)

variable {M : Type} [Fintype M] [DecidableEq M] (g : Gluing M)

/-! ## §1 — the boundary's pairing -/

/-- The boundary faces. -/
abbrev Bd : Type := {x : M × Face // g.glue x = x}

/-- The **partner** of a boundary face: the other boundary face of its chord. -/
noncomputable def partner (x : Bd g) : Bd g :=
  ⟨Classical.choose (each_boundary_face_has_one_partner g x.val x.property).exists,
   (Classical.choose_spec (each_boundary_face_has_one_partner g x.val x.property).exists).2.1⟩

theorem partner_spec (x : Bd g) :
    (partner g x).val ∈ chord g x.val ∧ (partner g x).val ≠ x.val :=
  ⟨(Classical.choose_spec (each_boundary_face_has_one_partner g x.val x.property).exists).1,
   (Classical.choose_spec (each_boundary_face_has_one_partner g x.val x.property).exists).2.2⟩

theorem partner_mem_chord (x : Bd g) : (partner g x).val ∈ chord g x.val := (partner_spec g x).1

/-- **F — the partner differs from the face.** -/
theorem partner_ne (x : Bd g) : partner g x ≠ x := fun h =>
  (partner_spec g x).2 (congrArg Subtype.val h)

/-- **F — the partner of the partner is the face.** -/
theorem partner_involutive : Function.Involutive (partner g) := by
  intro x
  have hy := partner_spec g x
  set y := partner g x
  have hz := partner_spec g y
  have hxy : x.val ∈ chord g y.val := the_partner_relation_is_symmetric g hy.1
  have huniq := (each_boundary_face_has_one_partner g y.val y.property).unique
    ⟨hz.1, (partner g y).property, hz.2⟩ ⟨hxy, x.property, fun h => hy.2 h.symm⟩
  exact Subtype.ext huniq

/-! ## §2 — the completion -/

/-- The **completion**: the mesh's faces, and one further side for each boundary face. -/
abbrev Completed : Type := (M × Face) ⊕ Bd g

/-- The step across: the crossing on the mesh, the pairing on the further side. -/
noncomputable def cross' : Completed g → Completed g
  | .inl y => .inl (cross y)
  | .inr x => .inr (partner g x)

/-- The gluing: the mesh's gluing on interior faces; each boundary face joined to its further side. -/
noncomputable def glue' : Completed g → Completed g
  | .inl y => if h : g.glue y = y then .inr ⟨y, h⟩ else .inl (g.glue y)
  | .inr x => .inl x.val

theorem cross'_involutive : Function.Involutive (cross' g) := by
  rintro (y | x)
  · simp [cross', cross_involutive y]
  · simp [cross', partner_involutive g x]

theorem glue'_involutive : Function.Involutive (glue' g) := by
  rintro (y | x)
  · by_cases h : g.glue y = y
    · simp [glue', h]
    · have h2 : g.glue (g.glue y) ≠ g.glue y := by rw [g.involutive]; exact fun e => h e.symm
      simp [glue', h, h2, g.involutive y]
      exact fun e => h e.symm
  · simp [glue', x.property]

/-- **F — NOTHING RESTS IN THE COMPLETION.** Neither the step across nor the gluing leaves any face in
place. -/
theorem nothing_rests (z : Completed g) : cross' g z ≠ z ∧ glue' g z ≠ z := by
  rcases z with y | x
  · refine ⟨fun h => crossing_never_rests y (Sum.inl_injective h), ?_⟩
    by_cases h : g.glue y = y
    · simp [glue', h]
    · simp only [glue', h, dite_false]
      exact fun e => h (Sum.inl_injective e)
  · refine ⟨fun h => partner_ne g x (Sum.inr_injective h), ?_⟩
    simp [glue']

/-- **F — the completion changes nothing within the mesh.** -/
theorem the_mesh_is_unchanged (y : M × Face) :
    cross' g (.inl y) = .inl (cross y) ∧
    (g.glue y ≠ y → glue' g (.inl y) = .inl (g.glue y)) := by
  refine ⟨rfl, fun h => ?_⟩
  simp [glue', h]

/-! ## §3 — each open chord passes once through the further side -/

/-- **F — THROUGH THE FURTHER SIDE.** From a boundary face the completed chord goes to its further side,
across it to the partner's further side, and back to the partner. -/
theorem through_the_further_side (x : Bd g) :
    glue' g (.inl x.val) = .inr x ∧ cross' g (.inr x) = .inr (partner g x) ∧
    glue' g (.inr (partner g x)) = .inl (partner g x).val := by
  refine ⟨?_, rfl, rfl⟩
  simp [glue', x.property]

/-! ## §4 — the two ends of a chord are the two legs -/

/-- **F — ON A CHORD'S TWO ENDS THE PAIRING IS THE LEGS' SWAP.** Label a boundary face and its partner by
the two legs, either way round: the pairing becomes `legSwap`. -/
theorem the_pairing_is_the_legs_swap (x : Bd g) (f : Leg → Bd g)
    (hf : (f .forward = x ∧ f .back = partner g x) ∨ (f .forward = partner g x ∧ f .back = x)) :
    ∀ l : Leg, partner g (f l) = f (legSwap l) := by
  rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> intro l <;> cases l <;>
    simp only [legSwap, h1, h2, partner_involutive g x]

/-- **F (re-exported) — and `legSwap` is the only map on the legs moving both.** -/
theorem the_swap_is_forced (f : Leg → Leg) (hf : ∀ l, f l ≠ l) : f = legSwap :=
  fixedPointFree_is_legSwap f hf

/-! ## §5 — capstone -/

/-- **F (capstone) — the boundary's pairing closes every chord.**

(i) Each boundary face's partner is the other boundary face of its chord; the pairing is an involution
moving every face.
(ii) Giving the boundary its pairing as the other side of the gluing makes both steps involutions that
leave no face in place, and changes nothing within the mesh.
(iii) From a boundary face the completed chord enters the further side and leaves it at the partner.
(iv) On a chord's two ends, under either labelling by the two legs, the pairing is the legs' swap, the
only map on the legs moving both. -/
theorem the_boundarys_pairing_closes_every_chord :
    Function.Involutive (partner g) ∧ (∀ x, partner g x ≠ x) ∧
    Function.Involutive (cross' g) ∧ Function.Involutive (glue' g) ∧
    (∀ z, cross' g z ≠ z ∧ glue' g z ≠ z) ∧
    (∀ x : Bd g, glue' g (.inl x.val) = .inr x ∧ cross' g (.inr x) = .inr (partner g x) ∧
      glue' g (.inr (partner g x)) = .inl (partner g x).val) ∧
    (∀ (x : Bd g) (f : Leg → Bd g),
      ((f .forward = x ∧ f .back = partner g x) ∨ (f .forward = partner g x ∧ f .back = x)) →
      ∀ l, partner g (f l) = f (legSwap l)) :=
  ⟨partner_involutive g, partner_ne g, cross'_involutive g, glue'_involutive g, nothing_rests g,
   through_the_further_side g, the_pairing_is_the_legs_swap g⟩

/-! ## Axiom footprint -/

#print axioms partner_involutive
#print axioms partner_ne
#print axioms cross'_involutive
#print axioms glue'_involutive
#print axioms nothing_rests
#print axioms the_mesh_is_unchanged
#print axioms through_the_further_side
#print axioms the_pairing_is_the_legs_swap
#print axioms the_boundarys_pairing_closes_every_chord

end RET.Convergence.TheBoundarysPairingClosesEveryChord
