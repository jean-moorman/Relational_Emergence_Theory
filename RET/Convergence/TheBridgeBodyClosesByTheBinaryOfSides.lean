/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheBridgeBodyClosesByTheBinaryOfSides — the complete figure closes when every edge has exactly the
  binary of sides, which happens at four vertices and no other count; at four, the faces are the
  vertices' complements, so the figure is self-dual by complementation, and the face opposite the
  ambient is the trinary. No Euler characteristic, no Platonic inventory and no count match is used

## §1 — the sides of an edge

In the complete figure on a vertex set — every pair an edge, every triple a face — the faces on the
edge `{u, v}` are exactly the third vertices `w ≠ u, v` (`facesOn`), so there are `n − 2` of them
(`card_facesOn`). A figure is **closed** when every edge borders exactly two faces: no edge is a
boundary, and each edge has the two sides of Move 5's binary, the count of the two legs
(`TheTwoLegsAreTheMinimalBinary.leg_card`).

  > **`closed_iff_four`** — on at least two vertices, the complete figure is closed exactly when there
  > are four.

Three vertices — the trinary without its ambient — give each edge one side: the figure is open
(`the_trinary_alone_is_open`). Five give three (`five_has_three_sides`).

## §2 — the arena closes

The arena `{D, B, S, A}` has four vertices, its figure is complete from the relatings alone
(`CompleteFigureIsTheBridgePrinciple.relating_figure_is_complete`), and every edge of it borders
exactly two faces (`the_arena_closes`).

## §3 — self-duality is complementation

At four vertices the faces are exactly the vertices' complements: a three-element set is the
complement of exactly one vertex (`a_face_is_the_complement_of_one_vertex`). Incidence is symmetric —
`u` lies on the face opposite `v` exactly when `v` lies on the face opposite `u`
(`incidence_is_symmetric`) — so vertex ↦ opposite face is an incidence-reversing bijection: the figure
is its own dual (`complementation_is_the_duality`). The face opposite the ambient is the trinary: the
vertices whose position profile is not the ambient's null profile
(`the_face_opposite_the_ambient_is_the_trinary`).

## §4 — the shipped routes are convergent shadows

`BridgeBodyIsAPolytope.closes_only_at_four` (Euler characteristic) and
`BridgeIsTheSelfDualBody.duality_fixed_point_unique` (the Platonic inventory) reach the same four
(`the_shadows_agree`); neither is used above.

0-sorry, no `native_decide`.
-/

import RET.Convergence.CompleteFigureIsTheBridgePrinciple
import RET.Neuro.DualScopeIsTheRegisterExchange
import RET.Philosophy.TheTwoLegsAreTheMinimalBinary
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheBridgeBodyClosesByTheBinaryOfSides

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)

/-! ## §1 — the sides of an edge -/

section general

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The **faces on the edge `{u, v}`** of the complete figure: the third vertices. -/
def facesOn (u v : V) : Finset V := (Finset.univ.erase u).erase v

theorem mem_facesOn (u v w : V) : w ∈ facesOn u v ↔ w ≠ u ∧ w ≠ v := by
  unfold facesOn; simp [and_comm]

/-- **F — an edge borders `n − 2` faces.** -/
theorem card_facesOn {u v : V} (h : u ≠ v) : (facesOn u v).card = Fintype.card V - 2 := by
  unfold facesOn
  rw [Finset.card_erase_of_mem (by simp [Ne.symm h]), Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ]
  omega

/-- A complete figure is **closed** when every edge borders exactly two faces. -/
def Closed (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ u v : V, u ≠ v → (facesOn u v).card = 2

/-- **F — THE COMPLETE FIGURE IS CLOSED EXACTLY AT FOUR VERTICES**, given an edge to speak of. -/
theorem closed_iff_four (h2 : 2 ≤ Fintype.card V) : Closed V ↔ Fintype.card V = 4 := by
  constructor
  · intro hc
    have h1 : 1 < Fintype.card V := by omega
    obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card h1
    have := hc u v huv
    rw [card_facesOn huv] at this
    omega
  · intro h4 u v huv
    rw [card_facesOn huv, h4]

end general

/-- **F — two sides is the count of the two legs**, Move 5's binary. -/
theorem two_sides_is_the_binary :
    Fintype.card RET.Philosophy.TheTwoLegsAreTheMinimalBinary.Leg = 2 :=
  RET.Philosophy.TheTwoLegsAreTheMinimalBinary.leg_card

/-- **F — the trinary alone is open**: on three vertices each edge borders one face. -/
theorem the_trinary_alone_is_open (u v : Fin 3) (h : u ≠ v) : (facesOn u v).card = 1 := by
  rw [card_facesOn h]; simp

/-- **F — and five overshoot**: each edge borders three faces. -/
theorem five_has_three_sides (u v : Fin 5) (h : u ≠ v) : (facesOn u v).card = 3 := by
  rw [card_facesOn h]; simp

/-! ## §2 — the arena closes -/

/-- **F — the arena has four vertices.** -/
theorem the_arena_has_four : Fintype.card Vertex = 4 := by decide

/-- **F (re-exported) — its figure is complete, from the relatings alone.** -/
theorem the_arenas_figure_is_complete (u v : Vertex) (h : u ≠ v) :
    RET.Convergence.CompleteFigureIsTheBridgePrinciple.relatingFigure u v :=
  RET.Convergence.CompleteFigureIsTheBridgePrinciple.relating_figure_is_complete u v h

/-- **F — THE ARENA CLOSES**: every edge borders exactly two faces. -/
theorem the_arena_closes : Closed Vertex :=
  (closed_iff_four (by rw [the_arena_has_four]; norm_num)).mpr the_arena_has_four

/-! ## §3 — self-duality is complementation -/

/-- The **face opposite** a vertex: the other three. -/
def opposite (v : Vertex) : Finset Vertex := Finset.univ.erase v

theorem mem_opposite (u v : Vertex) : u ∈ opposite v ↔ u ≠ v := by
  unfold opposite; simp

/-- **F — the face opposite a vertex is a face**: three vertices. -/
theorem opposite_card (v : Vertex) : (opposite v).card = 3 := by
  unfold opposite
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, the_arena_has_four]

/-- **F — A FACE IS THE COMPLEMENT OF EXACTLY ONE VERTEX.** -/
theorem a_face_is_the_complement_of_one_vertex (F : Finset Vertex) (hF : F.card = 3) :
    ∃! v : Vertex, F = opposite v := by
  have hc : Fᶜ.card = 1 := by rw [Finset.card_compl, hF, the_arena_has_four]
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc
  have hFv : F = opposite v := by
    unfold opposite
    rw [← compl_compl F, hv, Finset.compl_singleton]
  refine ⟨v, hFv, fun w hw => ?_⟩
  by_contra hne
  have hv' : v ∈ opposite w := (mem_opposite v w).mpr (Ne.symm hne)
  rw [← hw, hFv, mem_opposite] at hv'
  exact hv' rfl

/-- **F — incidence is symmetric.** `u` lies on the face opposite `v` exactly when `v` lies on the
face opposite `u`. -/
theorem incidence_is_symmetric (u v : Vertex) : u ∈ opposite v ↔ v ∈ opposite u := by
  rw [mem_opposite, mem_opposite]; exact ⟨Ne.symm, Ne.symm⟩

/-- **F — COMPLEMENTATION IS THE DUALITY.** Vertex ↦ opposite face is injective, reaches every face,
and reverses incidence: the figure is its own dual. -/
theorem complementation_is_the_duality :
    Function.Injective opposite ∧
    (∀ F : Finset Vertex, F.card = 3 → ∃! v : Vertex, F = opposite v) ∧
    (∀ u v : Vertex, u ∈ opposite v ↔ v ∈ opposite u) := by
  refine ⟨fun v w h => ?_, a_face_is_the_complement_of_one_vertex, incidence_is_symmetric⟩
  by_contra hne
  have : v ∈ opposite w := (mem_opposite v w).mpr hne
  rw [← h, mem_opposite] at this
  exact this rfl

open RET.Neuro.DualScopeIsTheRegisterExchange (profile)

/-- **F — THE FACE OPPOSITE THE AMBIENT IS THE TRINARY**: exactly the vertices whose position profile
is not the ambient's null profile. -/
theorem the_face_opposite_the_ambient_is_the_trinary :
    opposite Vertex.A = Finset.univ.filter (fun v => profile v ≠ (false, false)) ∧
    profile Vertex.A = (false, false) := by
  refine ⟨?_, RET.Neuro.DualScopeIsTheRegisterExchange.the_ambient_realizes_the_null_profile⟩
  unfold opposite
  decide

/-! ## §4 — the shipped routes are convergent shadows -/

/-- **F — the Euler-characteristic route and the Platonic route reach the same four.** -/
theorem the_shadows_agree :
    (∀ n : ℕ, RET.Convergence.JitterbugHalfSystolePassage.euler
      (RET.Convergence.BridgeBodyIsAPolytope.simplexCount n) = 2 ↔ n = 4) ∧
    (∀ p : RET.Convergence.JitterbugHalfSystolePassage.Platonic,
      RET.Convergence.JitterbugHalfSystolePassage.SelfDual p.count ↔
        p = RET.Convergence.JitterbugHalfSystolePassage.Platonic.tetra) ∧
    Fintype.card Vertex = 4 :=
  ⟨RET.Convergence.BridgeBodyIsAPolytope.closes_only_at_four,
   RET.Convergence.BridgeIsTheSelfDualBody.duality_fixed_point_unique, the_arena_has_four⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — the bridge's body closes by the binary of sides, and is self-dual by
complementation.**

(i) In the complete figure an edge borders `n − 2` faces; the figure is closed — every edge with
exactly the two sides of Move 5's binary — exactly at four vertices. Three are open; five overshoot.
(ii) The arena has four vertices, its figure is complete from the relatings, and it closes.
(iii) Its faces are exactly the vertices' complements; incidence is symmetric; so complementation is
an incidence-reversing bijection and the figure is its own dual. The face opposite the ambient is the
trinary. -/
theorem the_bridge_body_closes_by_the_binary_of_sides :
    (∀ (V : Type) [Fintype V] [DecidableEq V], 2 ≤ Fintype.card V →
      (Closed V ↔ Fintype.card V = 4)) ∧
    Fintype.card RET.Philosophy.TheTwoLegsAreTheMinimalBinary.Leg = 2 ∧
    (∀ u v : Fin 3, u ≠ v → (facesOn u v).card = 1) ∧
    Fintype.card Vertex = 4 ∧
    (∀ u v : Vertex, u ≠ v → RET.Convergence.CompleteFigureIsTheBridgePrinciple.relatingFigure u v) ∧
    Closed Vertex ∧
    (Function.Injective opposite ∧
      (∀ F : Finset Vertex, F.card = 3 → ∃! v : Vertex, F = opposite v) ∧
      (∀ u v : Vertex, u ∈ opposite v ↔ v ∈ opposite u)) ∧
    opposite Vertex.A = Finset.univ.filter (fun v => profile v ≠ (false, false)) :=
  ⟨fun V _ _ h => closed_iff_four h, two_sides_is_the_binary, the_trinary_alone_is_open,
   the_arena_has_four, the_arenas_figure_is_complete, the_arena_closes,
   complementation_is_the_duality, the_face_opposite_the_ambient_is_the_trinary.1⟩

/-! ## Axiom footprint -/

#print axioms card_facesOn
#print axioms closed_iff_four
#print axioms two_sides_is_the_binary
#print axioms the_trinary_alone_is_open
#print axioms five_has_three_sides
#print axioms the_arena_closes
#print axioms opposite_card
#print axioms a_face_is_the_complement_of_one_vertex
#print axioms incidence_is_symmetric
#print axioms complementation_is_the_duality
#print axioms the_face_opposite_the_ambient_is_the_trinary
#print axioms the_shadows_agree
#print axioms the_bridge_body_closes_by_the_binary_of_sides

end RET.Convergence.TheBridgeBodyClosesByTheBinaryOfSides
