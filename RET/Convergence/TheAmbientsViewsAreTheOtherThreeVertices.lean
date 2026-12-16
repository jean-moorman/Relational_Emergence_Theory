/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheAmbientsViewsAreTheOtherThreeVertices — the vertices the ambient is related to in the complete
  skeleton are the three trinary vertices

The architecture's skeleton is complete (`CA0SkeletonIsTetrahedron.skeleton_complete`), so the
vertices the ambient `A` is related to are exactly the other three (`mem_views_iff`, `views_eq`):
`D`, `B`, `S`. Their number is `3` (`viewCount_eq`), every vertex has that many partners
(`every_vertex_has_three_partners`), and the ordered related pairs number `4 · 3 = 12`
(`ordered_pairs_are_four_times_three`).

Nothing here reads a depth or a rate, so the view count sits upstream of everything that does — in
particular upstream of the de Sitter constant and of `Λ`'s running.

0-sorry, no `native_decide`.
-/

import RET.Convergence.CA0SkeletonIsTetrahedron
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheAmbientsViewsAreTheOtherThreeVertices

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Convergence.CA0SkeletonIsTetrahedron (Adj skeleton_complete)

/-- The **views** of the ambient: the vertices it is related to in the skeleton. -/
def views : Finset Vertex := Finset.univ.filter (fun v => Adj Vertex.A v)

/-- **F — the views are exactly the vertices other than the ambient.** -/
theorem mem_views_iff (v : Vertex) : v ∈ views ↔ v ≠ Vertex.A := by
  unfold views
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, h, -⟩
    exact fun e => h e.symm
  · intro h
    exact ⟨Finset.mem_univ _, skeleton_complete _ _ (fun e => h e.symm)⟩

/-- **F — they are `D`, `B`, `S`.** -/
theorem views_eq : views = {Vertex.D, Vertex.B, Vertex.S} := by decide

/-- **F — THERE ARE THREE.** -/
theorem viewCount_eq : views.card = 3 := by decide

/-- **F — every vertex has three partners**, one fewer than the four vertices. -/
theorem every_vertex_has_three_partners :
    ∀ v : Vertex, (Finset.univ.filter (fun u => Adj v u)).card = 3 ∧ Fintype.card Vertex = 3 + 1 := by
  decide

/-- **F — the ordered related pairs number four times three.** -/
theorem ordered_pairs_are_four_times_three :
    (Finset.univ.filter fun p : Vertex × Vertex => Adj p.1 p.2).card
      = Fintype.card Vertex * views.card := by
  decide

theorem viewCount_real : (views.card : ℝ) = 3 := by rw [viewCount_eq]; norm_num

/-- **F (capstone) — the ambient's views are the other three vertices.** -/
theorem the_ambients_views_are_the_other_three_vertices :
    (∀ v : Vertex, v ∈ views ↔ v ≠ Vertex.A) ∧
    views = {Vertex.D, Vertex.B, Vertex.S} ∧
    views.card = 3 ∧
    ((Finset.univ.filter fun p : Vertex × Vertex => Adj p.1 p.2).card
      = Fintype.card Vertex * views.card) :=
  ⟨mem_views_iff, views_eq, viewCount_eq, ordered_pairs_are_four_times_three⟩

/-! ## Axiom footprint -/

#print axioms mem_views_iff
#print axioms views_eq
#print axioms viewCount_eq
#print axioms every_vertex_has_three_partners
#print axioms ordered_pairs_are_four_times_three
#print axioms viewCount_real
#print axioms the_ambients_views_are_the_other_three_vertices

end RET.Convergence.TheAmbientsViewsAreTheOtherThreeVertices
