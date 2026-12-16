/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.SevenChannelsAreTheTetrahedronsAxes — the seven axes of `2T` are the seven symmetry
  axes of a tetrahedron: four through its vertices, three through its opposite-edge pairs — and
  the tetrahedron is CA-0's own skeleton

`TwoTAxisCount` counts seven axes and splits them 3 + 4 by a coordinate test. That split looks
like an artifact of writing the units in coordinates. It is not: it is the tetrahedron's own
axis structure, and the tetrahedron in question is the one `CA0SkeletonIsTetrahedron` shows is
the CA-0 coupling architecture's underlying skeleton (`K₄` on `{D, B, S, A}`).

Take the tetrahedron inscribed in the cube, vertices `(1,1,1), (1,−1,−1), (−1,1,−1), (−1,−1,1)`.
Then, computed from the coordinates and nothing else:

  * the four **vertex** directions are exactly the four body-diagonal axes
    (`vertex_axes_are_diag`, `vertex_axes_exhaust_diag`) — the axes carrying the three-fold
    content, order 3 and 6;
  * the three **opposite-edge pairings** have axes exactly the three coordinate directions
    (`pair_axes_are_coordinate`, `pair_axes_exhaust_coordinate`) — the axes carrying the
    four-fold content;
  * and these two families exhaust: `4 + 3 = 7` (`seven_is_four_plus_three`).

So the 3 + 4 is `(opposite-edge pairs) + (vertices)` of one tetrahedron. Since `CA-0`'s
element-grade skeleton is the tetrahedron on `{D, B, S, A}` — the trinary plus its ambient — the
four three-fold axes stand in bijection with the four CA-0 vertices (`ca0_vertex_count_matches`)
and the three four-fold axes with the three ways of splitting those four into two pairs, i.e.
with the three pairings of a view–view edge against the complementary ambient–view edge.

The edge count matches on the other side too: a tetrahedron has six edges, `2T` has exactly six
order-4 units (`fourFold_card`), and each coordinate axis carries exactly two of them
(`each_coord_carries_two`) — two edges per opposite-edge pairing.

## Honest scope

F (0-sorry, this module): every statement above, computed from the vertex coordinates by
`decide`, plus the consistency check that the canonicalisation used here is literally
`TwoTAxisCount.canonAxis` on the imaginary part (`canon3_agrees_with_canonAxis`), and the
cardinality welds to the shipped CA-0 vertex count.

IDENTIFIED (the reading, not proved here): that the four vertex-axes *are* the four CA-0
vertices `{D, B, S, A}` as opposed to merely being equinumerous with them, and correspondingly
that the three edge-pair axes are the three complementary-edge pairings. The cardinality welds
are theorems; the assignment is a reading, and no theorem below depends on it.
-/

import RET.Neuro.ChannelLevelAggregatesToOneModulation
import RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.SevenChannelsAreTheTetrahedronsAxes

open RET.Neuro.BinaryTetrahedralUnits
open RET.Neuro.TwoTAxisCount (canonAxis axial axes coordAxes)
open RET.Neuro.AxisGateGroupIsCyclic (diagAxes)
open RET.Neuro.ChannelLevelAggregatesToOneModulation (threeFold fourFold fourFold_card)

/-! ## §0 — directions in `ℤ³`, canonicalised the same way `TwoTAxisCount` does -/

/-- A direction, canonicalised by sign: negate unless the first nonzero entry is positive. This
is `TwoTAxisCount.canonAxis`'s rule, lifted off `HQ` so it can be applied to geometric points. -/
def canon3 (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  if 0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2.1) ∨ (v.1 = 0 ∧ v.2.1 = 0 ∧ 0 < v.2.2)
  then v else (-v.1, -v.2.1, -v.2.2)

/-- **F — the lifted canonicalisation is literally the one the axis count uses.** Applied to a
unit's imaginary part it reproduces `canonAxis`, so the two families compared below are compared
in the same coordinates. -/
theorem canon3_agrees_with_canonAxis :
    ∀ x ∈ axial, canon3 (x.b, x.c, x.d) = canonAxis x := by decide

/-- Difference of two points. -/
def sub3 (u v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)

/-- Cross product. -/
def cross3 (u v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

/-- Two directions are parallel when their cross product vanishes — the same test
`TwoTAxisCount.parallel` uses, so "same axis" means the same thing here as there. -/
def parallel3 (u v : ℤ × ℤ × ℤ) : Prop := cross3 u v = (0, 0, 0)

instance (u v : ℤ × ℤ × ℤ) : Decidable (parallel3 u v) := by unfold parallel3; infer_instance

/-! ## §1 — the tetrahedron, and its two families of axes -/

/-- The tetrahedron inscribed in the cube. Its four vertices are four of the cube's eight
corners, no two adjacent. -/
def tetraVerts : List (ℤ × ℤ × ℤ) := [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]

theorem tetra_vertex_count : tetraVerts.length = 4 := by decide

/-- The three ways of splitting the four vertices into two disjoint pairs — i.e. the three
pairs of opposite edges. Each entry `(A, B, C, D)` names the edge pair `{AB, CD}`. -/
def oppositeEdgePairs :
    List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
  [((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)),
   ((1, 1, 1), (-1, 1, -1), (1, -1, -1), (-1, -1, 1)),
   ((1, 1, 1), (-1, -1, 1), (1, -1, -1), (-1, 1, -1))]

theorem opposite_pair_count : oppositeEdgePairs.length = 3 := by decide

/-- The axis of an opposite-edge pair: the common perpendicular of the two edge directions. -/
def pairAxis (p : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) : ℤ × ℤ × ℤ :=
  cross3 (sub3 p.1 p.2.1) (sub3 p.2.2.1 p.2.2.2)

/-! ## §2 — the vertex axes are exactly the body-diagonal (three-fold) axes -/

/-- **F — each tetrahedron vertex direction is one of `2T`'s body-diagonal axes.** -/
theorem vertex_axes_are_diag : ∀ V ∈ tetraVerts, canon3 V ∈ diagAxes := by decide

/-- **F — and they exhaust them**: every body-diagonal axis is a vertex direction. Four
vertices, four axes, and the correspondence is onto. -/
theorem vertex_axes_exhaust_diag : ∀ v ∈ diagAxes, ∃ V ∈ tetraVerts, canon3 V = v := by decide

/-- **F — distinct vertices give distinct axes**, so the correspondence is a bijection. -/
theorem vertex_axes_injective :
    ∀ V ∈ tetraVerts, ∀ W ∈ tetraVerts, canon3 V = canon3 W → V = W := by decide

/-! ## §3 — the opposite-edge-pair axes are exactly the coordinate (four-fold) axes -/

/-- **F — each opposite-edge pairing's axis is a coordinate axis.** -/
theorem pair_axes_are_coordinate :
    ∀ p ∈ oppositeEdgePairs, ∃ v ∈ coordAxes, parallel3 (pairAxis p) v := by decide

/-- **F — and they exhaust them**: every coordinate axis is the axis of one of the three
pairings. -/
theorem pair_axes_exhaust_coordinate :
    ∀ v ∈ coordAxes, ∃ p ∈ oppositeEdgePairs, parallel3 (pairAxis p) v := by decide

/-- **F — the three pairings give three genuinely different axes.** No two of them are
parallel, so the count 3 is not a collapse. -/
theorem pair_axes_pairwise_distinct :
    ∀ p ∈ oppositeEdgePairs, ∀ q ∈ oppositeEdgePairs,
      parallel3 (pairAxis p) (pairAxis q) → p = q := by decide

/-- **F — none of the pair axes is a vertex axis.** The two families are disjoint, which is
what makes `3 + 4` a partition rather than an overlap. -/
theorem pair_axes_are_not_vertex_axes :
    ∀ p ∈ oppositeEdgePairs, ∀ V ∈ tetraVerts, ¬ parallel3 (pairAxis p) (canon3 V) := by decide

/-! ## §4 — the two families exhaust the seven -/

/-- **F — four vertices plus three opposite-edge pairings are the seven axes.** -/
theorem seven_is_four_plus_three :
    axes.length = 7 ∧ diagAxes.length = 4 ∧ coordAxes.length = 3 ∧
    tetraVerts.length = 4 ∧ oppositeEdgePairs.length = 3 ∧
    tetraVerts.length + oppositeEdgePairs.length = axes.length := by decide

/-! ## §5 — the edge side: six edges, six four-fold units, two per coordinate axis -/

/-- **F — each coordinate axis carries exactly two order-4 units.** With six order-4 units in
all (`fourFold_card`) and three coordinate axes, this is the tetrahedron's six edges
distributed two per opposite-edge pairing. -/
theorem each_coord_carries_two :
    ∀ v ∈ coordAxes, (fourFold.filter (fun x => decide (canonAxis x = v))).length = 2 := by
  decide

/-- **F — each body-diagonal axis carries exactly two order-3 units.** The trinary content is
likewise two per vertex — a generator and its inverse. -/
theorem each_diag_carries_two :
    ∀ v ∈ diagAxes, (threeFold.filter (fun x => decide (canonAxis x = v))).length = 2 := by
  decide

/-- **F — six order-4 units, six tetrahedron edges.** -/
theorem six_edges_six_fourfold :
    fourFold.length = 6 ∧ 2 * oppositeEdgePairs.length = 6 :=
  ⟨fourFold_card, by decide⟩

/-! ## §6 — the weld to CA-0's skeleton -/

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex card_Vertex_eq_4)

/-- **F — the four three-fold axes are equinumerous with CA-0's four vertices.**
`CA0SkeletonIsTetrahedron` shows CA-0's element-grade skeleton is the tetrahedron `K₄` on
`{D, B, S, A}`; the tetrahedron whose vertex axes carry `2T`'s three-fold content has the same
four vertices. This is a cardinality weld, stated as one — the assignment of a particular axis
to a particular view is a reading, not a theorem, and nothing here depends on it. -/
theorem ca0_vertex_count_matches : Fintype.card Vertex = diagAxes.length := by
  rw [card_Vertex_eq_4]
  exact (seven_is_four_plus_three.2.1).symm

/-- **F — and the three four-fold axes are equinumerous with the three ways of pairing those
four vertices into two disjoint pairs**, i.e. with the three pairings of a view–view edge
against the complementary ambient–view edge. -/
theorem ca0_edge_pairing_count_matches :
    coordAxes.length = oppositeEdgePairs.length := by decide

/-! ## §7 — capstone -/

/-- **F (capstone) — the seven axes are one tetrahedron's seven symmetry axes.**

(i) The canonicalisation used here is `TwoTAxisCount`'s, applied to geometric points.
(ii) The four vertex directions of the inscribed tetrahedron are exactly the four body-diagonal
axes, bijectively.
(iii) The three opposite-edge pairings have exactly the three coordinate axes, bijectively, and
the two families are disjoint.
(iv) So `7 = 4 + 3` is `vertices + opposite-edge pairs`, not a coordinate artifact.
(v) Each coordinate axis carries two of the six order-4 units and each body-diagonal axis two
of the eight order-3 units.
(vi) The four three-fold axes are equinumerous with CA-0's four skeleton vertices and the three
four-fold axes with the three pairings of them. -/
theorem seven_channels_are_the_tetrahedrons_axes :
    (∀ x ∈ axial, canon3 (x.b, x.c, x.d) = canonAxis x) ∧
    (∀ V ∈ tetraVerts, canon3 V ∈ diagAxes) ∧
    (∀ v ∈ diagAxes, ∃ V ∈ tetraVerts, canon3 V = v) ∧
    (∀ p ∈ oppositeEdgePairs, ∃ v ∈ coordAxes, parallel3 (pairAxis p) v) ∧
    (∀ v ∈ coordAxes, ∃ p ∈ oppositeEdgePairs, parallel3 (pairAxis p) v) ∧
    (∀ p ∈ oppositeEdgePairs, ∀ V ∈ tetraVerts, ¬ parallel3 (pairAxis p) (canon3 V)) ∧
    (tetraVerts.length + oppositeEdgePairs.length = axes.length) ∧
    (∀ v ∈ coordAxes, (fourFold.filter (fun x => decide (canonAxis x = v))).length = 2) ∧
    (Fintype.card Vertex = diagAxes.length) :=
  ⟨canon3_agrees_with_canonAxis, vertex_axes_are_diag, vertex_axes_exhaust_diag,
   pair_axes_are_coordinate, pair_axes_exhaust_coordinate, pair_axes_are_not_vertex_axes,
   seven_is_four_plus_three.2.2.2.2.2, each_coord_carries_two, ca0_vertex_count_matches⟩

/-! ## Axiom footprint -/

#print axioms canon3_agrees_with_canonAxis
#print axioms vertex_axes_are_diag
#print axioms vertex_axes_exhaust_diag
#print axioms vertex_axes_injective
#print axioms pair_axes_are_coordinate
#print axioms pair_axes_exhaust_coordinate
#print axioms pair_axes_pairwise_distinct
#print axioms pair_axes_are_not_vertex_axes
#print axioms seven_is_four_plus_three
#print axioms each_coord_carries_two
#print axioms each_diag_carries_two
#print axioms six_edges_six_fourfold
#print axioms ca0_vertex_count_matches
#print axioms ca0_edge_pairing_count_matches
#print axioms seven_channels_are_the_tetrahedrons_axes

end RET.Neuro.SevenChannelsAreTheTetrahedronsAxes
