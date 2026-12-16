/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.SevenChannelsCarryTheFanoPlane — the seven channels already carry a projective
  incidence, it is the tetrahedron's own, and it is the octonion's

`SevenChannelsAreTheTetrahedronsAxes` proves the seven axes of `2T` are one tetrahedron's seven
symmetry axes: four through its vertices (the body-diagonal, three-fold channels) and three
through its opposite-edge pairings (the coordinate, four-fold channels), with the tetrahedron
being `CA0SkeletonIsTetrahedron`'s skeleton on `{D, B, S, A}`. That module stops at the counts.

It should not have. **Four vertices and three opposite-edge pairings carry an incidence, and the
incidence is the Fano plane** — the same one `CA0FanoIncidence` finds inside `Im(𝕆)`, where it is
exactly the vanishing locus of the associator.

**The six lines are forced by nothing at all** — they are the edge data. Two vertices lie in one
edge, one edge lies in one pairing, so each pairing carries two lines (`edgeLines`, six of them),
and the assignment is a function, not a choice (`each_edge_in_exactly_one_pairing`).

**The seventh is forced by pair-uniqueness.** Two pairings share no edge-line
(`no_edge_line_carries_two_pairings`), so a projective completion must add a line through them;
its third point cannot be a vertex, because that vertex already shares an edge-line with each
pairing. `seventh_line_is_forced` proves the completion is `{pairing₀, pairing₁, pairing₂}` and
nothing else, over every subset of the seven. So the plane is not fitted to the octonion; it is
what the tetrahedron already was.

**And it is literally the shipped one.** `is_the_shipped_fano_incidence` — the seven lines are
`CA0FanoIncidence.lineSets`, element for element, under the labelling that sends the three
pairings to the three quaternion imaginaries and the four vertices to the doubling unit and its
three products. No relabelling is applied.

## The seam, stated rather than smoothed

Read as directions in `Im(ℍ)` — which is all `2T` can see — the seven axes have only a
three-dimensional space to live in, and coplanarity there reproduces **six** of the seven lines.
The one it misses is exactly the pairing line (`the_pairing_line_has_no_nu_shadow`): three
coordinate axes are linearly independent, so nothing at `ν` makes them collinear.

That missing line is not a defect of the weld; it is the content `σ` adds. And `2T` confirms it
by a route with no step in common: the coordinate sector *is* the commutator subgroup, and
`ArborCarriesOnlyTheAspect.lipschitz_arbor_cannot_carry` proves a population drawn from it can
never carry, at any size. The Fano plane says those three channels glue; the group says they
cannot carry. Two algebras, one verdict.

## Honest scope

F (0-sorry, this module): the incidence and every count; the forcing of the seventh line; the
identity with the shipped octonion lines; the coplanarity comparison and the one line it misses.

IDENTIFIED (the reading, not proved here): that a channel of `2T` *is* an imaginary direction of
`𝕆` as a vector — it is not, and cannot be, since seven axes of `Im(ℍ)` span three dimensions and
`Im(𝕆)` has seven. What is proved is an isomorphism of **incidence structures**, which is what the
generation criterion needs and all it needs. No domain term occurs in any theorem.
-/

import RET.Neuro.SevenChannelsAreTheTetrahedronsAxes
import RET.Neuro.ArborCarriesOnlyTheAspect
import RET.Foundations.GroundedRoutes.Correspondences.CA0FanoIncidence
import Mathlib

set_option linter.unusedVariables false
set_option maxRecDepth 40000

namespace RET.Neuro.SevenChannelsCarryTheFanoPlane

/-! ## §0 — the seven channels, labelled by their two families

`Fin 7`: `0,1,2` are the three opposite-edge pairings (the coordinate, four-fold channels) and
`3,4,5,6` are the four vertices (the body-diagonal, three-fold channels). This is exactly
`CA0FanoIncidence`'s indexing `eₙ ↦ n − 1`, so the two families land on the quaternion
imaginaries and on the doubling unit with its three products respectively. -/

/-- A vertex of the tetrahedron, as a channel. -/
def vtx (v : Fin 4) : Fin 7 := ⟨v.val + 3, by have := v.isLt; omega⟩

/-- The vertex channels — the four body-diagonal, three-fold channels. -/
def vertexChannels : List (Fin 7) := [3, 4, 5, 6]

/-- The pairing channels — the three coordinate, four-fold channels. -/
def pairingChannels : List (Fin 7) := [0, 1, 2]

/-- **F — the two families partition the seven.** -/
theorem families_partition :
    pairingChannels.length = 3 ∧ vertexChannels.length = 4 ∧
    (∀ c : Fin 7, c ∈ pairingChannels ∨ c ∈ vertexChannels) ∧
    (∀ c : Fin 7, ¬ (c ∈ pairingChannels ∧ c ∈ vertexChannels)) := by decide

/-- **F — `vtx` is a bijection onto the vertex family.** -/
theorem vtx_bijective :
    (∀ v : Fin 4, vtx v ∈ vertexChannels) ∧
    (∀ c ∈ vertexChannels, ∃ v : Fin 4, vtx v = c) ∧
    (∀ v w : Fin 4, vtx v = vtx w → v = w) := by decide

/-! ## §1 — the tetrahedron's edge data

The three ways of splitting four vertices into two disjoint pairs, each carrying the pairing
channel it is the axis of. This is `SevenChannelsAreTheTetrahedronsAxes.oppositeEdgePairs` in
the same order, transcribed off vertex indices instead of coordinates. -/

/-- The three opposite-edge pairings, each tagged with its own channel. -/
def tetraPairings : List (Fin 7 × (Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
  [(0, (0, 1), (2, 3)), (1, (0, 2), (1, 3)), (2, (0, 3), (1, 2))]

/-- The six edges, each tagged with the pairing channel it belongs to. -/
def taggedEdges : List (Fin 7 × Fin 4 × Fin 4) :=
  (tetraPairings.map (fun t => (t.1, t.2.1))) ++ (tetraPairings.map (fun t => (t.1, t.2.2)))

/-- **F — six edges.** -/
theorem six_edges : taggedEdges.length = 6 := by decide

/-- **F — every unordered pair of distinct vertices is an edge of exactly one pairing.** So
"the pairing containing this edge" is a *function*, and the six lines below are edge data rather
than an assignment. -/
theorem each_edge_in_exactly_one_pairing :
    ∀ v w : Fin 4, v ≠ w →
      (taggedEdges.filter
        (fun e => decide ((e.2.1 = v ∧ e.2.2 = w) ∨ (e.2.1 = w ∧ e.2.2 = v)))).length = 1 := by
  decide

/-- **F — a pairing's two edges are disjoint and exhaust the four vertices.** -/
theorem pairings_are_perfect_matchings :
    ∀ t ∈ tetraPairings,
      ({t.2.1.1, t.2.1.2, t.2.2.1, t.2.2.2} : Finset (Fin 4)) = Finset.univ := by decide

/-! ## §2 — the six lines, and the seventh -/

/-- The six **edge lines**: a pairing channel together with the two vertices of one of its edges. -/
def edgeLines : List (Finset (Fin 7)) :=
  taggedEdges.map (fun e => ({e.1, vtx e.2.1, vtx e.2.2} : Finset (Fin 7)))

/-- The **pairing line**: the three pairing channels. -/
def pairingLine : Finset (Fin 7) := {0, 1, 2}

/-- The seven lines of the tetrahedron's incidence. -/
def tetraLines : List (Finset (Fin 7)) := edgeLines ++ [pairingLine]

/-- **F — no edge line carries two pairing channels.** Each contains exactly one. This is why a
projective completion needs a seventh line at all. -/
theorem no_edge_line_carries_two_pairings :
    ∀ L ∈ edgeLines, (pairingChannels.filter (fun c => decide (c ∈ L))).length = 1 := by decide

/-- **F — a vertex already shares an edge line with every pairing channel.** So no line through
two pairings can have a vertex as its third point without breaking pair-uniqueness. -/
theorem every_vertex_meets_every_pairing :
    ∀ v ∈ vertexChannels, ∀ p ∈ pairingChannels,
      (edgeLines.filter (fun L => decide (v ∈ L ∧ p ∈ L))).length = 1 := by decide

/-- **F — THE FORCING.** Any three-point line through two pairing channels that shares no two
points with an existing edge line is `{0,1,2}`, and there is no other. The seventh line is not
chosen to make a Fano plane; it is the only completion the six edge lines admit. -/
theorem seventh_line_is_forced (L : Finset (Fin 7))
    (hcard : L.card = 3) (h0 : (0 : Fin 7) ∈ L) (h1 : (1 : Fin 7) ∈ L)
    (hfresh : ∀ M ∈ edgeLines, ∀ x ∈ L, ∀ y ∈ L, x ≠ y → x ∈ M → y ∈ M → False) :
    L = pairingLine := by
  revert hcard h0 h1 hfresh
  revert L
  decide

/-! ## §3 — it is a projective plane of order two -/

/-- **F — seven lines.** -/
theorem line_count : tetraLines.length = 7 := by decide

/-- **F — three points on each.** -/
theorem three_per_line : ∀ L ∈ tetraLines, L.card = 3 := by decide

/-- **F — three lines through each point.** -/
theorem three_through_each_point :
    ∀ c : Fin 7, (tetraLines.filter (fun L => decide (c ∈ L))).length = 3 := by decide

/-- **F — any two channels lie on exactly one line.** The projective-plane axiom, so the
incidence is the Fano plane and not merely a `(7₃)`-shaped list. -/
theorem pair_unique :
    ∀ i j : Fin 7, i ≠ j → (tetraLines.filter (fun L => decide (i ∈ L ∧ j ∈ L))).length = 1 := by
  decide

/-- **F — no two lines coincide.** -/
theorem lines_distinct : tetraLines.Nodup := by decide

/-! ## §4 — the weld: it is the shipped octonion incidence, with no relabelling -/

open RET.Foundations.GroundedRoutes.Correspondences.CA0FanoIncidence (lineSets)

/-- **F — the tetrahedron's seven lines ARE `CA0FanoIncidence`'s seven**, under the labelling
that sends the three pairing channels to `e₁, e₂, e₃` (the quaternion imaginaries — the three
cross-view directions) and the four vertex channels to `eL, e₅, e₆, e₇` (the doubling unit and
its three products — the ambient with its three granular couplings). No permutation is applied:
the identity labelling works. -/
theorem is_the_shipped_fano_incidence : ∀ L : Finset (Fin 7), L ∈ tetraLines ↔ L ∈ lineSets := by
  decide

/-! ## §5 — the seam: what `ν` can and cannot see of this plane -/

/-- The axis of each channel as a direction in `Im(ℍ)`, exactly as
`SevenChannelsAreTheTetrahedronsAxes` computes it: the three pairing channels are the coordinate
axes, the four vertex channels the tetrahedron's vertex directions. -/
def axisOf : Fin 7 → ℤ × ℤ × ℤ
  | 0 => (1, 0, 0)
  | 1 => (0, 1, 0)
  | 2 => (0, 0, 1)
  | 3 => (1, 1, 1)
  | 4 => (1, -1, -1)
  | 5 => (-1, 1, -1)
  | _ => (-1, -1, 1)

/-- The determinant of three directions — zero exactly when they are coplanar. -/
def det3 (u v w : ℤ × ℤ × ℤ) : ℤ :=
  u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1)
  - u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1)
  + u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1)

/-- Three channels are **coplanar** when their `Im(ℍ)` axes are linearly dependent — the only
notion of degeneracy available at `ν`. -/
def Coplanar (i j k : Fin 7) : Prop := det3 (axisOf i) (axisOf j) (axisOf k) = 0

instance (i j k : Fin 7) : Decidable (Coplanar i j k) := by unfold Coplanar; infer_instance

/-- Three channels are **collinear** when they lie on a line of the plane. -/
def Collinear (i j k : Fin 7) : Prop := ({i, j, k} : Finset (Fin 7)) ∈ tetraLines

instance (i j k : Fin 7) : Decidable (Collinear i j k) := by unfold Collinear; infer_instance

/-- **F — coplanarity at `ν` reproduces the incidence exactly off the pairing line.** For
distinct channels, the two notions agree everywhere except on `{0,1,2}`. -/
theorem coplanar_iff_collinear_off_the_pairing_line :
    ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k →
      (Coplanar i j k ↔ (Collinear i j k ∧ ({i, j, k} : Finset (Fin 7)) ≠ pairingLine)) := by
  decide

/-- **F — the one line with no `ν` shadow.** The three pairing channels are collinear in the
plane and linearly *independent* in `Im(ℍ)`. Three axes of a three-dimensional space cannot be
made degenerate by anything the group knows; the collinearity is content `σ` adds. -/
theorem the_pairing_line_has_no_nu_shadow :
    Collinear 0 1 2 ∧ ¬ Coplanar 0 1 2 := by decide

/-- **F — and exactly one line is missed.** Six of the seven are coplanar triples. -/
theorem exactly_six_lines_have_a_nu_shadow :
    (edgeLines.length = 6) ∧
    (∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k →
      ({i, j, k} : Finset (Fin 7)) ∈ edgeLines → Coplanar i j k) := by decide

/-- **F — the missing line is the sector the group independently proves cannot carry.** Its three
channels are the coordinate ones, and `ArborCarriesOnlyTheAspect` shows a population drawn from
that sector stays in the identity coset however large it is. The plane says those three glue; the
group says they cannot advance the aspect. Two routes with no shared step. -/
theorem the_missing_line_is_the_sector_that_cannot_carry :
    (∀ c ∈ pairingChannels, c ∈ pairingLine) ∧
    (∀ L : List RET.Neuro.BinaryTetrahedralUnits.HQ,
      (∀ x ∈ L, x ∈ RET.Neuro.BinaryTetrahedralUnits.lipschitz) →
        RET.Neuro.ArborCarriesOnlyTheAspect.aspect
          (RET.Neuro.ChannelLevelAggregatesToOneModulation.aggregate L) = 0) :=
  ⟨by decide, fun L h => (RET.Neuro.ArborCarriesOnlyTheAspect.lipschitz_arbor_cannot_carry L h).1⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — the seven channels carry the Fano plane, forced, and it is the octonion's.**

(i) Every unordered pair of vertices is an edge of exactly one pairing, so the six edge lines are
edge data and not an assignment.
(ii) No edge line carries two pairing channels, and every vertex already shares an edge line with
every pairing channel — so the projective completion must be `{0,1,2}` and can be nothing else.
(iii) The result is a projective plane of order two: seven lines, three points each, three lines
through each point, any two points on exactly one line.
(iv) It is literally `CA0FanoIncidence.lineSets`, under the identity labelling.
(v) Read in `Im(ℍ)` the incidence is recovered exactly off the pairing line, which is linearly
independent there — the one line `ν` cannot see.
(vi) That same line is the coordinate/commutator sector, which the group independently proves can
never carry. -/
theorem seven_channels_carry_the_fano_plane :
    (∀ v w : Fin 4, v ≠ w →
      (taggedEdges.filter
        (fun e => decide ((e.2.1 = v ∧ e.2.2 = w) ∨ (e.2.1 = w ∧ e.2.2 = v)))).length = 1) ∧
    (∀ L ∈ edgeLines, (pairingChannels.filter (fun c => decide (c ∈ L))).length = 1) ∧
    tetraLines.length = 7 ∧
    (∀ L ∈ tetraLines, L.card = 3) ∧
    (∀ c : Fin 7, (tetraLines.filter (fun L => decide (c ∈ L))).length = 3) ∧
    (∀ i j : Fin 7, i ≠ j →
      (tetraLines.filter (fun L => decide (i ∈ L ∧ j ∈ L))).length = 1) ∧
    (∀ L : Finset (Fin 7), L ∈ tetraLines ↔ L ∈ lineSets) ∧
    (Collinear 0 1 2 ∧ ¬ Coplanar 0 1 2) :=
  ⟨each_edge_in_exactly_one_pairing, no_edge_line_carries_two_pairings, line_count,
   three_per_line, three_through_each_point, pair_unique, is_the_shipped_fano_incidence,
   the_pairing_line_has_no_nu_shadow⟩

/-! ## Axiom footprint -/

#print axioms families_partition
#print axioms vtx_bijective
#print axioms six_edges
#print axioms each_edge_in_exactly_one_pairing
#print axioms pairings_are_perfect_matchings
#print axioms no_edge_line_carries_two_pairings
#print axioms every_vertex_meets_every_pairing
#print axioms seventh_line_is_forced
#print axioms line_count
#print axioms three_per_line
#print axioms three_through_each_point
#print axioms pair_unique
#print axioms lines_distinct
#print axioms is_the_shipped_fano_incidence
#print axioms coplanar_iff_collinear_off_the_pairing_line
#print axioms the_pairing_line_has_no_nu_shadow
#print axioms exactly_six_lines_have_a_nu_shadow
#print axioms the_missing_line_is_the_sector_that_cannot_carry
#print axioms seven_channels_carry_the_fano_plane

end RET.Neuro.SevenChannelsCarryTheFanoPlane
