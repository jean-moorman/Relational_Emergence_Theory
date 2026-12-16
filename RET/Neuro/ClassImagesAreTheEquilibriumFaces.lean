/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.ClassImagesAreTheEquilibriumFaces — the repertoire's imaginary part maps `2T` onto the
  fourteen face directions of the equilibrium configuration, with the order-4 class bijecting onto
  the six that flex and the order-3 and order-6 classes onto the eight that are rigid

`JitterbugHalfSystolePassage.cubocta` carries `14` faces splitting as `8 + 6`
(`cubocta_face_split`), and the flex adds one edge per square (`flex_edges`) so that the six squares
are what moves and the eight triangles are what does not. Which six, and which eight, has been read
off nothing: the equilibrium configuration and the constructed group `2T` have stood side by side in
this tree with no map between them.

**The map is the imaginary part, and it lands on face directions — one level, not three.**

  > `imPart ⟨a,b,c,d⟩ = (b, c, d)`

A face of the equilibrium configuration is determined by the direction of its centre. Taken over the
twenty-two non-central units this map has exactly fourteen values (`faceDirs_card`), splitting as

  * `squareDirs` — six, one nonzero coordinate each: the coordinate directions
    (`squareDirs_card`, `squareDirs_are_coordinate`);
  * `triangleDirs` — eight, all coordinates nonzero: the body-diagonal directions
    (`triangleDirs_card`, `triangleDirs_are_diagonal`),

and the two lists are disjoint (`dirs_disjoint`) and exhaust (`faceDirs_split`). Fourteen is the
equilibrium configuration's face count and `6 + 8` is its face split, both re-exported from the
geometric arc (`carrier_matches_the_equilibrium_body`).

## The level-mixing, resolved

The reading this replaces mixed levels: it read faces and edges at `2T` and vertices at `A₄`, and it
is stated in no theorem anywhere. Two objections had to be answered rather than noted, and both are
theorems here.

**First — `±q` induce the same rotation, so six elements are not six of anything on the rotation
side.** They are not being counted on the rotation side. `imPart` is a map on *elements* and it is
anti-equivariant under the mirror (`imPart_mirror` : `imPart (mul negOne x) = −imPart x`), so it
separates `q` from `−q` precisely where the rotation does not. The six is a count of directions, and
directions are what a face centre is.

**Second — the fibres are not all singletons, and pretending they were would be the error.**
`imPart` is injective on the order-4 class (`imPart_injective_on_fourFold`) but the order-3 and
order-6 classes have the *same* eight-element image (`order3_and_order6_share_their_image`) — the
mirrored cube. So the map is `22 ↦ 14` with computed fibres (`fibre_sizes`), not a bijection, and
the theorem says so rather than rounding it to one.

Everything above is at the single level of directions. No vertex set, no edge set, and no quotient
by the centre is used anywhere in any statement.

## The seven channels are the seven antipodal face pairs

`TwoTAxisCount` splits the seven axes as `3 + 4` (`axis_split`). The fourteen directions are closed
under negation (`faceDirs_neg_closed`), each axis carries exactly two of them
(`each_axis_carries_two`), and the canonical representatives of the fourteen are exactly the seven
axes (`dirs_over_axes`) — so `14 = 2 · 7` is a pairing and not an arithmetic coincidence. The three
coordinate axes carry the six square directions and the four body-diagonal axes carry the eight
triangle directions (`coordAxes_carry_squares`, `diagAxes_carry_triangles`).

## What this makes available

The faces that flex are exactly the image of the order-4 class and the faces that are rigid are
exactly the image of the order-3 and order-6 classes (`flexing_faces_are_the_fourFold_image`). The
order-4 class is the one the mirror involution fixes and the one whose elements square to the mirror
(`PairedSpiralTension.sq_negOne_iff_order_four`), so the class that moves under the flex is the
mediator class, and the classes that do not are the ones that carry an aspect
(`ArborCarriesOnlyTheAspect.threeFold_aspect_ne_zero`).

## Honest scope

F (0-sorry, no `native_decide`): every statement above, `decide` over the constructed group and its
computed image, or re-exported from the geometric arc.

NOT claimed anywhere: that the twenty-four elements correspond to the twenty-four edges. The counts
agree and no map is exhibited here, so no theorem asserts it. The names "square" and "triangle"
abbreviate "the direction of a quadrilateral face" and "the direction of a triangular face" of the
configuration whose counts the arc computes; the content is the coordinate shape, which is what the
theorems state (`squareDirs_are_coordinate`, `triangleDirs_are_diagonal`).

No domain term occurs in any statement.
-/

import RET.Neuro.ArborCarriesOnlyTheAspect
import RET.Neuro.PairedSpiralTension
import RET.Convergence.JitterbugHalfSystolePassage
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.ClassImagesAreTheEquilibriumFaces

open RET.Neuro.BinaryTetrahedralUnits
open RET.Neuro.TwoTGateWidths (order)
open RET.Neuro.TwoTAxisCount (canonAxis axes coordAxes axial axial_card axis_count axis_split)
open RET.Neuro.ChannelLevelAggregatesToOneModulation (threeFold fourFold)

/-! ## §1 — the map: the imaginary part, read as a direction -/

/-- The **imaginary part** of a unit, in the doubled coordinates the group is built in. A face of
the equilibrium configuration is determined by the direction of its centre, and this is that
direction. -/
def imPart (x : HQ) : ℤ × ℤ × ℤ := (x.b, x.c, x.d)

/-- The order-6 sector. `threeFold` and `fourFold` are shipped; this is the third non-central
class-union. -/
def sixFold : List HQ := units.filter (fun x => decide (order x = 6))

theorem sixFold_card : sixFold.length = 8 := by decide

theorem threeFold_card : threeFold.length = 8 := by decide

theorem fourFold_card : fourFold.length = 6 := by decide

/-- **F — the three non-central classes exhaust the twenty-two axial units.** -/
theorem axial_split : fourFold.length + threeFold.length + sixFold.length = axial.length := by
  decide

/-! ## §2 — the fourteen directions -/

/-- The directions carried by the non-central units. -/
def faceDirs : List (ℤ × ℤ × ℤ) := (axial.map imPart).dedup

/-- The directions carried by the order-4 class. -/
def squareDirs : List (ℤ × ℤ × ℤ) := (fourFold.map imPart).dedup

/-- The directions carried by the order-3 class. -/
def triangleDirs : List (ℤ × ℤ × ℤ) := (threeFold.map imPart).dedup

/-- **F — there are exactly fourteen directions.** -/
theorem faceDirs_card : faceDirs.length = 14 := by decide

/-- **F — six of them come from the order-4 class.** -/
theorem squareDirs_card : squareDirs.length = 6 := by decide

/-- **F — and eight from the order-3 class.** -/
theorem triangleDirs_card : triangleDirs.length = 8 := by decide

/-- **F — the two families are disjoint.** -/
theorem dirs_disjoint : ∀ v ∈ squareDirs, v ∉ triangleDirs := by decide

/-- **F — and together they are all fourteen.** Membership both ways, so the split is exhaustive
and not merely additive on the counts. -/
theorem faceDirs_split :
    (∀ v ∈ squareDirs, v ∈ faceDirs) ∧
    (∀ v ∈ triangleDirs, v ∈ faceDirs) ∧
    (∀ v ∈ faceDirs, v ∈ squareDirs ∨ v ∈ triangleDirs) := by decide

/-- **F — the six have exactly one nonzero coordinate**: they are the coordinate directions. -/
theorem squareDirs_are_coordinate :
    ∀ v ∈ squareDirs,
      (v.1 ≠ 0 ∧ v.2.1 = 0 ∧ v.2.2 = 0) ∨
      (v.1 = 0 ∧ v.2.1 ≠ 0 ∧ v.2.2 = 0) ∨
      (v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2 ≠ 0) := by decide

/-- **F — the eight have every coordinate nonzero**: they are the body-diagonal directions. -/
theorem triangleDirs_are_diagonal :
    ∀ v ∈ triangleDirs, v.1 ≠ 0 ∧ v.2.1 ≠ 0 ∧ v.2.2 ≠ 0 := by decide

/-! ## §3 — the level-mixing objections, answered -/

/-- **F — the map is anti-equivariant under the mirror.** `imPart (−q) = −imPart q`, so `q` and
`−q` receive *different* directions. The map is on elements, and the objection that `±q` induce the
same rotation does not reach it: nothing here is counted on the rotation side. -/
theorem imPart_mirror : ∀ x ∈ units, imPart (mul negOne x) = (-(imPart x).1, -(imPart x).2.1, -(imPart x).2.2) := by
  decide

/-- **F — the map is injective on the order-4 class.** Six elements, six directions, distinct. -/
theorem imPart_injective_on_fourFold :
    ∀ x ∈ fourFold, ∀ y ∈ fourFold, imPart x = imPart y → x = y := by decide

/-- **F — the map is NOT injective on the units.** The order-3 and order-6 classes carry the *same*
eight directions — the mirrored cube. Stating this is what keeps `22 ↦ 14` from being rounded to a
bijection. -/
theorem order3_and_order6_share_their_image :
    (∀ v ∈ triangleDirs, v ∈ (sixFold.map imPart).dedup) ∧
    (∀ v ∈ (sixFold.map imPart).dedup, v ∈ triangleDirs) := by decide

/-- **F — so the map is genuinely two-to-one on the diagonal directions and one-to-one on the
coordinate ones.** The fibre over a square direction is a single unit; the fibre over a triangle
direction is a pair, one of each of the two odd-order classes. -/
theorem fibre_sizes :
    (∀ v ∈ squareDirs, (axial.filter (fun x => decide (imPart x = v))).length = 1) ∧
    (∀ v ∈ triangleDirs, (axial.filter (fun x => decide (imPart x = v))).length = 2) := by decide

/-- **F — and the two units over a triangle direction are one order-3 and one order-6.** -/
theorem diagonal_fibre_is_one_of_each :
    ∀ v ∈ triangleDirs,
      (threeFold.filter (fun x => decide (imPart x = v))).length = 1 ∧
      (sixFold.filter (fun x => decide (imPart x = v))).length = 1 := by decide

/-- **F — the centre carries no direction**, so the fourteen come from the twenty-two and the
count `24 = 2 + 22` is not being smuggled into the fourteen. -/
theorem centre_has_no_direction : imPart one = (0, 0, 0) ∧ imPart negOne = (0, 0, 0) := by decide

/-- **F — and no axial unit carries the zero direction.** -/
theorem faceDirs_nonzero : ∀ v ∈ faceDirs, v ≠ (0, 0, 0) := by decide

/-! ## §4 — the seven axes are the seven antipodal pairs of directions -/

/-- The sign convention of `TwoTAxisCount.canonAxis`, applied to a direction rather than to a unit.
-/
def canonOf (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  if 0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2.1) ∨ (v.1 = 0 ∧ v.2.1 = 0 ∧ 0 < v.2.2)
  then v else (-v.1, -v.2.1, -v.2.2)

/-- **F — it agrees with the shipped convention on every axial unit**, so nothing new is being
introduced: `canonOf` is `canonAxis` read through `imPart`. -/
theorem canonOf_agrees : ∀ x ∈ axial, canonOf (imPart x) = canonAxis x := by decide

/-- **F — the fourteen directions are closed under negation.** -/
theorem faceDirs_neg_closed :
    ∀ v ∈ faceDirs, ((-v.1, -v.2.1, -v.2.2) : ℤ × ℤ × ℤ) ∈ faceDirs := by decide

/-- **F — the canonical representatives of the fourteen are exactly the seven axes.** -/
theorem dirs_over_axes :
    (∀ v ∈ faceDirs, canonOf v ∈ axes) ∧ (∀ w ∈ axes, ∃ v ∈ faceDirs, canonOf v = w) := by decide

/-- **F — and each axis carries exactly two directions.** So `14 = 2 · 7` is a pairing: the seven
channels are the seven antipodal pairs of faces. -/
theorem each_axis_carries_two :
    ∀ w ∈ axes, (faceDirs.filter (fun v => decide (canonOf v = w))).length = 2 := by decide

/-- **F — the three coordinate axes carry exactly the six square directions.** -/
theorem coordAxes_carry_squares :
    ∀ v ∈ faceDirs, (canonOf v ∈ coordAxes ↔ v ∈ squareDirs) := by decide

/-- **F — and the four body-diagonal axes carry exactly the eight triangle directions.** -/
theorem diagAxes_carry_triangles :
    ∀ v ∈ faceDirs, (canonOf v ∉ coordAxes ↔ v ∈ triangleDirs) := by decide

/-! ## §5 — the carrier: this is the equilibrium configuration's face structure -/

open RET.Convergence.JitterbugHalfSystolePassage (cubocta icosa cubocta_face_split flex_edges
  flex_faces flex_vertices)

/-- **F — the counts are the equilibrium configuration's.** Fourteen faces, splitting `8 + 6`: the
face count and the face split are the arc's, and the fourteen directions and their `8 + 6` split are
the group's. -/
theorem carrier_matches_the_equilibrium_body :
    cubocta.F = 14 ∧ cubocta.F = 8 + 6 ∧
    faceDirs.length = 14 ∧ triangleDirs.length + squareDirs.length = 8 + 6 := by
  refine ⟨by decide, cubocta_face_split, faceDirs_card, by decide⟩

/-- **F — the flexing faces are exactly the image of the order-4 class.** The flex adds one edge
per square (`flex_edges`, `24 + 6 = 30`), so the six that move are the squares; the six square
directions are exactly the directions of the order-4 class, by `squareDirs`' definition and
`coordAxes_carry_squares`. The eight that do not move are the directions of the order-3 and order-6
classes, which share them. -/
theorem flexing_faces_are_the_fourFold_image :
    icosa.E = cubocta.E + 6 ∧ squareDirs.length = 6 ∧
    (∀ x ∈ fourFold, imPart x ∈ squareDirs) ∧
    (∀ x ∈ threeFold, imPart x ∈ triangleDirs) ∧
    (∀ x ∈ sixFold, imPart x ∈ triangleDirs) := by
  refine ⟨flex_edges, squareDirs_card, ?_, ?_, ?_⟩ <;> decide

/-- **F — and the class that moves is the mediator class.** The order-4 class is exactly the class
whose elements square to the mirror, re-exported from `PairedSpiralTension`; so the faces the flex
acts on are the directions of the quarter-turns, and the rigid faces are the directions of the
elements that carry a non-zero aspect. -/
theorem the_moving_class_is_the_mediator :
    (∀ x ∈ units, (mul x x = negOne ↔ order x = 4)) ∧
    (∀ x ∈ threeFold, RET.Neuro.ArborCarriesOnlyTheAspect.aspect x ≠ 0) ∧
    (∀ x ∈ fourFold, RET.Neuro.ArborCarriesOnlyTheAspect.aspect x = 0) :=
  ⟨RET.Neuro.PairedSpiralTension.sq_negOne_iff_order_four,
   RET.Neuro.ArborCarriesOnlyTheAspect.threeFold_aspect_ne_zero,
   RET.Neuro.ArborCarriesOnlyTheAspect.fourFold_aspect_zero⟩

/-! ## §6 — false variants, refuted -/

/-- **F — the split is not `7 + 7`.** -/
theorem refutes_even_split : squareDirs.length ≠ triangleDirs.length := by decide

/-- **F — the order-4 class does not carry a diagonal direction**, so the assignment of the six to
the coordinate directions could have come out otherwise and did not. -/
theorem refutes_fourFold_diagonal : ∀ x ∈ fourFold, imPart x ∉ triangleDirs := by decide

/-- **F — nor do the odd-order classes carry a coordinate direction.** -/
theorem refutes_odd_coordinate :
    (∀ x ∈ threeFold, imPart x ∉ squareDirs) ∧ (∀ x ∈ sixFold, imPart x ∉ squareDirs) := by decide

/-- **F — the image is not all of the twenty-two**, so `faceDirs_card` is a genuine collapse and
not a relabelling of the axial units. -/
theorem refutes_image_is_axial : faceDirs.length ≠ axial.length := by decide

/-- **F — and the map does not identify `q` with `−q`.** Exhibited on the mediator class, where the
identification would have halved the six to three. -/
theorem refutes_mirror_identification : ∃ x ∈ units, imPart (mul negOne x) ≠ imPart x := by decide

/-! ## §7 — capstone -/

/-- **F (capstone) — the repertoire's directions are the equilibrium configuration's faces.**

(i) `imPart` carries the twenty-two axial units onto exactly fourteen directions, six with one
nonzero coordinate and eight with all three, disjoint and exhaustive.
(ii) Fourteen is the equilibrium configuration's face count and `6 + 8` is its face split.
(iii) The map is anti-equivariant under the mirror, injective on the order-4 class, and two-to-one
on the diagonal directions with one order-3 and one order-6 unit over each — so the fibres are
computed, not assumed, and the `±q` objection does not apply.
(iv) The fourteen are closed under negation, each of the seven axes carries exactly two, and the
canonical representatives of the fourteen are exactly the seven axes: the seven channels are the
seven antipodal face pairs.
(v) The three coordinate axes carry exactly the six square directions and the four body-diagonal
axes exactly the eight triangle directions.
(vi) The faces the flex moves are the image of the order-4 class — the class whose elements square
to the mirror — and the rigid faces are the image of the classes that carry an aspect. -/
theorem class_images_are_the_equilibrium_faces :
    faceDirs.length = 14 ∧
    squareDirs.length = 6 ∧
    triangleDirs.length = 8 ∧
    (∀ v ∈ squareDirs, v ∉ triangleDirs) ∧
    (∀ v ∈ faceDirs, v ∈ squareDirs ∨ v ∈ triangleDirs) ∧
    cubocta.F = 8 + 6 ∧
    (∀ x ∈ fourFold, ∀ y ∈ fourFold, imPart x = imPart y → x = y) ∧
    ((∀ v ∈ triangleDirs, v ∈ (sixFold.map imPart).dedup) ∧
      (∀ v ∈ (sixFold.map imPart).dedup, v ∈ triangleDirs)) ∧
    (∀ x ∈ axial, canonOf (imPart x) = canonAxis x) ∧
    axes.length = 7 ∧
    (∀ w ∈ axes, (faceDirs.filter (fun v => decide (canonOf v = w))).length = 2) ∧
    (∀ v ∈ faceDirs, (canonOf v ∈ coordAxes ↔ v ∈ squareDirs)) ∧
    icosa.E = cubocta.E + 6 :=
  ⟨faceDirs_card, squareDirs_card, triangleDirs_card, dirs_disjoint, faceDirs_split.2.2,
   cubocta_face_split, imPart_injective_on_fourFold, order3_and_order6_share_their_image,
   canonOf_agrees, axis_count, each_axis_carries_two, coordAxes_carry_squares, flex_edges⟩

/-! ## Axiom footprint -/

#print axioms sixFold_card
#print axioms axial_split
#print axioms faceDirs_card
#print axioms squareDirs_card
#print axioms triangleDirs_card
#print axioms dirs_disjoint
#print axioms faceDirs_split
#print axioms squareDirs_are_coordinate
#print axioms triangleDirs_are_diagonal
#print axioms imPart_mirror
#print axioms imPart_injective_on_fourFold
#print axioms order3_and_order6_share_their_image
#print axioms fibre_sizes
#print axioms diagonal_fibre_is_one_of_each
#print axioms centre_has_no_direction
#print axioms faceDirs_nonzero
#print axioms canonOf_agrees
#print axioms faceDirs_neg_closed
#print axioms dirs_over_axes
#print axioms each_axis_carries_two
#print axioms coordAxes_carry_squares
#print axioms diagAxes_carry_triangles
#print axioms carrier_matches_the_equilibrium_body
#print axioms flexing_faces_are_the_fourFold_image
#print axioms the_moving_class_is_the_mediator
#print axioms refutes_even_split
#print axioms refutes_fourFold_diagonal
#print axioms refutes_odd_coordinate
#print axioms refutes_image_is_axial
#print axioms refutes_mirror_identification
#print axioms class_images_are_the_equilibrium_faces

end RET.Neuro.ClassImagesAreTheEquilibriumFaces
