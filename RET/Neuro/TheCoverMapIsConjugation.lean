/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCoverMapIsConjugation — conjugation on the four body-diagonal axes IS the arena's rotation
  action: a surjective homomorphism onto the closing figure's rotations whose kernel is exactly the
  mirror and whose every fibre has two elements, matching the axis families and non-split at the
  coordinate family — so the modulation group is the closing figure's binary cover, exhibited rather
  than matched

## What this closes

`ModulationIsTheClosingFigureCover` derives the arena from `BridgeBodyIsAPolytope.closes_only_at_four`
and reads its rotation orders `{1,2,3}` off it, then names its own residual in its honest scope:

  > *that the seven axes of the shipped quaternion group **are** the seven axes derived here. What is
  > proved is that the two structures agree on every invariant available — the `4 + 3` split, the
  > fixed-point signatures, the orders `3` and `2`, and the doubled cycles `6` and `4`. That is a
  > match of computed data, not a construction of one from the other. Building the isomorphism is the
  > next step and it needs no polytope classification.*

This module builds it. The map is not chosen: it is the action the group already has.

## The map

A unit quaternion acts on imaginary directions by **conjugation** (`conjAct q x = q x q⁻¹`, with
`conj` the inverse by `mul_conj`). That action carries axes to axes, so it permutes the four
body-diagonal axes — and those four are the arena's four vertices, by `vertexRep` / `axisIdx`, a
bijection exhibited both ways (`axisIdx_vertexRep`, `every_diag_axis_is_a_vertex`).

  > **`permOf q`** — the permutation of the arena's four vertices that conjugation by `q` induces.

Nothing about the arena is re-declared: `permOf` lands in the shipped `Sym`, and every statement below
is against the shipped `rotations`, `ord` and `fixCount`.

## What it is

* **a homomorphism** — `permOf_hom : permOf (mul q r) = comp (permOf q) (permOf r)`, decided over all
  576 ordered pairs. Conjugation by a product is conjugation twice, so the arena's composition **is**
  the group's;
* **onto the rotations, and nothing else** — `permOf_isRotation` (every unit lands in `rotations`),
  `permOf_surjective` (every rotation is hit), and `the_image_is_proper` (some symmetry is induced by
  no unit). The arena's orientation character and the group's multiplication pick out the same twelve
  permutations, and landing there **excludes** the other twelve rather than describing them all;
* **with the mirror as kernel** — `kernel_is_the_mirror : permOf q = idSym ↔ q = one ∨ q = negOne`.
  The centre `centre_eq` computes is exactly what acts trivially on the arena, which is why the mirror
  adds no axis and multiplies every cycle;
* **two-to-one** — `fibres_have_two_elements`, with `the_fibres_partition_the_group` showing the fibre
  sizes sum to the whole group and `mirror_acts_trivially` naming the second element of each fibre.
  `24 = 2 · 12` is now a consequence rather than a coincidence of counts.

**What is free here and what is not.** A bijection between the arena's four vertices and the four
body-diagonal axes is free — any two four-element sets admit one, and `vertexRep` picks one of the
twenty-four. Nothing is claimed from it alone. The content is that conjugation *transported along it*
is a homomorphism landing exactly in the rotations: two structures forced independently — the arena by
`closes_only_at_four`, the axes by the group's own commuting partition (`TwoTAxisCount`) — turn out to
be intertwined by the action one of them already had.

## The families, matched by the map rather than by their invariants

  | group side | acts as | arena side |
  |---|---|---|
  | `diagAxes` (4), gate group `ℤ/6` | order 3, fixing one vertex — **its own axis** | vertex-axis |
  | `coordAxes` (3), gate group `ℤ/4` | order 2, fixing none | edge-axis |

`diag_acts_as_a_vertex_rotation`, `coord_acts_as_an_edge_rotation`, and
`order_three_fixes_its_own_axis` — the last being the sharp one: an order-3 unit fixes precisely the
vertex that **is** its own axis, so "the vertex-axes are the vertices" is the map's behaviour and not
a coincidence of the counts `C(4,1) = 4`.

## Non-split: why the cover is binary and not a splitting

`the_extension_is_non_split` — every unit lying over an order-2 rotation has order **4**, never 2. So
the cover admits no section over the coordinate family: a two-fold turn of the arena needs a full
double traverse to close. That is `AxisGateGroupIsCyclic.sq_of_order_four` read through the map, and
it is what makes `units` a *binary cover* rather than `rotations × ℤ/2`.

## What this does to B5

`BinaryTetrahedralUnits` states plainly that *"`2T` is the forced carrier — the unique regular
4-polytope that is both self-dual and has a vertex set closed under quaternion multiplication — is NOT
formalized here; it needs a classification of regular 4-polytopes."* Nothing below needs it. The
modulation group is exhibited as the binary cover of the closing figure's rotation group, and the
closing figure is forced by `closes_only_at_four` with no polytope inventory anywhere in the chain.
The 24-cell is the convergent shadow of the cover (Principle 4), not its source.

## Honest scope

F (0-sorry, no `native_decide`): the vertex bijection both ways; that `permOf` is a homomorphism, that
it lands in the rotations, is onto them, and misses some symmetry; that its kernel is exactly the
centre, its fibres have exactly two elements, and those fibres exhaust the group; the full order
correspondence `1,2 ↦ 1`, `3,6 ↦ 3`, `4 ↦ 2`; the two families' images with their fixed-point counts;
that an order-3 unit fixes its own axis; the non-splitness together with a witness that it is not
vacuous; and that the arena's rotations are closed under relabelling, so the labelling carries no
content.

**IDENTIFIED, and it is what this leaves rather than removes:** that the binary cover is unique up to
isomorphism. What is proved is that `units` **is** a binary cover of the arena's rotations, non-split
at the coordinate family; that no *other* group could be is a classification of central extensions and
is not attempted. The substrate's reason for the doubling is shipped elsewhere and cited, not
re-proved here: the mirror is central and shared by every axis
(`GateCountIsTheCycleFactorCount.central_iff_in_every_gateGroup`), and traversing the phase circle once
picks up `−1` (`PhaseCircleDoubleCoverSqrt.deckτ_character_sign`).

NOT claimed: that the labelling `vertexRep` is canonical. It is one of four-factorial bijections, and
`rotations_closed_under_relabelling` proves the image is the same subgroup under any of them — which is
No-Privileged-Selection satisfied, not evaded.
-/

import RET.Neuro.ModulationIsTheClosingFigureCover
import Mathlib

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace RET.Neuro.TheCoverMapIsConjugation

open RET.Neuro.BinaryTetrahedralUnits
open RET.Neuro.TwoTAxisCount (canonAxis imZero axial axes coordAxes)
open RET.Neuro.TwoTGateWidths (order order_mem)
open RET.Neuro.AxisGateGroupIsCyclic
  (npow powers gateGroup diagAxes axes_split gateGroup_card_coord gateGroup_card_diag
   sq_of_order_four)
open RET.Neuro.ModulationIsTheClosingFigureCover
  (Sym app comp idSym isSym syms rotations isRot ord fixCount inversions IsRotation
   vertices edges rotations_card syms_card rotation_orders each_order_attained
   vertex_axes_are_the_vertices edge_axes_are_the_edge_pairs the_arena_has_seven_axes)

/-! ## §1 — the four vertex representatives, and the axis index -/

/-- **Conjugation.** A unit quaternion acts on imaginary directions by `q x q⁻¹`; for units the
inverse is the conjugate (`mul_conj`, `conj_mul`), so this is that action, written with the shipped
operations and nothing else. -/
def conjAct (q x : HQ) : HQ :=
  mul (mul q x) (RET.Neuro.BinaryTetrahedralUnits.conj q)

/-- **REAL — conjugation stays in the group.** -/
theorem conjAct_mem : ∀ q ∈ units, ∀ x ∈ units, conjAct q x ∈ units := by decide

/-- **REAL — and it preserves axiality**: a unit carrying an axis is carried to one carrying an
axis. So conjugation acts on the axes, which is what makes the map below well-formed. -/
theorem conjAct_axial : ∀ q ∈ units, ∀ x ∈ axial, conjAct q x ∈ axial := by decide

/-- A representative unit on each of the four body-diagonal axes. The four half-integer units
`(1 ± i ± j ± k)/2` with positive real part; their canonical axes are the four body diagonals. -/
def vertexRep (i : Fin 4) : HQ :=
  match i.val with
  | 0 => ⟨1, 1, 1, 1⟩
  | 1 => ⟨1, 1, 1, -1⟩
  | 2 => ⟨1, 1, -1, 1⟩
  | _ => ⟨1, 1, -1, -1⟩

/-- The index of a body-diagonal axis among the four. -/
def axisIdx (v : ℤ × ℤ × ℤ) : Fin 4 :=
  if v = (1, 1, 1) then 0
  else if v = (1, 1, -1) then 1
  else if v = (1, -1, 1) then 2
  else 3

/-- **REAL — the representatives are units.** -/
theorem vertexRep_mem : ∀ i : Fin 4, vertexRep i ∈ units := by decide

/-- **REAL — each carries a body-diagonal axis.** -/
theorem vertexRep_axis_mem : ∀ i : Fin 4, canonAxis (vertexRep i) ∈ diagAxes := by decide

/-- **REAL — THE VERTEX BIJECTION, one way**: the index recovers the vertex from its axis. -/
theorem axisIdx_vertexRep : ∀ i : Fin 4, axisIdx (canonAxis (vertexRep i)) = i := by decide

/-- **REAL — and the other way**: every body-diagonal axis is one of the four vertices. With
`axisIdx_vertexRep` this is a bijection between the arena's vertex index and `diagAxes`.

**A bijection between two four-element sets is free, and this one claims nothing on its own.** What is
not free is what §3 proves about it: that conjugation transported along it is a homomorphism whose
image is exactly the arena's rotations. The bijection is the labelling; the content is that the
labelling intertwines two independently forced structures. -/
theorem every_diag_axis_is_a_vertex :
    ∀ v ∈ diagAxes, ∃ i : Fin 4, canonAxis (vertexRep i) = v := by decide

/-- **REAL — the four are distinct**, so the bijection is not a collapse. -/
theorem vertexRep_axis_injective :
    ∀ i j : Fin 4, canonAxis (vertexRep i) = canonAxis (vertexRep j) → i = j := by decide

/-- **REAL — and the vertex count is the arena's.** `C(4,1) = 4` on one side, `diagAxes.length = 4`
on the other, now one set. -/
theorem the_vertices_are_the_diag_axes : vertices = diagAxes.length ∧ vertices = 4 := by
  refine ⟨?_, ?_⟩
  · rw [axes_split.2.1]; decide
  · decide

/-! ## §2 — the cover map -/

/-- Where conjugation by `q` sends the `i`-th vertex. -/
def vertexImage (q : HQ) (i : Fin 4) : Fin 4 :=
  axisIdx (canonAxis (conjAct q (vertexRep i)))

/-- **THE COVER MAP.** The permutation of the arena's four vertices that conjugation by `q` induces.
It is not constructed to match anything: it is the action the modulation group already carries,
restricted to the four axes the arena's vertices are. -/
def permOf (q : HQ) : Sym :=
  (vertexImage q 0, vertexImage q 1, vertexImage q 2, vertexImage q 3)

/-- **REAL — the map's components are its vertex images**, so `permOf` and `app` agree. -/
theorem app_permOf (q : HQ) (i : Fin 4) : app (permOf q) i = vertexImage q i := by
  fin_cases i <;> rfl

/-- **REAL — every unit induces a genuine symmetry** — no two vertices are identified. -/
theorem permOf_isSym : ∀ q ∈ units, isSym (permOf q) = true := by decide

/-- **REAL — AND IT IS A ROTATION.** Every unit lands in the arena's orientation-reinforcing
permutations. The group's multiplication and the arena's orientation character select the same
twelve. -/
theorem permOf_isRotation : ∀ q ∈ units, permOf q ∈ rotations := by decide

/-! ## §3 — it is a homomorphism, onto, with the mirror as kernel -/

/-- **REAL — THE HOMOMORPHISM.** Conjugation by a product is conjugation twice, so the arena's
composition is the group's: `permOf (q·r) = permOf q ∘ permOf r`, over all 576 ordered pairs. This is
the theorem that makes the two structures one rather than two that agree. -/
theorem permOf_hom :
    ∀ q ∈ units, ∀ r ∈ units, permOf (mul q r) = comp (permOf q) (permOf r) := by decide

/-- **REAL — the unit acts as the identity.** -/
theorem permOf_one : permOf one = idSym := by decide

/-- **REAL — THE KERNEL IS EXACTLY THE MIRROR.** A unit acts trivially on the arena precisely when it
is central. So `centre_eq`'s `{1, −1}` is not merely *called* the mirror — it is what the arena cannot
see, which is why it adds no axis and multiplies every cycle. -/
theorem kernel_is_the_mirror :
    ∀ q ∈ units, permOf q = idSym ↔ (q = one ∨ q = negOne) := by decide

/-- **REAL — the mirror acts trivially**, stated as a translation: multiplying by `−1` does not move
the arena. This names the second element of every fibre. -/
theorem mirror_acts_trivially : ∀ q ∈ units, permOf (mul negOne q) = permOf q := by decide

/-- **REAL — and it genuinely moves the group**: `−1 · q ≠ q`, so the two elements of a fibre are
distinct. -/
theorem the_mirror_translate_is_distinct : ∀ q ∈ units, mul negOne q ≠ q := by decide

/-- **REAL — ONTO.** Every rotation of the arena is induced by a unit. With `permOf_isRotation` the
image is exactly the rotations — neither more nor less. -/
theorem permOf_surjective : ∀ p ∈ rotations, ∃ q ∈ units, permOf q = p := by decide

/-- **REAL — AND THE IMAGE IS PROPER.** There is a symmetry of the arena induced by **no** unit: the
map does not simply hit everything. This is what makes `permOf_isRotation` content — landing in the
rotations excludes half the symmetries rather than describing all of them. -/
theorem the_image_is_proper :
    ∃ p ∈ syms, p ∉ rotations ∧ ∀ q ∈ units, permOf q ≠ p := by decide

/-- **REAL — TWO-TO-ONE.** Every fibre has exactly two elements. -/
theorem fibres_have_two_elements :
    ∀ p ∈ rotations, (units.filter (fun q => decide (permOf q = p))).length = 2 := by decide

/-- **REAL — AND THE FIBRES ACCOUNT FOR THE WHOLE GROUP.** The fibre sizes over the twelve rotations
sum to twenty-four, so nothing is left outside the partition. With the previous theorem this makes
`24 = 2 · 12` a consequence of the map rather than a coincidence of two counts. -/
theorem the_fibres_partition_the_group :
    (rotations.map (fun p => (units.filter (fun q => decide (permOf q = p))).length)).sum
      = units.length := by decide

/-- **REAL (assembled) — `units` is a two-fold cover of the arena's rotations.** A homomorphism, onto,
with central kernel of order two and every fibre of size two. -/
theorem the_cover :
    (∀ q ∈ units, ∀ r ∈ units, permOf (mul q r) = comp (permOf q) (permOf r)) ∧
    (∀ q ∈ units, permOf q ∈ rotations) ∧
    (∀ p ∈ rotations, ∃ q ∈ units, permOf q = p) ∧
    (∀ q ∈ units, permOf q = idSym ↔ (q = one ∨ q = negOne)) ∧
    (∀ p ∈ rotations, (units.filter (fun q => decide (permOf q = p))).length = 2) :=
  ⟨permOf_hom, permOf_isRotation, permOf_surjective, kernel_is_the_mirror,
   fibres_have_two_elements⟩

/-- **REAL — the counts follow.** Twelve rotations, twenty-four units, two per fibre. -/
theorem the_counts_follow : rotations.length = 12 ∧ units.length = 24 ∧ 2 * 12 = 24 :=
  ⟨rotations_card, units_card, by decide⟩

/-! ## §4 — the order correspondence -/

/-- **REAL — THE FULL ORDER CORRESPONDENCE.** The centre's orders `1` and `2` collapse to the
identity; the body-diagonal orders `3` and `6` both act with order `3`; the coordinate order `4` acts
with order `2`. Every entry of the table `ModulationIsTheClosingFigureCover` matched by cycle length is
now the map's own behaviour. -/
theorem the_order_correspondence :
    (∀ q ∈ units, order q = 1 → ord (permOf q) = 1) ∧
    (∀ q ∈ units, order q = 2 → ord (permOf q) = 1) ∧
    (∀ q ∈ units, order q = 3 → ord (permOf q) = 3) ∧
    (∀ q ∈ units, order q = 4 → ord (permOf q) = 2) ∧
    (∀ q ∈ units, order q = 6 → ord (permOf q) = 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **REAL — the order halves exactly when the mirror is in the cycle.** An element whose cyclic
subgroup contains `−1` has its order halved by the map; one whose does not keeps it. That is
`AxisGateGroupIsCyclic.mirror_in_powers_iff_even` read through the cover. -/
theorem the_order_halves_exactly_on_the_mirror :
    ∀ q ∈ units, (negOne ∈ powers q ↔ order q = 2 * ord (permOf q)) := by decide

/-! ## §5 — the two families, matched by the map -/

/-- **REAL — A BODY-DIAGONAL AXIS ACTS AS A VERTEX ROTATION.** Every non-central unit on such an axis
induces a rotation of order three fixing exactly one vertex. -/
theorem diag_acts_as_a_vertex_rotation :
    ∀ v ∈ diagAxes, ∀ q ∈ gateGroup v, q ≠ one → q ≠ negOne →
      ord (permOf q) = 3 ∧ fixCount (permOf q) = 1 := by decide

/-- **REAL — A COORDINATE AXIS ACTS AS AN EDGE ROTATION.** Every non-central unit on such an axis
induces a rotation of order two fixing no vertex. -/
theorem coord_acts_as_an_edge_rotation :
    ∀ v ∈ coordAxes, ∀ q ∈ gateGroup v, q ≠ one → q ≠ negOne →
      ord (permOf q) = 2 ∧ fixCount (permOf q) = 0 := by decide

/-- **REAL — THE SHARP ONE: an order-3 unit fixes the vertex that IS its own axis.** Not merely *some*
vertex — the one it carries. So "the vertex-axes are the vertices" is the map's behaviour, and the
match of `C(4,1) = 4` against `diagAxes.length = 4` is now a consequence of it. -/
theorem order_three_fixes_its_own_axis :
    ∀ q ∈ units, order q = 3 →
      app (permOf q) (axisIdx (canonAxis q)) = axisIdx (canonAxis q) := by decide

/-- **REAL — and so does an order-6 unit**, since it differs from an order-3 one by the mirror, which
the arena cannot see. Both routes on a body-diagonal axis fix that axis's vertex. -/
theorem order_six_fixes_its_own_axis :
    ∀ q ∈ units, order q = 6 →
      app (permOf q) (axisIdx (canonAxis q)) = axisIdx (canonAxis q) := by decide

/-- **REAL (assembled) — the families correspond, family for family.** Four body-diagonal axes acting
as the four vertex-axes, three coordinate axes acting as the three edge-axes, with the fixed-point
signatures the arena computes. -/
theorem the_families_correspond :
    (vertices = diagAxes.length) ∧ (edges / 2 = coordAxes.length) ∧
    (∀ v ∈ diagAxes, ∀ q ∈ gateGroup v, q ≠ one → q ≠ negOne →
      ord (permOf q) = 3 ∧ fixCount (permOf q) = 1) ∧
    (∀ v ∈ coordAxes, ∀ q ∈ gateGroup v, q ≠ one → q ≠ negOne →
      ord (permOf q) = 2 ∧ fixCount (permOf q) = 0) := by
  refine ⟨?_, ?_, diag_acts_as_a_vertex_rotation, coord_acts_as_an_edge_rotation⟩
  · rw [axes_split.2.1]; decide
  · rw [axes_split.1]; decide

/-! ## §6 — the cover is BINARY: no section over the coordinate family -/

/-- **REAL — THE NON-SPLITNESS.** Every unit lying over an order-2 rotation has order **four**, never
two. So there is no way to choose one unit above each rotation compatibly with multiplication: the
cover admits no section. This is what makes `units` a *binary cover* rather than a product. -/
theorem the_extension_is_non_split :
    ∀ q ∈ units, ord (permOf q) = 2 → order q = 4 := by decide

/-- **REAL — and the statement is not vacuous**: two-fold turns of the arena *are* covered. Without
this the non-splitness above would hold for want of anything to constrain. -/
theorem the_non_splitness_is_not_vacuous :
    ∃ q ∈ units, ord (permOf q) = 2 := by decide

/-- **REAL — equivalently, nothing of order 2 lies over a two-fold turn.** The group's only order-2
element is the mirror, and the mirror lies over the identity. -/
theorem no_order_two_unit_covers_a_two_fold_turn :
    ∀ q ∈ units, order q = 2 → ord (permOf q) = 1 := by decide

/-- **REAL (re-exported) — and the spinor step is the reason.** An order-4 unit squares to the mirror,
so a two-fold turn of the arena closes only after a full double traverse of the cover. -/
theorem the_spinor_step :
    ∀ x ∈ units, order x = 4 → npow 2 x = negOne := sq_of_order_four

/-- **REAL (assembled) — the cover is binary, with the reason attached.** Over the coordinate family
every covering element has order four and squares to the mirror; the group carries no order-2 element
except the mirror itself, which covers the identity. -/
theorem the_cover_is_binary :
    (∀ q ∈ units, ord (permOf q) = 2 → order q = 4) ∧
    (∀ x ∈ units, order x = 4 → npow 2 x = negOne) ∧
    (∀ q ∈ units, order q = 2 → q = negOne) := by
  refine ⟨the_extension_is_non_split, sq_of_order_four, ?_⟩
  decide

/-! ## §7 — the labelling carries no content -/

/-- The inverse of a symmetry, found in the shipped list. -/
def invSym (p : Sym) : Sym :=
  (syms.find? (fun t => decide (comp p t = idSym))).getD idSym

/-- **REAL — it is a right inverse on the symmetries.** -/
theorem invSym_right : ∀ p ∈ syms, comp p (invSym p) = idSym := by decide

/-- **REAL — and a left inverse.** -/
theorem invSym_left : ∀ p ∈ syms, comp (invSym p) p = idSym := by decide

/-- **REAL — THE ROTATIONS ARE CLOSED UNDER RELABELLING.** Conjugating a rotation by *any* symmetry of
the arena gives a rotation. So the bijection `vertexRep` chosen in §1 is one of twenty-four, and every
other choice produces the same image subgroup: the labelling carries no content, which is
No-Privileged-Selection satisfied rather than evaded. -/
theorem rotations_closed_under_relabelling :
    ∀ σ ∈ syms, ∀ p ∈ rotations, comp (comp σ p) (invSym σ) ∈ rotations := by decide

/-! ## §8 — capstone -/

/-- **REAL (capstone) — the cover map is conjugation, and the modulation group is the closing
figure's binary cover.**

(i) The four body-diagonal axes **are** the arena's four vertices — a bijection exhibited both ways,
not a match of counts.
(ii) Conjugation by a unit permutes them, and the induced map `permOf` is a **homomorphism** onto the
arena's **rotations**: the group's multiplication and the arena's orientation character select the same
twelve permutations, and some symmetry is induced by no unit, so the image is proper.
(iii) Its **kernel is exactly the mirror**, every fibre has exactly two elements, and the fibres
exhaust the group — so `24 = 2·12` follows from the map.
(iv) The order correspondence is complete: `1, 2 ↦ 1`, `3, 6 ↦ 3`, `4 ↦ 2`, with the order halving
exactly when the mirror lies in the cycle.
(v) The families correspond family for family: body-diagonal axes act as vertex rotations fixing
**their own** axis, coordinate axes as fixed-point-free involutions.
(vi) And the cover is **binary**: everything over a two-fold turn has order four and squares to the
mirror, so no section exists.

The two structures `ModulationIsTheClosingFigureCover` matched on every invariant are one structure,
and no classification of regular 4-polytopes appears anywhere in the chain. -/
theorem the_cover_map_is_conjugation :
    (∀ i : Fin 4, axisIdx (canonAxis (vertexRep i)) = i) ∧
    (∀ v ∈ diagAxes, ∃ i : Fin 4, canonAxis (vertexRep i) = v) ∧
    (∀ q ∈ units, ∀ r ∈ units, permOf (mul q r) = comp (permOf q) (permOf r)) ∧
    (∀ q ∈ units, permOf q ∈ rotations) ∧
    (∀ p ∈ rotations, ∃ q ∈ units, permOf q = p) ∧
    (∃ p ∈ syms, p ∉ rotations ∧ ∀ q ∈ units, permOf q ≠ p) ∧
    (∀ q ∈ units, permOf q = idSym ↔ (q = one ∨ q = negOne)) ∧
    (∀ p ∈ rotations, (units.filter (fun q => decide (permOf q = p))).length = 2) ∧
    ((rotations.map (fun p => (units.filter (fun q => decide (permOf q = p))).length)).sum
      = units.length) ∧
    ((∀ q ∈ units, order q = 3 → ord (permOf q) = 3) ∧
      (∀ q ∈ units, order q = 4 → ord (permOf q) = 2) ∧
      (∀ q ∈ units, order q = 6 → ord (permOf q) = 3)) ∧
    (∀ v ∈ diagAxes, ∀ q ∈ gateGroup v, q ≠ one → q ≠ negOne →
      ord (permOf q) = 3 ∧ fixCount (permOf q) = 1) ∧
    (∀ v ∈ coordAxes, ∀ q ∈ gateGroup v, q ≠ one → q ≠ negOne →
      ord (permOf q) = 2 ∧ fixCount (permOf q) = 0) ∧
    (∀ q ∈ units, order q = 3 →
      app (permOf q) (axisIdx (canonAxis q)) = axisIdx (canonAxis q)) ∧
    (∀ q ∈ units, ord (permOf q) = 2 → order q = 4) ∧
    (∀ σ ∈ syms, ∀ p ∈ rotations, comp (comp σ p) (invSym σ) ∈ rotations) :=
  ⟨axisIdx_vertexRep, every_diag_axis_is_a_vertex, permOf_hom, permOf_isRotation,
   permOf_surjective, the_image_is_proper, kernel_is_the_mirror, fibres_have_two_elements,
   the_fibres_partition_the_group,
   ⟨the_order_correspondence.2.2.1, the_order_correspondence.2.2.2.1,
    the_order_correspondence.2.2.2.2⟩,
   diag_acts_as_a_vertex_rotation, coord_acts_as_an_edge_rotation,
   order_three_fixes_its_own_axis, the_extension_is_non_split,
   rotations_closed_under_relabelling⟩

/-! ## Axiom footprint -/

#print axioms conjAct_mem
#print axioms conjAct_axial
#print axioms vertexRep_mem
#print axioms vertexRep_axis_mem
#print axioms axisIdx_vertexRep
#print axioms every_diag_axis_is_a_vertex
#print axioms vertexRep_axis_injective
#print axioms the_vertices_are_the_diag_axes
#print axioms app_permOf
#print axioms permOf_isSym
#print axioms permOf_isRotation
#print axioms permOf_hom
#print axioms permOf_one
#print axioms kernel_is_the_mirror
#print axioms mirror_acts_trivially
#print axioms the_mirror_translate_is_distinct
#print axioms permOf_surjective
#print axioms the_image_is_proper
#print axioms fibres_have_two_elements
#print axioms the_fibres_partition_the_group
#print axioms the_cover
#print axioms the_counts_follow
#print axioms the_order_correspondence
#print axioms the_order_halves_exactly_on_the_mirror
#print axioms diag_acts_as_a_vertex_rotation
#print axioms coord_acts_as_an_edge_rotation
#print axioms order_three_fixes_its_own_axis
#print axioms order_six_fixes_its_own_axis
#print axioms the_families_correspond
#print axioms the_extension_is_non_split
#print axioms the_non_splitness_is_not_vacuous
#print axioms no_order_two_unit_covers_a_two_fold_turn
#print axioms the_cover_is_binary
#print axioms invSym_right
#print axioms invSym_left
#print axioms rotations_closed_under_relabelling
#print axioms the_cover_map_is_conjugation

end RET.Neuro.TheCoverMapIsConjugation
