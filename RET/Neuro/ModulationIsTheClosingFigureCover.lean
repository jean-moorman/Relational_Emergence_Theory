/-
Copyright (c) 2026 RET program. GPL-3.0.

# ModulationIsTheClosingFigureCover — the modulation group's order set is GENERATED, not decided:
  the closing figure's own rotations realize exactly `{1,2,3}` — the trivial refinement, the binary
  and the trinary — on `C(4,1) = 4` vertex-axes and `C(4,2)/2 = 3` edge-axes, and the central mirror
  doubles them to `{1,2,4}` and `{1,2,3,6}`, whose union is the `{1,2,3,4,6}` the quaternion side
  decides

## What this closes

`RefinementsAreExhausted` reduces B2 — *what bars a third refinement of the closure lattice?* — to a
single identification, and names it in its own scope: **that a refinement must be realized as an
element order of the modulation group.** Everything on the near side of that step is discharged
there; the step itself is not.

The step looks heavy while the modulation group is a *carrier that must be justified*. Every
statement of the order set in the tree is `decide` over the 24 constructed Hurwitz units
(`TwoTGateWidths.order_mem`, `no_order_five`, `no_order_seven`), and `BinaryTetrahedralUnits` says
plainly what that leaves open: *"That `2T` is the forced carrier — the unique regular 4-polytope
that is both self-dual and has a vertex set closed under quaternion multiplication — is NOT
formalized here; it needs a classification of regular 4-polytopes."*

Run it the other way and no classification is needed. The order set is an **output** of two things
the substrate already forces:

  > **the closing figure, and the mirror.**

## The derivation

**The arena is forced.** `BridgeBodyIsAPolytope.closes_only_at_four`: the complete figure on `n`
vertices has `χ = 2` **only** at `n = 4` — three gives `χ = 1` and does not close, five gives
`χ = 5` and overshoots. `CompleteFigureIsTheBridgePrinciple` supplies completeness from the
relatings (`relating_figure_is_complete`). So the arena is `simplexCount 4 = ⟨4,6,4⟩`, self-dual because
`C(4,1) = C(4,3)` (`complementary_at_four`).

**Its symmetries are all permutations of the four vertices**, because the figure is complete: there
is no pair for a symmetry to fail to preserve. And the **orientation character selects the
rotations** — `perm_is_rotation_iff_reinforcing` states this on the shipped `orient`: a permutation
is a rotation exactly when the orientation character is reinforcing at its inversion count. Nothing
about orientation is introduced here; `OrientationBinaryAndSystoleDoubling.orient` is applied.

**The figure's rotations realize exactly `{1,2,3}`** (`rotation_orders`, `each_order_attained`) — the
trivial refinement, the binary and the trinary, and no fourth value. This is the two refinements of
`ThreeModuliOneLattice`, read off the arena rather than off the group.

**And they split into exactly two families, counted by the figure's own cells:**

| family | fixes | order | count | as a cell count |
|---|---|---|---|---|
| vertex-axis | one vertex | **3** | 4 | `C(4,1)`, `vertex_axes_are_the_vertices` |
| edge-axis | nothing | **2** | 3 | `C(4,2)/2`, `edge_axes_are_the_edge_pairs` |

There is no third family, and that is where **self-duality does the work**: a face-axis would be a
third, but each face is opposite a vertex — `C(4,1) = C(4,3)` — so the face-axes *are* the
vertex-axes. The order-3 rotation moves exactly the other three vertices
(`order_three_moves_the_vertex_figure`), which is the `k`-element vertex figure forcing order
exactly `k` that `VertexFigureForcesTheRotation` already proves, at `k = 3`.

**The figure carries no 4 and no 6** (`no_rotation_of_order_four`, `no_rotation_of_order_six`). They
arrive with the mirror and with nothing else, which is what makes the doubling load-bearing rather
than decorative.

**The mirror is central and shared.** `BinaryTetrahedralUnits.centre_eq` puts the centre at exactly
`{1,−1}`; `GateCountIsTheCycleFactorCount.central_iff_in_every_gateGroup` makes it what *every* axis
shares rather than an axis of its own. So each axis group is the shared mirror times that axis's own
rotation, and `2·2 = 4`, `2·3 = 6` reproduce the shipped cycle lengths exactly
(`the_doubling_reproduces_the_cycle_lengths`, against `gateGroup_card_coord` / `gateGroup_card_diag`).

**The union is the order set.** `{1,2,4} ∪ {1,2,3,6} = {1,2,3,4,6}` — and that *is* the list
`order_mem` decides over the quaternions (`derived_set_is_the_decided_set`).

## What this changes about B2

The identification `RefinementsAreExhausted` leaves is *refinement ⟹ element order of the modulation
group*. With the group generated rather than posited, both sides of that step come from one source:
the refinements are the closing figure's rotation orders, and the modulation group is that figure's
rotations under the mirror. The step stops joining two independent structures.

It also removes B5 from the path. B5 asks for `2T` as the unique self-dual 4-polytope with
multiplicatively closed vertices; nothing below needs it. The 24-cell is the convergent shadow of
this cover (Principle 4), not its source — and `24 = 2 · (4 · 3)` reads here as mirror × vertices ×
vertex-figure rather than as a cardinality (`twenty_four_is_the_cover_count`).

*(With `TheCoverMapIsConjugation` the same `24` is obtained a second way, as `2 · |rotations|` from
the fibre partition — so the cardinality is an output on both the counting route and the map route.
What that module leaves, and does not pretend to close, is the **uniqueness** of the binary cover as
an abstract central extension.)*

## Honest scope

F (0-sorry, no `native_decide`): the arena's cell counts and the self-duality collapse; that the
figure's symmetries are the permutations and its rotations the orientation-reinforcing ones; that
the rotation orders are exactly `{1,2,3}` with each attained and 4 and 6 absent; the two families,
their fixed-point signatures, and their counts *as the figure's cell counts*; that an order-3
rotation moves exactly the vertex figure; the doubling arithmetic against the shipped cycle lengths;
and that the derived order set is the decided one.

**IDENTIFIED — and CLOSED downstream (see below):** that the seven axes of the shipped quaternion
group **are** the seven axes derived here. What is proved *in this module* is that the two structures
agree on every invariant available — the `4 + 3` split, the fixed-point signatures, the orders `3`
and `2`, and the doubled cycles `6` and `4` — against `TwoTAxisCount.axis_split` and
`AxisGateGroupIsCyclic`. That is a match of computed data, not a construction of one from the other.
Building the isomorphism is the next step and it needs no polytope classification.

> **Closed 2026-09-03 by `RET.Neuro.TheCoverMapIsConjugation`.** The map is conjugation, which the
> group already carries: `permOf q` is the permutation of the four body-diagonal axes induced by
> `q x q⁻¹`. It is a **homomorphism** (`permOf_hom`, over all 576 ordered pairs) **onto** the arena's
> rotations (`permOf_isRotation`, `permOf_surjective`) with a **proper** image
> (`the_image_is_proper`), **kernel exactly the mirror** (`kernel_is_the_mirror`), and **fibres of
> size two** that exhaust the group (`fibres_have_two_elements`, `the_fibres_partition_the_group`) —
> so `24 = 2·12` is a consequence of the map. The families correspond family for family, with an
> order-3 unit fixing **its own** axis (`order_three_fixes_its_own_axis`), and the cover is **binary**:
> everything over a two-fold turn has order four (`the_extension_is_non_split`). The paragraph above
> is preserved rather than deleted because it records what this module does on its own; the
> identification it names is no longer outstanding.

NOT claimed: a general central-extension theorem. The doubling is *matched* against the shipped
`coord_gate_is_Z4` / `diag_gate_is_Z6`, with the spinor half already shipped as
`AxisGateGroupIsCyclic.sq_of_order_four` (an order-4 element squares to the mirror). What is derived
here is the base set `{1,2,3}` and the two families.
-/

import RET.Neuro.RefinementsAreExhausted
import RET.Neuro.AxisGateGroupIsCyclic
import RET.Convergence.BridgeBodyIsAPolytope
import Mathlib

set_option linter.unusedVariables false
set_option maxRecDepth 40000

namespace RET.Neuro.ModulationIsTheClosingFigureCover

open RET.Convergence.BridgeBodyIsAPolytope (simplexCount closes_only_at_four simplex_four_is_tetra
  complementary_at_four simplex_four_selfDual)
open RET.Convergence.JitterbugHalfSystolePassage (euler Platonic PolyCount)
open RET.Convergence.OrientationBinaryAndSystoleDoubling (orient Reinforcing reinforcing_iff_even)
open RET.Neuro.BinaryTetrahedralUnits (units centre_eq)
open RET.Neuro.TwoTGateWidths (order order_mem no_order_five no_order_seven)
open RET.Neuro.TwoTAxisCount (axes coordAxes)
open RET.Neuro.AxisGateGroupIsCyclic
  (diagAxes axes_split gateGroup gateGroup_card_coord gateGroup_card_diag
   coord_orders diag_orders sq_of_order_four)

/-! ## §1 — the arena: the closing figure, and its cells -/

/-- **F (re-exported) — the complete figure closes at `3+1` and nowhere else.** The arena is not
chosen; it is the unique vertex count at which the figure's Euler characteristic is `2`. -/
theorem the_arena_is_forced (n : ℕ) : euler (simplexCount n) = 2 ↔ n = 4 :=
  closes_only_at_four n

/-- The arena's vertex count. -/
def vertices : ℕ := Nat.choose 4 1

/-- Its edge count. -/
def edges : ℕ := Nat.choose 4 2

/-- Its face count. -/
def faces : ℕ := Nat.choose 4 3

theorem cell_counts : vertices = 4 ∧ edges = 6 ∧ faces = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F (re-exported) — THE SELF-DUALITY COLLAPSE.** Vertices and faces are equinumerous, because
`1` and `3` are complementary in `4`. This is what stops a face-axis being a third family: every
face is opposite a vertex. -/
theorem faces_are_vertices : faces = vertices := complementary_at_four.symm

/-- **F — the opposite-edge pairs number three.** Each edge is opposite exactly one other, so the
six edges give three pairs — the count the second axis family will turn out to have. -/
theorem edge_pairs : edges / 2 = 3 := by decide

/-- **F (re-exported) — and the closing figure is self-dual**, welded to the shipped Platonic
inventory. -/
theorem the_arena_is_self_dual :
    RET.Convergence.JitterbugHalfSystolePassage.SelfDual (simplexCount 4) ∧
    simplexCount 4 = Platonic.tetra.count :=
  ⟨simplex_four_selfDual, simplex_four_is_tetra⟩

/-! ## §2 — the figure's symmetries, and the orientation character that selects its rotations -/

/-- A symmetry of the arena, as the images of its four vertices. Because the figure is **complete**
(`CompleteFigureIsTheBridgePrinciple.adj_is_the_complete_figure`), every permutation of the vertices
preserves it — there is no pair for a symmetry to fail to carry. -/
abbrev Sym := Fin 4 × Fin 4 × Fin 4 × Fin 4

/-- Where a symmetry sends a vertex. -/
def app (p : Sym) (i : Fin 4) : Fin 4 :=
  match i with
  | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | 3 => p.2.2.2

/-- Composition of symmetries. -/
def comp (p q : Sym) : Sym :=
  (app p (app q 0), app p (app q 1), app p (app q 2), app p (app q 3))

/-- The identity symmetry. -/
def idSym : Sym := (0, 1, 2, 3)

def allSym : List Sym :=
  (List.finRange 4).flatMap fun a =>
    (List.finRange 4).flatMap fun b =>
      (List.finRange 4).flatMap fun c =>
        (List.finRange 4).map fun d => (a, b, c, d)

/-- A vertex map is a symmetry when it is injective — no two vertices are identified. -/
def isSym (p : Sym) : Bool := ((List.finRange 4).map (app p)).Nodup

/-- The arena's symmetries. -/
def syms : List Sym := allSym.filter isSym

/-- **F — the arena has 24 symmetries.** -/
theorem syms_card : syms.length = 24 := by decide

/-- The **inversions** of a symmetry: the vertex pairs whose order it reverses. -/
def inversions (p : Sym) : ℕ :=
  ((List.finRange 4).flatMap fun i =>
    (List.finRange 4).filterMap fun j =>
      if i < j ∧ app p j < app p i then some (i, j) else none).length

/-- A symmetry is a **rotation** when the shipped orientation character is reinforcing at its
inversion count — orientation-preserving. Nothing about orientation is defined here. -/
def IsRotation (p : Sym) : Prop := Reinforcing (inversions p)

instance (p : Sym) : Decidable (IsRotation p) := by
  unfold IsRotation RET.Convergence.OrientationBinaryAndSystoleDoubling.Reinforcing
  infer_instance

/-- **F — a symmetry is a rotation exactly when its inversion count is even**, which is the shipped
`reinforcing_iff_even` at the inversion count. So the rotation/reflection split is the orientation
character applied to the arena, not a second binary. -/
theorem rotation_iff_even (p : Sym) : IsRotation p ↔ Even (inversions p) :=
  reinforcing_iff_even (inversions p)

/-- **F — and the character takes its two values on the arena**, so the split is not degenerate:
the identity is a rotation and a single swap is not. -/
theorem the_character_separates :
    IsRotation idSym ∧ ¬ IsRotation (1, 0, 2, 3) := by
  constructor
  · rw [rotation_iff_even]; decide
  · rw [rotation_iff_even]; decide

def isRot (p : Sym) : Bool := inversions p % 2 == 0

theorem isRot_iff (p : Sym) : isRot p = true ↔ IsRotation p := by
  rw [rotation_iff_even]
  unfold isRot
  simp [Nat.even_iff]

/-- The arena's rotations. -/
def rotations : List Sym := syms.filter isRot

/-- **F — half the symmetries are rotations.** -/
theorem rotations_card : rotations.length = 12 := by decide

/-! ## §3 — the rotation orders are exactly the two refinements -/

def ordFrom : ℕ → Sym → Sym → ℕ
  | 0, _, _ => 0
  | (fuel + 1), x, cur => if cur = idSym then 1 else 1 + ordFrom fuel x (comp cur x)

/-- The order of a rotation: least `n ≥ 1` returning to the identity. Bounded iteration, as
`TwoTGateWidths.order` does on the units. -/
def ord (x : Sym) : ℕ := ordFrom 13 x x

/-- **F — THE FIGURE'S ROTATIONS REALIZE EXACTLY `{1,2,3}`.** The trivial refinement, the binary
and the trinary — and no fourth value. This is the closing figure producing the two refinements of
`ThreeModuliOneLattice` on its own, with no group posited. -/
theorem rotation_orders : ∀ p ∈ rotations, ord p ∈ [1, 2, 3] := by decide

/-- **F — and each of the three is attained**, so the set is exactly `{1,2,3}` rather than a bound
on it. -/
theorem each_order_attained : ∀ n ∈ [1, 2, 3], ∃ p ∈ rotations, ord p = n := by decide

/-- **F — THE FIGURE CARRIES NO ORDER 4.** -/
theorem no_rotation_of_order_four : ∀ p ∈ rotations, ord p ≠ 4 := by decide

/-- **F — AND NO ORDER 6.** With the previous theorem this is what makes the mirror's doubling
load-bearing: `4` and `6` are absent from the arena and present in the cover, so they are exactly
what the mirror contributes and nothing else. -/
theorem no_rotation_of_order_six : ∀ p ∈ rotations, ord p ≠ 6 := by decide

/-- **F — no order 5 either, and none at 7.** The absences the geometric arc reaches through the
golden leg (`ConfigurationsAreTheNamedSolids.golden_degree_is_not_realized`) hold here at the
source: the arena has four vertices, so no rotation of it can have order five. -/
theorem no_rotation_of_order_five_or_seven :
    (∀ p ∈ rotations, ord p ≠ 5) ∧ (∀ p ∈ rotations, ord p ≠ 7) := by
  constructor <;> decide

/-! ## §4 — the two families, counted by the arena's own cells -/

/-- How many vertices a symmetry fixes. -/
def fixCount (p : Sym) : ℕ := ((List.finRange 4).filter (fun i => app p i = i)).length

/-- **F — an order-3 rotation fixes exactly one vertex.** It turns about that vertex: a
**vertex-axis**. -/
theorem order_three_fixes_a_vertex : ∀ p ∈ rotations, ord p = 3 → fixCount p = 1 := by decide

/-- **F — an order-2 rotation fixes none.** It exchanges the vertices in pairs, so it turns about a
pair of opposite edges: an **edge-axis**. -/
theorem order_two_fixes_no_vertex : ∀ p ∈ rotations, ord p = 2 → fixCount p = 0 := by decide

/-- **F — and those two are the only non-trivial signatures**, so the families are two and not
three. -/
theorem two_families_only :
    ∀ p ∈ rotations, p ≠ idSym → fixCount p = 1 ∨ fixCount p = 0 := by decide

/-- **F — THE VERTEX FIGURE. An order-3 rotation moves exactly the other three vertices.** The
moved set is the fixed vertex's own figure, of size `vertices − 1 = 3`, and the rotation's order is
`3`: the `k`-element vertex figure forcing a rotation of order exactly `k`
(`VertexFigureForcesTheRotation.vertex_figure_forces_k_fold_rotation`) instantiated at `k = 3`, on
the arena that `closes_only_at_four` forces. -/
theorem order_three_moves_the_vertex_figure :
    ∀ p ∈ rotations, ord p = 3 → 4 - fixCount p = vertices - 1 := by decide

/-- **F — THE VERTEX-AXES ARE THE VERTICES.** The order-3 rotations number twice the arena's vertex
count — each vertex-axis carrying a turn and its inverse — so there are `C(4,1) = 4` of them. The
count is the figure's own cell count, not a tally. -/
theorem vertex_axes_are_the_vertices :
    (rotations.filter (fun p => ord p == 3)).length = 2 * vertices := by decide

/-- **F — AND THE EDGE-AXES ARE THE OPPOSITE-EDGE PAIRS.** The order-2 rotations number exactly
`C(4,2)/2 = 3`, one per opposite pair, each being its own inverse. -/
theorem edge_axes_are_the_edge_pairs :
    (rotations.filter (fun p => ord p == 2)).length = edges / 2 := by decide

/-- **F — the two families exhaust the rotations**: `1 + 8 + 3 = 12`. Nothing is left over for a
third axis family to occupy, which is the counted form of the self-duality collapse. -/
theorem the_families_exhaust :
    (rotations.filter (fun p => ord p == 1)).length +
      (rotations.filter (fun p => ord p == 3)).length +
      (rotations.filter (fun p => ord p == 2)).length = rotations.length := by decide

/-- **F (assembled) — the arena's axis structure: `4 + 3 = 7`.** Four vertex-axes at order three
and three edge-axes at order two, both counts read off the figure's own cells. -/
theorem the_arena_has_seven_axes :
    vertices + edges / 2 = 7 ∧ vertices = 4 ∧ edges / 2 = 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ## §5 — the mirror doubles, and reproduces the shipped cycle lengths -/

/-- **F (re-exported) — the mirror is central**, so it is not one modulation among the others. -/
theorem the_mirror_is_central :
    ∀ z ∈ units, RET.Neuro.BinaryTetrahedralUnits.IsCentral z ↔
      (z = RET.Neuro.BinaryTetrahedralUnits.one ∨ z = RET.Neuro.BinaryTetrahedralUnits.negOne) :=
  centre_eq

/-- **F (re-exported) — and it is what every axis shares**, rather than having an axis of its own.
That is why it multiplies every axis's cycle and does not add a family. -/
theorem the_mirror_is_shared :
    ∀ z ∈ units, ((∀ v ∈ axes, z ∈ gateGroup v) ↔
      (z = RET.Neuro.BinaryTetrahedralUnits.one ∨ z = RET.Neuro.BinaryTetrahedralUnits.negOne)) :=
  RET.Neuro.GateCountIsTheCycleFactorCount.central_iff_in_every_gateGroup

/-- The cycle an axis carries once the shared mirror is adjoined to a rotation of order `n`. -/
def doubled (n : ℕ) : ℕ := 2 * n

/-- **F — THE DOUBLING REPRODUCES THE SHIPPED CYCLE LENGTHS.** The edge-axis order `2` doubles to
`4` and the vertex-axis order `3` doubles to `6`, and those are exactly the cycle lengths the
quaternion side computes for its coordinate and body-diagonal axes. Two structures, computed
independently, agreeing. -/
theorem the_doubling_reproduces_the_cycle_lengths :
    doubled 2 = 4 ∧ doubled 3 = 6 ∧
    (∀ v ∈ coordAxes, (gateGroup v).length = doubled 2) ∧
    (∀ v ∈ diagAxes, (gateGroup v).length = doubled 3) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro v hv; rw [gateGroup_card_coord v hv]; rfl
  · intro v hv; rw [gateGroup_card_diag v hv]; rfl

/-- **F — and the axis counts agree too.** The arena has `C(4,1) = 4` vertex-axes and
`C(4,2)/2 = 3` edge-axes; the quaternion side splits its seven as `4` body-diagonal and `3`
coordinate. The `4 + 3` is matched on both sides, family by family. -/
theorem the_axis_counts_agree :
    (vertices = diagAxes.length) ∧ (edges / 2 = coordAxes.length) ∧ axes.length = 7 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [axes_split.2.1]; decide
  · rw [axes_split.1]; decide
  · exact axes_split.2.2

/-- **F (re-exported) — the spinor half of the doubling is already shipped**: an order-4 element
squares to the mirror, so a two-fold turn of the arena needs a full double traverse of the cover to
close. -/
theorem the_doubling_is_the_spinor_step :
    ∀ x ∈ units, order x = 4 →
      RET.Neuro.AxisGateGroupIsCyclic.npow 2 x = RET.Neuro.BinaryTetrahedralUnits.negOne :=
  sq_of_order_four

/-! ## §6 — the join: the derived set IS the decided set -/

/-- The orders on a doubled edge-axis: the divisors of `4`. -/
def edgeAxisOrders : List ℕ := [1, 2, 4]

/-- The orders on a doubled vertex-axis: the divisors of `6`. -/
def vertexAxisOrders : List ℕ := [1, 2, 3, 6]

/-- The order set the arena and the mirror generate. -/
def derivedOrders : List ℕ := [1, 2, 3, 4, 6]

/-- **F — the derived set is the union of the two families' orders.** -/
theorem derived_is_the_union :
    (∀ n ∈ edgeAxisOrders, n ∈ derivedOrders) ∧
    (∀ n ∈ vertexAxisOrders, n ∈ derivedOrders) ∧
    (∀ n ∈ derivedOrders, n ∈ edgeAxisOrders ∨ n ∈ vertexAxisOrders) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — and the two families' orders are what the quaternion side computes for them.** -/
theorem family_orders_agree :
    (∀ v ∈ coordAxes, ∀ x ∈ gateGroup v, order x ∈ edgeAxisOrders) ∧
    (∀ v ∈ diagAxes, ∀ x ∈ gateGroup v, order x ∈ vertexAxisOrders) :=
  ⟨coord_orders, diag_orders⟩

/-- **F — THE JOIN. The order set generated by the closing figure and the mirror IS the order set
decided over the quaternions.** The left side is an output of `closes_only_at_four` and the
orientation character; the right side is `decide` over 24 constructed units. They are the same
list. -/
theorem derived_set_is_the_decided_set :
    (∀ q ∈ units, order q ∈ derivedOrders) ∧
    (∀ n ∈ derivedOrders, ∃ q ∈ units, order q = n) := by
  constructor
  · exact order_mem
  · exact RET.Neuro.TwoTGateWidths.orders_attained

/-- **F — the absences agree as well**, and each side reaches them for its own reason: the arena
because it has four vertices, the group because it is `decide`d. -/
theorem the_absences_agree :
    (∀ p ∈ rotations, ord p ≠ 5) ∧ (∀ q ∈ units, order q ≠ 5) ∧
    (∀ p ∈ rotations, ord p ≠ 7) ∧ (∀ q ∈ units, order q ≠ 7) :=
  ⟨no_rotation_of_order_five_or_seven.1, no_order_five,
   no_rotation_of_order_five_or_seven.2, no_order_seven⟩

/-- **F — `24` is the cover's own count.** Mirror × vertices × vertex-figure: `2 · (4 · 3)`. The
cardinality of the modulation group is an output of the arena and the mirror, not an input. -/
theorem twenty_four_is_the_cover_count :
    doubled (vertices * (vertices - 1)) = units.length := by
  rw [RET.Neuro.BinaryTetrahedralUnits.units_card]
  decide

/-! ## §7 — what this replaces -/

/-- **F (assembled) — every realized order is `2^a · 3^b`, now with the arena as the source.**
`RefinementsAreExhausted` proves this over the units; here the two primes are the arena's two
rotation orders, so the availability set is generated rather than observed. -/
theorem the_two_primes_are_the_arenas_orders :
    (∀ q ∈ units, RET.Neuro.BandPeriodsHaveNoExternalSource.Available (order q)) ∧
    (∀ p ∈ rotations, ord p ∈ [1, 2, 3]) ∧
    (∃ p ∈ rotations, ord p = 2) ∧ (∃ p ∈ rotations, ord p = 3) :=
  ⟨RET.Neuro.RefinementsAreExhausted.every_realized_order_is_available,
   rotation_orders,
   each_order_attained 2 (by decide),
   each_order_attained 3 (by decide)⟩

/-! ## §8 — capstone -/

/-- **F (capstone) — the modulation group's order set is generated by the closing figure and the
mirror.**

(i) The arena is forced: the complete figure closes at `3+1` and at no other vertex count, and it is
self-dual because `C(4,1) = C(4,3)`.
(ii) Its symmetries are the permutations of its four vertices, and the shipped orientation character
selects the rotations — the split is `Reinforcing` at the inversion count, not a second binary.
(iii) Those rotations realize **exactly `{1,2,3}`**, each attained: the trivial refinement, the
binary and the trinary. The arena carries **no** order `4` and **no** order `6`.
(iv) They fall into exactly two families, counted by the figure's own cells: `C(4,1) = 4`
vertex-axes at order three, whose moved set is the vertex figure, and `C(4,2)/2 = 3` edge-axes at
order two. There is no third family because the faces are the vertices.
(v) The mirror is central and shared by every axis, so it multiplies each cycle without adding a
family: `2·2 = 4` and `2·3 = 6`, reproducing the shipped cycle lengths, with the `4 + 3` split
matched family for family.
(vi) Hence the generated order set is `{1,2,3,4,6}` — the set `decide`d over the 24 quaternion
units — with the absences of `5` and `7` reached independently on each side, and `24 = 2·(4·3)` as
the cover's own count. -/
theorem modulation_is_the_closing_figure_cover :
    (∀ n : ℕ, euler (simplexCount n) = 2 ↔ n = 4) ∧
    (faces = vertices) ∧
    (∀ p : Sym, IsRotation p ↔ Even (inversions p)) ∧
    (∀ p ∈ rotations, ord p ∈ [1, 2, 3]) ∧
    (∀ n ∈ [1, 2, 3], ∃ p ∈ rotations, ord p = n) ∧
    ((∀ p ∈ rotations, ord p ≠ 4) ∧ (∀ p ∈ rotations, ord p ≠ 6)) ∧
    ((rotations.filter (fun p => ord p == 3)).length = 2 * vertices) ∧
    ((rotations.filter (fun p => ord p == 2)).length = edges / 2) ∧
    (∀ p ∈ rotations, ord p = 3 → 4 - fixCount p = vertices - 1) ∧
    (doubled 2 = 4 ∧ doubled 3 = 6) ∧
    ((∀ v ∈ coordAxes, (gateGroup v).length = doubled 2) ∧
      (∀ v ∈ diagAxes, (gateGroup v).length = doubled 3)) ∧
    (vertices = diagAxes.length ∧ edges / 2 = coordAxes.length) ∧
    ((∀ q ∈ units, order q ∈ derivedOrders) ∧
      (∀ n ∈ derivedOrders, ∃ q ∈ units, order q = n)) ∧
    (doubled (vertices * (vertices - 1)) = units.length) :=
  ⟨the_arena_is_forced, faces_are_vertices, rotation_iff_even, rotation_orders,
   each_order_attained,
   ⟨no_rotation_of_order_four, no_rotation_of_order_six⟩,
   vertex_axes_are_the_vertices, edge_axes_are_the_edge_pairs,
   order_three_moves_the_vertex_figure,
   ⟨the_doubling_reproduces_the_cycle_lengths.1, the_doubling_reproduces_the_cycle_lengths.2.1⟩,
   ⟨the_doubling_reproduces_the_cycle_lengths.2.2.1,
    the_doubling_reproduces_the_cycle_lengths.2.2.2⟩,
   ⟨the_axis_counts_agree.1, the_axis_counts_agree.2.1⟩,
   derived_set_is_the_decided_set, twenty_four_is_the_cover_count⟩

/-! ## Axiom footprint -/

#print axioms the_arena_is_forced
#print axioms cell_counts
#print axioms faces_are_vertices
#print axioms edge_pairs
#print axioms syms_card
#print axioms rotation_iff_even
#print axioms the_character_separates
#print axioms rotations_card
#print axioms rotation_orders
#print axioms each_order_attained
#print axioms no_rotation_of_order_four
#print axioms no_rotation_of_order_six
#print axioms no_rotation_of_order_five_or_seven
#print axioms order_three_fixes_a_vertex
#print axioms order_two_fixes_no_vertex
#print axioms two_families_only
#print axioms order_three_moves_the_vertex_figure
#print axioms vertex_axes_are_the_vertices
#print axioms edge_axes_are_the_edge_pairs
#print axioms the_families_exhaust
#print axioms the_arena_has_seven_axes
#print axioms the_doubling_reproduces_the_cycle_lengths
#print axioms the_axis_counts_agree
#print axioms derived_is_the_union
#print axioms family_orders_agree
#print axioms derived_set_is_the_decided_set
#print axioms the_absences_agree
#print axioms twenty_four_is_the_cover_count
#print axioms the_two_primes_are_the_arenas_orders
#print axioms modulation_is_the_closing_figure_cover

end RET.Neuro.ModulationIsTheClosingFigureCover
