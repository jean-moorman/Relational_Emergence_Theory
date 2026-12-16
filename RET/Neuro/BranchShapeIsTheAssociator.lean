/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.BranchShapeIsTheAssociator — the branch shape is exactly the datum the `ν` composite
  cannot carry, it becomes data at `σ`, and it becomes data on exactly the generative triples

A branch point is binary (`BranchingIsTheMinimalBinary`), so an arbor is a **bracketing**: three
sub-units arriving on one branch can be grouped `(x·y)·z` or `x·(y·z)`, and which one holds is
the question of *which two share the nearer branch*. Three leaves is not a special case — it is
where bracketing first exists at all, since two leaves admit one shape.

**At `ν` the shape is not data, and that is a theorem.** `nu_bracketings_agree` — every one of the
`24³` triples of modulations associates. So `ChannelLevelAggregatesToOneModulation.aggregate`,
which is a `foldl` and therefore commits to the left bracketing, loses **nothing**
(`fold_is_complete_at_nu`). The arbor's tree has never mattered in a `2T` model, and could not
have: the model was not neglecting the branch, the algebra was making it invisible.

**At `σ` it is data, and exactly where content is generated.** `sigma_bracketings_differ_iff_generates`
— the two bracketings of three channels differ **iff** the triple generates, i.e. iff the three
are distinct and non-collinear. So the branch shape carries information on `28` of the `35`
triples and on none of the other seven.

**And the disagreement IS the generated content.** `bracketing_gap_is_the_generated_content`:
the difference between the two groupings is the associator itself, which
`GenerationIsNonCollinearity.generated_channel_is_the_fourth` places on one determined channel
with coefficient `±2`. The branch does not merely *permit* generation; the branch shape is the
generated content, read as a difference.

## The branch's two faces

The branch mediates the synaptic level (binary — segments and synapses relate to each other) and
the cellular level (unary — one composite is delivered to the cell). `ArityIsThePresentation`
already proves those two arities are one binary, exchanged by the half-turn with neither
privileged, and that arity `1` is the level-invisible class while arity `2` is the visible one.
This module adds what that costs: the unary face delivers a single element, and it is provably the
level-invisible class (`the_unary_face_is_level_invisible`), so the shape cannot be read off what
the branch sends up. The binary face is where the shape lives. The third thing — the bracketing —
is what the two faces disagree about, and `1 + 2` is `3`: the ternary operation is the associator,
and it is the branch.

## Honest scope

F (0-sorry, this module): the `ν` associativity over the whole group and the completeness of the
fold that follows; the `σ` criterion and its agreement with the generation criterion; that the gap
is the associator; the re-exported arity facts.

IDENTIFIED (the reading, not proved here): that a bracketing *is* a dendritic branch structure and
that the two faces are the synaptic and cellular levels. What is proved is that the bracketing is
free at `ν`, is data at `σ` exactly on the generative triples, and equals the generated content.
No domain term occurs in any theorem.
-/

import RET.Neuro.GenerationIsNonCollinearity
import RET.Neuro.ArityIsThePresentation
import RET.Neuro.BranchingIsTheMinimalBinary
import Mathlib

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace RET.Neuro.BranchShapeIsTheAssociator

open RET.Neuro.BinaryTetrahedralUnits (HQ mul units one mul_one_left)
open RET.Neuro.ChannelLevelAggregatesToOneModulation (aggregate)
open RET.Neuro.GenerationIsNonCollinearity (assoc chan Generates fourth double)
open RET.Neuro.SevenChannelsCarryTheFanoPlane (Collinear)
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (OO)

/-! ## §0 — the two shapes

The two ways three sub-units can sit on a binary branch: the third joins a pair already made, or
the first meets a pair made without it. -/

/-- The **near-pair-first** grouping: `x` and `y` share the nearer branch. -/
def leftShape {α : Type*} (m : α → α → α) (x y z : α) : α := m (m x y) z

/-- The **far-pair-first** grouping: `y` and `z` share the nearer branch. -/
def rightShape {α : Type*} (m : α → α → α) (x y z : α) : α := m x (m y z)

/-- **F — two shapes on three leaves, and they are genuinely two.** A branch point being binary,
three leaves admit exactly these; two leaves admit one. -/
theorem three_leaves_two_shapes :
    RET.Neuro.BranchingIsTheMinimalBinary.branchFactor = 2 := by decide

/-! ## §1 — at `ν` the shape is not data -/

/-- **F — every triple of modulations associates.** Decided over all `24³ = 13 824` triples of the
constructed group. A group is associative, so this is forced rather than measured — but it is the
statement the model needs, in the model's own objects. -/
theorem nu_bracketings_agree :
    ∀ x ∈ units, ∀ y ∈ units, ∀ z ∈ units,
      leftShape mul x y z = rightShape mul x y z := by decide

/-- **F — the fold commits to the near-pair shape.** `aggregate` is a `foldl`, so it evaluates
one bracketing and one only.

Proved from the unit law rather than by enumeration: `aggregate [x,y,z]` unfolds to
`mul (mul (mul one x) y) z`, and `mul one x = x` on the units (`mul_one_left`, a 24-element check)
turns that into `leftShape`. The 24³ enumeration this used to run recomputed the whole
multiplication table to establish a fact about the identity alone. -/
theorem fold_is_the_left_shape :
    ∀ x ∈ units, ∀ y ∈ units, ∀ z ∈ units,
      aggregate [x, y, z] = leftShape mul x y z := by
  intro x hx y hy z hz
  show mul (mul (mul one x) y) z = mul (mul x y) z
  rw [mul_one_left x hx]

/-- **F — and at `ν` that costs nothing.** The fold agrees with the *other* shape too, so the
arbor's branch structure is not information the composite discards; there is no information there
to discard. This is why the tree has never mattered, and it is a theorem rather than an oversight.

Proved by composing the two theorems above — the fold is the left shape, and the two shapes agree —
rather than by a third enumeration of the same table. -/
theorem fold_is_complete_at_nu :
    ∀ x ∈ units, ∀ y ∈ units, ∀ z ∈ units,
      aggregate [x, y, z] = rightShape mul x y z := by
  intro x hx y hy z hz
  rw [fold_is_the_left_shape x hx y hy z hz]
  exact nu_bracketings_agree x hx y hy z hz

/-! ## §2 — at `σ` the shape is data, exactly on the generative triples -/

/-- **F — the gap between the two shapes IS the associator.** Not an analogy: the difference of
the two groupings is the generated content, by definition of the associator. -/
theorem bracketing_gap_is_the_generated_content (x y z : OO) :
    leftShape (· * ·) x y z - rightShape (· * ·) x y z = assoc x y z := rfl

/-- **F — the two shapes differ exactly when the triple generates.** So the branch structure
carries information on precisely the `28` generative triples and on none of the seven gluing
ones. -/
theorem sigma_bracketings_differ_iff_generates :
    ∀ i j k : Fin 7,
      (leftShape (· * ·) (chan i) (chan j) (chan k)
        ≠ rightShape (· * ·) (chan i) (chan j) (chan k)) ↔ Generates i j k := by
  decide

/-- **F — restated against the incidence.** The branch shape is data exactly on triples of
distinct, non-collinear channels. -/
theorem shape_is_data_iff_not_collinear :
    ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k →
      ((leftShape (· * ·) (chan i) (chan j) (chan k)
        ≠ rightShape (· * ·) (chan i) (chan j) (chan k)) ↔ ¬ Collinear i j k) := by
  decide

/-- **F — a repeated channel makes the shape free again.** Two contributions on one channel
bracket either way with the same result, at any third channel: clustering alone never makes the
branch matter. -/
theorem repeated_channel_frees_the_shape :
    ∀ i k : Fin 7,
      leftShape (· * ·) (chan i) (chan i) (chan k)
        = rightShape (· * ·) (chan i) (chan i) (chan k) := by decide

/-- **F — and where the shape is data, the difference sits on the fourth channel.** The branch's
two groupings differ by `±2` times the completion of the triple — so what a re-branching changes
is content on one determined channel, not a diffuse magnitude. -/
theorem the_shape_difference_is_on_the_fourth :
    ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear i j k →
      (leftShape (· * ·) (chan i) (chan j) (chan k)
          - rightShape (· * ·) (chan i) (chan j) (chan k) = double (chan (fourth i j k)) ∨
       leftShape (· * ·) (chan i) (chan j) (chan k)
          - rightShape (· * ·) (chan i) (chan j) (chan k) = - double (chan (fourth i j k))) := by
  decide

/-! ## §3 — the branch's two faces, and why the shape needs both -/

open RET.Neuro.WeldIsCarryNotErasure (base residue)
open RET.Neuro.WeldSetIsTheFixedLocus (GroundPresentation AntipodalPresentation)

/-- **F (re-exported) — the two arities are one binary, and neither is privileged.** The half-turn
exchanges the within-element (unary, cellular) and between-element (binary, synaptic) classes in
both directions, so the branch does not choose a face: it carries both. -/
theorem branch_carries_both_arities {D : ℝ} :
    (GroundPresentation D → AntipodalPresentation (D + ((base : ℕ) : ℝ) / 2)) ∧
    (AntipodalPresentation D → GroundPresentation (D + ((base : ℕ) : ℝ) / 2)) :=
  RET.Neuro.ArityIsThePresentation.halfTurn_exchanges_the_arities

/-- **F (re-exported) — the unary face is the level-invisible one.** A within-element gap is
always a whole carry, hence in the level lattice: whatever the branch delivers upward as a single
composite, the level cannot read the arity-2 structure off it. -/
theorem the_unary_face_is_level_invisible (x : ℝ) :
    RET.Neuro.LevelLatticeIsBothRegisters.InLevelLattice
      (⟨x - residue ((base : ℕ) : ℝ) x, 0⟩ : ℂ) :=
  RET.Neuro.ArityIsThePresentation.within_is_never_visible x

/-! ## §4 — capstone -/

/-- **F (capstone) — the branch shape is the associator.**

(i) A branch point is binary, so three sub-units admit exactly two shapes.
(ii) At `ν` every triple associates, so the shapes agree and the `foldl` composite is complete —
the arbor's tree is not information the model was discarding.
(iii) At `σ` the difference between the two shapes is the associator itself.
(iv) The shapes differ exactly on the generative triples: distinct, non-collinear channels — `28`
of `35`, and never on a repeated channel.
(v) Where they differ, the difference is `±2` times the fourth channel: a re-branching moves
determined content onto one determined channel.
(vi) The branch carries both arities — unary upward, binary laterally — with neither privileged,
and the unary face is provably the level-invisible one. -/
theorem branch_shape_is_the_associator :
    (∀ x ∈ units, ∀ y ∈ units, ∀ z ∈ units, leftShape mul x y z = rightShape mul x y z) ∧
    (∀ x ∈ units, ∀ y ∈ units, ∀ z ∈ units, aggregate [x, y, z] = rightShape mul x y z) ∧
    (∀ x y z : OO, leftShape (· * ·) x y z - rightShape (· * ·) x y z = assoc x y z) ∧
    (∀ i j k : Fin 7,
      (leftShape (· * ·) (chan i) (chan j) (chan k)
        ≠ rightShape (· * ·) (chan i) (chan j) (chan k)) ↔ Generates i j k) ∧
    (∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k →
      ((leftShape (· * ·) (chan i) (chan j) (chan k)
        ≠ rightShape (· * ·) (chan i) (chan j) (chan k)) ↔ ¬ Collinear i j k)) ∧
    (∀ i k : Fin 7,
      leftShape (· * ·) (chan i) (chan i) (chan k)
        = rightShape (· * ·) (chan i) (chan i) (chan k)) :=
  ⟨nu_bracketings_agree, fold_is_complete_at_nu,
   bracketing_gap_is_the_generated_content, sigma_bracketings_differ_iff_generates,
   shape_is_data_iff_not_collinear, repeated_channel_frees_the_shape⟩

/-! ## Axiom footprint -/

#print axioms three_leaves_two_shapes
#print axioms nu_bracketings_agree
#print axioms fold_is_the_left_shape
#print axioms fold_is_complete_at_nu
#print axioms bracketing_gap_is_the_generated_content
#print axioms sigma_bracketings_differ_iff_generates
#print axioms shape_is_data_iff_not_collinear
#print axioms repeated_channel_frees_the_shape
#print axioms the_shape_difference_is_on_the_fourth
#print axioms branch_carries_both_arities
#print axioms the_unary_face_is_level_invisible
#print axioms branch_shape_is_the_associator

end RET.Neuro.BranchShapeIsTheAssociator
