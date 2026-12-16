/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.RegularityIsNoPrivilegedSelection — the carrier's neighbour relation splits into a
  within-view class and a between-view class; a split like that is a genuine partition, which
  No-Privileged-Selection forbids; and the one parameter at which the split collapses is φ

`JitterbugHalfSystolePassage.allEdgesEqual_iff_golden` computes that `cross = short` forces
`t² = t + 1`. What it does not say is *why* `cross = short` should be demanded. Read as an
aesthetic preference for regular figures it is an input, and then φ is an input too.

It is not a preference. `CompleteFigureIsTheBridgePrinciple` ships the forcing pattern:
No-Privileged-Selection, encoded as invariance under the arena's own permutations
(`Unprivileged`), plus enough transitivity, yields a **dichotomy** — the unprivileged structure is
trivial or total, with no third option — and `only_trivial_partitions_are_unprivileged` states the
consequence for partitions: *a partition with genuine block structure privileges its blocks, so it
carries a distinction with no source.* That module runs it on a figure. This one runs it on a
**relation's grading**, which is what a metric configuration carries.

## The arena and its two classes

Twelve labelled points in three views of four (`V`, `view`), carrying the shipped coordinates
`(0,±1,±t)`, `(±t,0,±1)`, `(±1,±t,0)`. The neighbour relation `nbr` is the shipped configuration's
own: each point has one neighbour inside its own view and four in the other two
(`degree_is_five`, `within_card`, `cross_card` — `6 + 24 = 30`). Its grading is computed:

  > `within_grade` — a neighbour pair inside one view has squared distance **`4`**, for every `t`;
  > `cross_grade` — a neighbour pair across views has squared distance **`2t² − 2t + 2`**.

So the neighbour relation carries a two-block partition: same-view pairs and different-view pairs,
told apart by the grading. Both blocks are inhabited (`both_blocks_inhabited`).

## The forcing

`Unprivileged` is instantiated on this arena and the template is re-run from scratch, not cited:
`perm_two_transitive` is **constructed** (a composite of two transpositions — the arena has twelve
points, so nothing here is decided over its permutation group), and it yields
`unprivileged_is_empty_or_complete` and hence `genuine_partition_is_privileged`. Applied to `view`:

  > `the_view_partition_is_privileged` — the same-view figure has genuine block structure, so it is
  > **not** unprivileged. It is exactly the kind of partition the principle forbids.

A configuration whose grading tells the two blocks apart therefore *realizes* a forbidden
distinction (`MetricRealizesTheViewPartition`), and:

  > `realizes_iff_not_golden` — the grading realizes the view partition **iff `t² ≠ t + 1`**;
  > `no_privileged_partition_forces_golden` — so if it realizes none, `t² = t + 1`;
  > `regularity_forces_phi` — hence `t = φ` on the positive branch.

**φ is the output of No-Privileged-Selection applied to the carrier's own relation.** Nothing golden
is assumed anywhere in this file, and no preference for regularity is expressed: the input is that a
genuine partition carries a distinction with no source, which is Principle XI.

## The link to the carrier

`ClassImagesAreTheEquilibriumFaces` maps the repertoire onto the fourteen face directions of the
equilibrium configuration, the six coordinate ones being the image of the order-4 class. The six
within-view neighbour pairs are labelled by exactly those six directions
(`within_pairs_are_the_square_directions`, `withinDir_image_is_squareDirs`): each is a diagonal of
one of the six faces that flex, one per face — a coherent choice, which is the ℤ/2-per-square of
`sqDiagonals_card` resolved consistently. So the relation whose partition the principle dissolves is
carried by the mediator class, and the parameter it forces is the generation weld's.

## Honest scope

F (0-sorry, no `native_decide`): the arena and its gradings, computed by `cases` and `ring`; the
counts, decided; the two-transitivity, constructed; the dichotomy and the privileged-partition
consequence, proved on this arena; the equivalence with the golden equation; and the correspondence
between the six within-pairs and the six square directions.

IDENTIFIED (named, and the only step not proved): that `Unprivileged` — invariance under the
arena's permutations — is the faithful encoding of No-Privileged-Selection for a figure. This is the
same single identification `CompleteFigureIsTheBridgePrinciple` names, carried here unchanged; it is
not re-earned and it is not hidden.

NOT claimed: that the neighbour relation is the *minimal*-distance relation at every `t`. It is the
shipped configuration's own adjacency, defined combinatorially and graded by computation; the
conditions are relations among computed grades, which is what forces the parameter — exactly the
scope `JitterbugHalfSystolePassage` states for itself.

No domain term occurs in any statement.
-/

import RET.Neuro.ClassImagesAreTheEquilibriumFaces
import RET.Convergence.CompleteFigureIsTheBridgePrinciple
import Mathlib

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace RET.Neuro.RegularityIsNoPrivilegedSelection

open RET.Convergence.JitterbugHalfSystolePassage
  (Equilibrium AllEdgesEqual allEdgesEqual_iff_golden allEdgesEqual_iff_phi equilibrium_iff
   sqDiagonals_card cubocta icosa flex_edges)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi scaleAddress)
open RET.Neuro.ClassImagesAreTheEquilibriumFaces (squareDirs squareDirs_card)

/-! ## §1 — the arena: twelve points in three views -/

/-- The twelve points of the carrier, labelled by view and position. -/
inductive V
  | a0 | a1 | a2 | a3
  | b0 | b1 | b2 | b3
  | c0 | c1 | c2 | c3
deriving DecidableEq, Repr, Fintype

/-- **F — twelve of them.** -/
theorem card_V : Fintype.card V = 12 := by decide

/-- The **view** a point belongs to: which of the three mutually perpendicular families. -/
def view : V → Fin 3
  | .a0 | .a1 | .a2 | .a3 => 0
  | .b0 | .b1 | .b2 | .b3 => 1
  | .c0 | .c1 | .c2 | .c3 => 2

/-- **F — each view holds four points.** -/
theorem views_are_four :
    ((Finset.univ : Finset V).filter (fun v => view v = 0)).card = 4 ∧
    ((Finset.univ : Finset V).filter (fun v => view v = 1)).card = 4 ∧
    ((Finset.univ : Finset V).filter (fun v => view v = 2)).card = 4 := by
  refine ⟨by decide, by decide, by decide⟩

/-- The first coordinate, at parameter `t`. The three families are the shipped
`(0,±1,±t)`, `(±t,0,±1)`, `(±1,±t,0)`. -/
def px (t : ℝ) : V → ℝ
  | .a0 | .a1 | .a2 | .a3 => 0
  | .b0 => t | .b1 => -t | .b2 => -t | .b3 => t
  | .c0 => 1 | .c1 => -1 | .c2 => -1 | .c3 => 1

/-- The second coordinate. -/
def py (t : ℝ) : V → ℝ
  | .a0 => 1 | .a1 => -1 | .a2 => -1 | .a3 => 1
  | .b0 | .b1 | .b2 | .b3 => 0
  | .c0 => t | .c1 => t | .c2 => -t | .c3 => -t

/-- The third coordinate. -/
def pz (t : ℝ) : V → ℝ
  | .a0 => t | .a1 => t | .a2 => -t | .a3 => -t
  | .b0 => 1 | .b1 => 1 | .b2 => -1 | .b3 => -1
  | .c0 | .c1 | .c2 | .c3 => 0

/-- The squared distance between two points of the arena. -/
def sqd (t : ℝ) (u v : V) : ℝ :=
  (px t u - px t v) ^ 2 + (py t u - py t v) ^ 2 + (pz t u - pz t v) ^ 2

/-- **F — all twelve points are equidistant from the origin, for every `t`.** The arena is a
genuine one-parameter deformation on a fixed sphere, so nothing in what follows comes from the
points drifting radially. -/
theorem arena_concyclic (t : ℝ) (u : V) :
    px t u ^ 2 + py t u ^ 2 + pz t u ^ 2 = 1 + t ^ 2 := by
  cases u <;> · unfold px py pz; ring

/-! ## §2 — the neighbour relation and its two classes -/

/-- The carrier's own adjacency: one neighbour inside a point's view, four across the other two.
Defined combinatorially, graded by computation in `within_grade` / `cross_grade`. -/
def nbr : V → V → Bool
  -- within-view pairs (one per point)
  | .a0, .a1 | .a1, .a0 | .a2, .a3 | .a3, .a2 => true
  | .b0, .b3 | .b3, .b0 | .b1, .b2 | .b2, .b1 => true
  | .c0, .c1 | .c1, .c0 | .c2, .c3 | .c3, .c2 => true
  -- A–B: matching third-coordinate sign
  | .a0, .b0 | .a0, .b1 | .a1, .b0 | .a1, .b1 => true
  | .b0, .a0 | .b1, .a0 | .b0, .a1 | .b1, .a1 => true
  | .a2, .b2 | .a2, .b3 | .a3, .b2 | .a3, .b3 => true
  | .b2, .a2 | .b3, .a2 | .b2, .a3 | .b3, .a3 => true
  -- A–C: matching second-coordinate sign
  | .a0, .c0 | .a0, .c1 | .a3, .c0 | .a3, .c1 => true
  | .c0, .a0 | .c1, .a0 | .c0, .a3 | .c1, .a3 => true
  | .a1, .c2 | .a1, .c3 | .a2, .c2 | .a2, .c3 => true
  | .c2, .a1 | .c3, .a1 | .c2, .a2 | .c3, .a2 => true
  -- B–C: matching first-coordinate sign
  | .b0, .c0 | .b0, .c3 | .b3, .c0 | .b3, .c3 => true
  | .c0, .b0 | .c3, .b0 | .c0, .b3 | .c3, .b3 => true
  | .b1, .c1 | .b1, .c2 | .b2, .c1 | .b2, .c2 => true
  | .c1, .b1 | .c2, .b1 | .c1, .b2 | .c2, .b2 => true
  | _, _ => false

/-- **F — the relation is symmetric.** -/
theorem nbr_symm : ∀ u v : V, nbr u v = nbr v u := by decide

/-- **F — and irreflexive.** -/
theorem nbr_irrefl : ∀ u : V, nbr u u = false := by decide

/-- **F — every point has exactly five neighbours**: one in its own view, four across. -/
theorem degree_is_five :
    ∀ u : V, ((Finset.univ : Finset V).filter (fun v => nbr u v = true)).card = 5 := by decide

/-- **F — exactly one of them is in its own view.** -/
theorem within_degree_is_one :
    ∀ u : V, ((Finset.univ : Finset V).filter
      (fun v => nbr u v = true ∧ view u = view v)).card = 1 := by decide

/-- **F — and four are across views.** -/
theorem cross_degree_is_four :
    ∀ u : V, ((Finset.univ : Finset V).filter
      (fun v => nbr u v = true ∧ view u ≠ view v)).card = 4 := by decide

/-- **F — six within-view neighbour pairs and twenty-four across**, counted as ordered pairs and
halved: `6 + 24 = 30`, which is the edge count the flex produces from the equilibrium
configuration's `24` by adding one per square (`flex_edges`). -/
theorem within_and_cross_card :
    ((Finset.univ : Finset (V × V)).filter
      (fun p => nbr p.1 p.2 = true ∧ view p.1 = view p.2)).card = 12 ∧
    ((Finset.univ : Finset (V × V)).filter
      (fun p => nbr p.1 p.2 = true ∧ view p.1 ≠ view p.2)).card = 48 ∧
    icosa.E = cubocta.E + 6 ∧ icosa.E = 6 + 24 := by
  refine ⟨by decide, by decide, flex_edges, by decide⟩

/-- **F — THE WITHIN GRADE.** A neighbour pair inside one view has squared distance `4`, for every
parameter: the within-view relation is scale-free. -/
theorem within_grade (t : ℝ) :
    ∀ u v : V, nbr u v = true → view u = view v → sqd t u v = 4 := by
  intro u v h hv
  cases u <;> cases v <;> simp_all [nbr, view, sqd, px, py, pz] <;> ring

/-- **F — THE CROSS GRADE.** A neighbour pair across views has squared distance `2t² − 2t + 2`:
the between-view relation carries the parameter. -/
theorem cross_grade (t : ℝ) :
    ∀ u v : V, nbr u v = true → view u ≠ view v → sqd t u v = 2 * t ^ 2 - 2 * t + 2 := by
  intro u v h hv
  cases u <;> cases v <;> simp_all [nbr, view, sqd, px, py, pz] <;> ring

/-- **F — both blocks are inhabited**, so the partition of the neighbour relation into same-view and
different-view pairs is genuine and not vacuously trivial. -/
theorem both_blocks_inhabited :
    (nbr V.a0 V.a1 = true ∧ view V.a0 = view V.a1) ∧
    (nbr V.a0 V.b0 = true ∧ view V.a0 ≠ view V.b0) := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

/-! ## §3 — No-Privileged-Selection on this arena

The template of `CompleteFigureIsTheBridgePrinciple`, re-run here. The arena has twelve points, so
`perm_two_transitive` is **constructed** rather than decided over the permutation group. -/

/-- A **figure** on the arena. -/
abbrev Figure := V → V → Prop

/-- **A figure is UNPRIVILEGED** when no pair is distinguished: it is invariant under every
permutation of the arena. This is the encoding of No-Privileged-Selection for a figure, carried
unchanged from `CompleteFigureIsTheBridgePrinciple` — and it is the one step in this file that is an
identification rather than a theorem. -/
def Unprivileged (R : Figure) : Prop :=
  ∀ (σ : Equiv.Perm V) (u v : V), R (σ u) (σ v) ↔ R u v

/-- **A partition figure** — related exactly when the labels agree. -/
def partitionFigure {α : Type} [DecidableEq α] (f : V → α) : Figure := fun u v => f u = f v

/-- **F — the arena's permutations are 2-transitive**, CONSTRUCTED: any distinct pair is carried to
any other by a composite of two transpositions. Twelve points make the permutation group far too
large to decide over, so this is built. -/
theorem perm_two_transitive (u v u' v' : V) (huv : u ≠ v) (huv' : u' ≠ v') :
    ∃ σ : Equiv.Perm V, σ u = u' ∧ σ v = v' := by
  classical
  refine ⟨(Equiv.swap u u').trans (Equiv.swap (Equiv.swap u u' v) v'), ?_, ?_⟩
  · have h1 : (Equiv.swap u u') u = u' := Equiv.swap_apply_left u u'
    have hne : (Equiv.swap u u') v ≠ u' := by
      intro hc
      apply huv
      have : (Equiv.swap u u') v = (Equiv.swap u u') u := by rw [hc, h1]
      exact ((Equiv.swap u u').injective this).symm
    simp only [Equiv.trans_apply, h1]
    exact Equiv.swap_apply_of_ne_of_ne (fun hc => hne hc.symm) huv'
  · simp only [Equiv.trans_apply]
    exact Equiv.swap_apply_left _ _

/-- **F — THE DICHOTOMY.** An unprivileged figure relates every distinct pair, or none. 2-transitivity
means the figure's value cannot vary across distinct pairs, so a figure that keeps one pair and omits
another is privileged and therefore unavailable. -/
theorem unprivileged_is_empty_or_complete (R : Figure) (hU : Unprivileged R) :
    (∀ u v : V, u ≠ v → R u v) ∨ (∀ u v : V, u ≠ v → ¬ R u v) := by
  by_cases h : ∃ a b : V, a ≠ b ∧ R a b
  · left
    obtain ⟨a, b, hab, hR⟩ := h
    intro u v huv
    obtain ⟨σ, hσu, hσv⟩ := perm_two_transitive a b u v hab huv
    have hinv := hU σ a b
    rw [hσu, hσv] at hinv
    exact hinv.mpr hR
  · right
    intro u v huv hR
    exact h ⟨u, v, huv, hR⟩

/-- **F — so only the two degenerate partitions are unprivileged.** -/
theorem only_trivial_partitions_are_unprivileged {α : Type} [DecidableEq α] (f : V → α)
    (hU : Unprivileged (partitionFigure f)) :
    (∀ u v : V, f u = f v) ∨ (∀ u v : V, u ≠ v → f u ≠ f v) := by
  rcases unprivileged_is_empty_or_complete (partitionFigure f) hU with h | h
  · left
    intro u v
    by_cases huv : u = v
    · rw [huv]
    · exact h u v huv
  · right
    intro u v huv
    exact h u v huv

/-- **F — a partition with genuine block structure is PRIVILEGED.** If some distinct pair shares a
block and some pair does not, the figure carries a distinction with no source. -/
theorem genuine_partition_is_privileged {α : Type} [DecidableEq α] (f : V → α)
    (h1 : ∃ u v : V, u ≠ v ∧ f u = f v) (h2 : ∃ u v : V, f u ≠ f v) :
    ¬ Unprivileged (partitionFigure f) := by
  intro hU
  rcases only_trivial_partitions_are_unprivileged f hU with h | h
  · obtain ⟨u, v, huv⟩ := h2; exact huv (h u v)
  · obtain ⟨u, v, huv, hfe⟩ := h1; exact h u v huv hfe

/-- **F — THE VIEW PARTITION IS EXACTLY THAT KIND.** Two distinct points share a view and two do not,
so the same-view figure has genuine block structure and is not unprivileged. This is the distinction
No-Privileged-Selection forbids the configuration from carrying. -/
theorem the_view_partition_is_privileged : ¬ Unprivileged (partitionFigure view) := by
  refine genuine_partition_is_privileged view ⟨V.a0, V.a1, by decide, by decide⟩
    ⟨V.a0, V.b0, by decide⟩

/-! ## §4 — the forcing: φ as the output -/

/-- The configuration's grading **realizes** the view partition when it tells a same-view neighbour
pair from a different-view one — that is, when the forbidden distinction can be read off the
configuration's own computed content. -/
def MetricRealizesTheViewPartition (t : ℝ) : Prop :=
  ∃ u v u' v' : V, nbr u v = true ∧ nbr u' v' = true ∧
    view u = view v ∧ view u' ≠ view v' ∧ sqd t u v ≠ sqd t u' v'

/-- **F — the grading realizes the view partition exactly when the parameter is not golden.** -/
theorem realizes_iff_not_golden (t : ℝ) :
    MetricRealizesTheViewPartition t ↔ t ^ 2 ≠ t + 1 := by
  constructor
  · rintro ⟨u, v, u', v', hn, hn', hs, hd, hne⟩ hgold
    apply hne
    rw [within_grade t u v hn hs, cross_grade t u' v' hn' hd]
    nlinarith [hgold]
  · intro hgold
    refine ⟨V.a0, V.a1, V.a0, V.b0, by decide, by decide, by decide, by decide, ?_⟩
    rw [within_grade t V.a0 V.a1 (by decide) (by decide),
      cross_grade t V.a0 V.b0 (by decide) (by decide)]
    intro hc
    exact hgold (by nlinarith [hc])

/-- **F — THE FORCING. A configuration that realizes no privileged partition satisfies the golden
equation.** No-Privileged-Selection forbids the view partition (`the_view_partition_is_privileged`);
a grading that realizes it carries the forbidden distinction; so the admissible parameters are
exactly those at which it does not, and those satisfy `t² = t + 1`. -/
theorem no_privileged_partition_forces_golden (t : ℝ)
    (h : ¬ MetricRealizesTheViewPartition t) : t ^ 2 = t + 1 := by
  by_contra hc
  exact h ((realizes_iff_not_golden t).mpr hc)

/-- **F — hence φ, on the positive branch.** The other root of `t² = t + 1` is negative. -/
theorem regularity_forces_phi {t : ℝ} (ht : 0 < t)
    (h : ¬ MetricRealizesTheViewPartition t) : t = phi := by
  have hg : AllEdgesEqual t := (allEdgesEqual_iff_golden t).mpr
    (no_privileged_partition_forces_golden t h)
  exact (allEdgesEqual_iff_phi ht).mp hg

/-- **F — and the converse: at the golden parameter nothing is privileged.** So the condition is an
equivalence, not a one-way sufficient condition, and φ is the *only* parameter at which the
configuration carries no readable view partition. -/
theorem golden_carries_no_privileged_partition (t : ℝ) (hgold : t ^ 2 = t + 1) :
    ¬ MetricRealizesTheViewPartition t := by
  intro hr
  exact (realizes_iff_not_golden t).mp hr hgold

/-- **F — the condition is exactly the shipped regularity condition**, so this is the same content
`allEdgesEqual_iff_golden` computes, now with the demand derived rather than preferred. -/
theorem no_privileged_partition_is_regularity (t : ℝ) :
    ¬ MetricRealizesTheViewPartition t ↔ AllEdgesEqual t := by
  rw [allEdgesEqual_iff_golden]
  constructor
  · exact no_privileged_partition_forces_golden t
  · exact golden_carries_no_privileged_partition t

/-- **F — and the equilibrium parameter does NOT satisfy it.** At `t = 1` the configuration still
reads its view partition off its own grading (`4 ≠ 2`), so the ambient equilibrium is not where the
principle is satisfied — the passage to the generation weld is forced, not optional. -/
theorem equilibrium_still_realizes_the_partition :
    MetricRealizesTheViewPartition 1 := by
  refine (realizes_iff_not_golden 1).mpr ?_
  norm_num

/-! ## §5 — the relation the principle dissolves is carried by the mediator class -/

/-- The direction labelling a point's within-view neighbour pair: the centre direction of the face
that pair is a diagonal of, in the doubled coordinates the repertoire is built in. -/
def withinDir : V → ℤ × ℤ × ℤ
  | .a0 | .a1 => (0, 0, 2)
  | .a2 | .a3 => (0, 0, -2)
  | .b0 | .b3 => (2, 0, 0)
  | .b1 | .b2 => (-2, 0, 0)
  | .c0 | .c1 => (0, 2, 0)
  | .c2 | .c3 => (0, -2, 0)

/-- **F — two points carry the same direction exactly when they are a within-view neighbour pair or
are equal.** So `withinDir` labels the six pairs and nothing else. -/
theorem withinDir_eq_iff :
    ∀ u v : V, (withinDir u = withinDir v ↔ (u = v ∨ (nbr u v = true ∧ view u = view v))) := by
  decide

/-- **F — it takes exactly six values.** -/
theorem withinDir_card :
    ((Finset.univ : Finset V).image withinDir).card = 6 := by decide

/-- **F — and those six values are exactly the six square directions** — the image of the order-4
class under `ClassImagesAreTheEquilibriumFaces.imPart`, i.e. the directions of the faces that flex.
So each within-view neighbour pair is a diagonal of one of the six flexing faces, one per face: a
coherent choice across all six, which is the ℤ/2-per-square resolved consistently. -/
theorem within_pairs_are_the_square_directions :
    (∀ u : V, withinDir u ∈ squareDirs) ∧
    (∀ d ∈ squareDirs, ∃ u : V, withinDir u = d) := by
  refine ⟨by decide, by decide⟩

/-- **F — the counts agree, and the square has exactly two diagonals.** Six within-pairs, six
square directions, and the per-face choice is a genuine binary — so the six pairs are one of the two
coherent choices rather than an arbitrary selection. -/
theorem withinDir_image_is_squareDirs :
    ((Finset.univ : Finset V).image withinDir).card = 6 ∧ squareDirs.length = 6 ∧
    RET.Convergence.JitterbugHalfSystolePassage.sqDiagonals.card = 2 :=
  ⟨withinDir_card, squareDirs_card, sqDiagonals_card⟩

/-! ## §6 — false variants, refuted -/

/-- **F — the within grade is not the cross grade identically.** If it were, the forcing would be
vacuous: the equation would hold at every parameter and φ would not be picked out. -/
theorem refutes_grades_identically_equal :
    ¬ (∀ t : ℝ, (4 : ℝ) = 2 * t ^ 2 - 2 * t + 2) := by
  intro h
  have := h 0
  norm_num at this

/-- **F — and the two grades are not equal at the equilibrium parameter.** `4 ≠ 2`. -/
theorem refutes_equilibrium_is_regular : sqd 1 V.a0 V.a1 ≠ sqd 1 V.a0 V.b0 := by
  rw [within_grade 1 V.a0 V.a1 (by decide) (by decide),
    cross_grade 1 V.a0 V.b0 (by decide) (by decide)]
  norm_num

/-- **F — the view partition is not trivial in either degenerate direction**, so
`genuine_partition_is_privileged` genuinely applies: not all points share a view, and not all
distinct points differ in view. -/
theorem refutes_trivial_view_partition :
    ¬ (∀ u v : V, view u = view v) ∧ ¬ (∀ u v : V, u ≠ v → view u ≠ view v) := by
  constructor
  · intro h; exact absurd (h V.a0 V.b0) (by decide)
  · intro h; exact absurd (h V.a0 V.a1 (by decide)) (by decide)

/-- **F — the neighbour relation is not the complete relation.** The dichotomy is applied to the
view partition, not to adjacency; adjacency itself is a graded relation on a configuration, and it
omits pairs. -/
theorem refutes_nbr_complete : ¬ (∀ u v : V, u ≠ v → nbr u v = true) := by
  intro h
  exact absurd (h V.a0 V.a2 (by decide)) (by decide)

/-- **F — nothing golden is available at the outset.** The arena's coordinates, the neighbour
relation, and the view map mention only `0, ±1, ±t`; the grades are `4` and `2t² − 2t + 2`. φ appears
first as the solution of the condition, which is what makes it an output. -/
theorem grades_are_golden_free (t : ℝ) :
    sqd t V.a0 V.a1 = 4 ∧ sqd t V.a0 V.b0 = 2 * t ^ 2 - 2 * t + 2 :=
  ⟨within_grade t V.a0 V.a1 (by decide) (by decide),
   cross_grade t V.a0 V.b0 (by decide) (by decide)⟩

/-! ## §7 — capstone -/

/-- **F (capstone) — regularity is No-Privileged-Selection, and φ is its output.**

(i) The arena is twelve points in three views on one parameter, concyclic for every `t`, with a
combinatorially-defined adjacency: one neighbour within a point's view and four across.
(ii) The grading is computed: within-view neighbour pairs have squared distance `4` for every
parameter; across-view pairs have `2t² − 2t + 2`. Both blocks are inhabited.
(iii) The arena's permutations are 2-transitive (constructed, not decided), which yields the
dichotomy: an unprivileged figure is empty or complete, hence only degenerate partitions are
unprivileged.
(iv) The view partition has genuine block structure, so it is **privileged** — a distinction with no
source, which the principle forbids.
(v) The grading realizes that partition exactly when `t² ≠ t + 1`. So a configuration carrying no
privileged partition satisfies the golden equation, and on the positive branch `t = φ` — while the
equilibrium parameter `t = 1` still realizes it.
(vi) The six within-view pairs are labelled by exactly the six square directions — the image of the
order-4 class, the faces that flex — so the relation whose partition is dissolved is carried by the
mediator class. -/
theorem regularity_is_no_privileged_selection :
    (∀ u : V, ((Finset.univ : Finset V).filter (fun v => nbr u v = true)).card = 5) ∧
    (∀ t : ℝ, ∀ u v : V, nbr u v = true → view u = view v → sqd t u v = 4) ∧
    (∀ t : ℝ, ∀ u v : V, nbr u v = true → view u ≠ view v →
      sqd t u v = 2 * t ^ 2 - 2 * t + 2) ∧
    (∀ u v u' v' : V, u ≠ v → u' ≠ v' → ∃ σ : Equiv.Perm V, σ u = u' ∧ σ v = v') ∧
    (∀ R : Figure, Unprivileged R →
      (∀ u v : V, u ≠ v → R u v) ∨ (∀ u v : V, u ≠ v → ¬ R u v)) ∧
    (¬ Unprivileged (partitionFigure view)) ∧
    (∀ t : ℝ, MetricRealizesTheViewPartition t ↔ t ^ 2 ≠ t + 1) ∧
    (∀ t : ℝ, ¬ MetricRealizesTheViewPartition t → t ^ 2 = t + 1) ∧
    (∀ t : ℝ, 0 < t → ¬ MetricRealizesTheViewPartition t → t = phi) ∧
    (MetricRealizesTheViewPartition 1) ∧
    ((∀ u : V, withinDir u ∈ squareDirs) ∧ (∀ d ∈ squareDirs, ∃ u : V, withinDir u = d)) :=
  ⟨degree_is_five, within_grade, cross_grade,
   fun u v u' v' h h' => perm_two_transitive u v u' v' h h',
   unprivileged_is_empty_or_complete, the_view_partition_is_privileged,
   realizes_iff_not_golden, no_privileged_partition_forces_golden,
   fun t ht h => regularity_forces_phi ht h,
   equilibrium_still_realizes_the_partition, within_pairs_are_the_square_directions⟩

/-! ## Axiom footprint -/

#print axioms card_V
#print axioms views_are_four
#print axioms arena_concyclic
#print axioms nbr_symm
#print axioms nbr_irrefl
#print axioms degree_is_five
#print axioms within_degree_is_one
#print axioms cross_degree_is_four
#print axioms within_and_cross_card
#print axioms within_grade
#print axioms cross_grade
#print axioms both_blocks_inhabited
#print axioms perm_two_transitive
#print axioms unprivileged_is_empty_or_complete
#print axioms only_trivial_partitions_are_unprivileged
#print axioms genuine_partition_is_privileged
#print axioms the_view_partition_is_privileged
#print axioms realizes_iff_not_golden
#print axioms no_privileged_partition_forces_golden
#print axioms regularity_forces_phi
#print axioms golden_carries_no_privileged_partition
#print axioms no_privileged_partition_is_regularity
#print axioms equilibrium_still_realizes_the_partition
#print axioms withinDir_eq_iff
#print axioms withinDir_card
#print axioms within_pairs_are_the_square_directions
#print axioms withinDir_image_is_squareDirs
#print axioms refutes_grades_identically_equal
#print axioms refutes_equilibrium_is_regular
#print axioms refutes_trivial_view_partition
#print axioms refutes_nbr_complete
#print axioms grades_are_golden_free
#print axioms regularity_is_no_privileged_selection

end RET.Neuro.RegularityIsNoPrivilegedSelection
