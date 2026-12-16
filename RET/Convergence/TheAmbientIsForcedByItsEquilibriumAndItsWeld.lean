/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheAmbientIsForcedByItsEquilibriumAndItsWeld — the depth-3 doubling's steps carried on the two
  legs give twelve points in vector equilibrium; every reading scales a point's two steps inversely,
  and equilibrium under a reading is the legs read alike, the pair's collapse at `±1`, which read from
  outside is the identity and the leg swap; regularity on a leg forces `φ` on the other; and the
  ambient carries the cube and the octahedron as the two exchanges of vertex and face

## §1 — the steps and the signed steps

The three steps are the depth-3 doubling's weight-one addresses (`TrinaryIsTheDepthTwoBitAddress.
the_steps_are_the_singletons`), indexed by their doubling (`step`). A **signed step** is a step carried
on one of the two legs: on the forward leg it is the step, on the return leg its negative (`sunit`). The
real unit is the null address (`one`, `null_address_is_the_real_unit`).

## §2 — composing within

A composite is **at the ambient** when it is the real unit or its negative (`AtAmbient`). Two signed steps
**compose within** when their composite is not at the ambient (`ComposeWithin`).

* A step's two legs compose to the real unit, and a step on one leg composed with itself to its negative
  (`a_steps_two_legs_compose_to_the_real_unit`, `a_signed_step_twice_is_the_half_turn`).
* Two signed steps compose within exactly when they are distinct steps (`composeWithin_iff_distinct`),
  and exactly when they anticommute (`composeWithin_iff_anticommute`).

## §3 — the two-step content

A **point** is a carrying of the steps on legs with exactly one step absent (`Point`). Its present signed
steps are two and compose within (`present_card`, `present_compose_within`), every pair of signed steps
composing within is the present pair of exactly one point (`each_composing_pair_is_one_point`), and there
are twelve points (`card_point`). Two points **relate** when they are distinct and their present signed
steps together are three, pairwise composing within (`Relate`); each point relates to four
(`each_point_relates_to_four`).

## §4 — the extent

The doubling's pairing of two steps is the real part of the one times the other's conjugate (`pairing`):
`1` on a step with itself, `0` on distinct steps (`pairing_eq`). The extent of a weighting of the steps is
the pairing summed against it (`extent`), which is the sum of the squared weights (`extent_eq_sum_sq`).

## §5 — the orientation

On distinct steps the three-way product is `±` one value (`orientation_two_valued`); a cyclic rotation
keeps it (`orientation_cyclic`) and an exchange of two negates it (`orientation_alternates`). The two
values are carried on the two legs (`orientValue`), and for each leg every step has exactly one successor
(`next`, `next_spec`, `next_unique`).

## §6 — the source route

Weighting each present step by its leg's sign (`unitWeight`), every point's radial extent and every
relating pair's connective extent are both `2` (`vector_equilibrium`).

## §7 — the legs are read inversely

A leg's advance is the degree its step adds on the return loop (`legAdvance`,
`legAdvance_is_the_degree`), and the two legs' advances cancel (`the_legs_advances_cancel`), as the
closure advances nothing (`the_closure_advances_nothing`). So every reading carries them to scales
whose product is `1` (`the_legs_are_read_inversely`).

## §8 — the within presentation

A point's two present steps are the successors of its absent step on the two legs' orientations
(`the_legs_successors_are_the_other_two`, `the_present_steps_are_the_two_legs_successors`). A reading
weights each by the scale of its own leg's advance (`weightR`); the weighting does not depend on which
leg is named first (`weightR_leg_independent`). With `x`, `y` the two legs' scales:

* radial extent is `x² + y²` (`radial_extent`), the trace of `x²` (`radial_extent_is_the_trace`);
* connective extent is `2x² − 2 + 2y²` (`connective_extent`);
* so equilibrium holds exactly when `x = y` (`equilibrium_iff_read_alike`), exactly when `x = x⁻¹`,
  `x² = 1`, `x = 1` or `x = −1` (`equilibrium_iff_collapse`).

## §9 — the outside presentation and the weld

The leg swap on the points carries every present step on its other leg (`swapLegs`); it is an
involution with no fixed point (`swapLegs_involutive`). At scale `1` a reading's weighting is every
point's unit weighting, and at scale `−1` the unit weighting of every point's leg swap
(`the_weld_read_from_outside`). Exchanging the legs is reading the advance reversed
(`revReading`, `the_legs_exchange_is_the_reversed_reading`), and a reading and its reversal read every
point alike exactly where the two scales are alike (`the_legs_agree_iff`). Assembled with §6 as
`the_ambient_is_forced_twice`.

**Regularity.** Two points opposite at a leg's successor step are `4x²` apart (`opposite_extent`). Every
relating pair being that far apart (`Regular`) is exactly the golden equation on the other leg's squared
scale, and so exactly that squared scale being `φ` (`regular_iff_golden`); on the reversed reading the
leg's own squared scale is `φ` (`regular_rev_iff`).

## §10 — the two face families

A **signed triple** carries each step on a leg; its steps compose within pairwise and its three-way
product is not zero (`a_triple_composes_and_generates`). The **two-way product** of the two steps other
than `k` squares to the real unit's negative and has order four (`quarter_sq`); starting from a signed
step composing within with `k`, it runs through the four signed steps composing within with `k` and
back, two applications reaching the other leg (`the_square_is_the_quarter_turns_orbit`), keeping that
set (`the_quarter_turn_keeps_the_link`); the two steps in the other order turn it back
(`the_reverse_order_turns_back`); and those four are the partners of a signed step in the points around
it (`the_square_around_a_is_its_link`).

A signed triple carries three points and a signed step four (`triangle_card`, `square_card`); every point
lies on two of each (`each_point_on_two_of_each`); two points relate exactly when they are distinct
points of one signed triple (`relate_iff_one_triangle`); every relating pair borders exactly one of each
(`each_relating_pair_borders_one_of_each`). The counts are `12` points, `24` relating pairs and `8 + 6`
triples and signed steps (`the_ambient_counts`).

## §11 — the two exchanges of vertex and face

* Vertices the signed triples, edges the points, faces the signed steps: two vertices share a point
  exactly when they differ on one step's leg (`cube_joined_iff`); every edge has two vertices and
  borders two faces (`the_untwisted_reading_closes`).
* Vertices the signed steps, edges the points, faces the signed triples: two vertices are a point's
  present pair exactly when they compose within (`octa_joined_iff`); every edge has two vertices and
  borders two faces (`the_twisted_reading_closes`).
* The two have the same incidences with vertex and face exchanged
  (`the_leg_switch_exchanges_vertex_and_face`).

## §12 — shadows

The counts agree with the shipped `Platonic.cube`, `Platonic.octa` and `cubocta` records
(`the_shadows_agree`). With `t` the return leg's squared scale, the extents are the leg's squared scale
times the shipped twelve-point family's circumradius², cross distance² and short side² at `t`, and
regularity is its all-edges-equal condition at `t`
(`the_twelve_point_family_is_the_within_presentation`). No step above uses either.

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TrinaryIsTheDepthTwoBitAddress
import RET.Philosophy.TheTwoLegsAreTheMinimalBinary
import RET.Convergence.TheLegsForceTheDoubling
import RET.Convergence.JitterbugHalfSystolePassage
import RET.Convergence.GPNStrongIntegerBase
import RET.Convergence.RadialBinaryCollapseIsTheTraceBoundary
import RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
import RET.Convergence.GoldenThreeRouteConvergence
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheAmbientIsForcedByItsEquilibriumAndItsWeld

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  (OO HH CC CD e1 e2 eL conj)
open RET.Convergence.TrinaryIsTheDepthTwoBitAddress (addr3 addrOf realUnit)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)
open RET.Convergence.TheLegsForceTheDoubling (legSwap legSwap_involutive)

/-- The three-way product. -/
abbrev threeWay (x y z : OO) : OO :=
  RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator x y z

/-! ## §1 — the steps and the signed steps -/

/-- The **steps**: the weight-one depth-3 addresses, indexed by their doubling. -/
def step : Fin 3 → OO := ![addr3 false false true, addr3 false true false, addr3 true false false]

/-- **F (re-exported) — they are the construction's own steps.** -/
theorem the_steps_are_the_doublings_steps : step 0 = e1 ∧ step 1 = e2 ∧ step 2 = eL :=
  RET.Convergence.TrinaryIsTheDepthTwoBitAddress.the_steps_are_the_singletons

/-- The **real unit**: the null depth-3 address. -/
def one : OO := addr3 false false false

/-- **F — it is the depth-2 real unit, the null address, in the old half.** -/
theorem one_is_the_null_address : one = ⟨addrOf (false, false), 0⟩ ∧ addrOf (false, false) = realUnit :=
  ⟨by decide, RET.Convergence.TrinaryIsTheDepthTwoBitAddress.null_address_is_the_real_unit⟩

/-- A **signed step**: a step carried on one of the two legs. -/
abbrev SignedStep : Type := Fin 3 × Leg

/-- Its unit: the step on the forward leg, its negative on the return leg. -/
def sunit : SignedStep → OO
  | (k, .forward) => step k
  | (k, .back) => -step k

/-! ## §2 — composing within -/

/-- A composite is **at the ambient** when it is the real unit or its negative. -/
def AtAmbient (x : OO) : Prop := x = one ∨ x = -one

instance (x : OO) : Decidable (AtAmbient x) := by unfold AtAmbient; infer_instance

/-- Two signed steps **compose within** when their composite is not at the ambient. -/
def ComposeWithin (a b : SignedStep) : Prop := ¬ AtAmbient (sunit a * sunit b)

instance (a b : SignedStep) : Decidable (ComposeWithin a b) := by
  unfold ComposeWithin; infer_instance

/-- **F — a step's two legs compose to the real unit.** -/
theorem a_steps_two_legs_compose_to_the_real_unit (k : Fin 3) :
    sunit (k, .forward) * sunit (k, .back) = one ∧ sunit (k, .back) * sunit (k, .forward) = one := by
  revert k; decide

/-- **F — a signed step composed with itself is the real unit's negative.** -/
theorem a_signed_step_twice_is_the_half_turn (a : SignedStep) : sunit a * sunit a = -one := by
  revert a; decide

/-- **F — TWO SIGNED STEPS COMPOSE WITHIN EXACTLY WHEN THEY ARE DISTINCT STEPS.** -/
theorem composeWithin_iff_distinct (a b : SignedStep) : ComposeWithin a b ↔ a.1 ≠ b.1 := by
  revert a b; decide

/-- **F — AND EXACTLY WHEN THEY ANTICOMMUTE.** -/
theorem composeWithin_iff_anticommute (a b : SignedStep) :
    ComposeWithin a b ↔ sunit a * sunit b = -(sunit b * sunit a) := by
  revert a b; decide

/-! ## §3 — the two-step content -/

/-- A **point**: each step carried on a leg or absent, with exactly one step absent. -/
abbrev Point : Type :=
  {P : Fin 3 → Option Leg // (Finset.univ.filter (fun k => P k = none)).card = 1}

/-- A point's **present** signed steps. -/
def present (P : Point) : Finset SignedStep := Finset.univ.filter (fun a => P.1 a.1 = some a.2)

/-- **F — a point has two present signed steps.** -/
theorem present_card (P : Point) : (present P).card = 2 := by
  revert P; decide

/-- **F — and they compose within.** -/
theorem present_compose_within (P : Point) :
    ∀ a ∈ present P, ∀ b ∈ present P, a ≠ b → ComposeWithin a b := by
  simp only [composeWithin_iff_distinct]
  revert P; decide

/-- **F — EACH PAIR OF SIGNED STEPS COMPOSING WITHIN IS THE PRESENT PAIR OF EXACTLY ONE POINT.** -/
theorem each_composing_pair_is_one_point (a b : SignedStep) (h : ComposeWithin a b) :
    ∃! P : Point, present P = {a, b} := by
  rw [composeWithin_iff_distinct] at h
  have hc : (Finset.univ.filter (fun P : Point => present P = {a, b})).card = 1 := by
    revert a b; decide
  obtain ⟨P, hP⟩ := Finset.card_eq_one.mp hc
  refine ⟨P, ?_, fun Q hQ => ?_⟩
  · have : P ∈ Finset.univ.filter (fun P : Point => present P = {a, b}) := by rw [hP]; simp
    simpa using this
  · have : Q ∈ Finset.univ.filter (fun P : Point => present P = {a, b}) := by simpa using hQ
    rw [hP] at this
    simpa using this

/-- **F — there are twelve points.** -/
theorem card_point : Fintype.card Point = 12 := by decide

/-- Two points **relate** when they are distinct and their present signed steps together are three,
pairwise composing within. -/
def Relate (P Q : Point) : Prop :=
  P ≠ Q ∧ (present P ∪ present Q).card = 3 ∧
    ∀ a ∈ present P ∪ present Q, ∀ b ∈ present P ∪ present Q, a ≠ b → ComposeWithin a b

/-- The same, with composing within read as distinct steps. -/
def RelateSteps (P Q : Point) : Prop :=
  P ≠ Q ∧ (present P ∪ present Q).card = 3 ∧
    ∀ a ∈ present P ∪ present Q, ∀ b ∈ present P ∪ present Q, a ≠ b → a.1 ≠ b.1

instance (P Q : Point) : Decidable (RelateSteps P Q) := by unfold RelateSteps; infer_instance

theorem relate_iff (P Q : Point) : Relate P Q ↔ RelateSteps P Q := by
  simp only [Relate, RelateSteps, composeWithin_iff_distinct]

instance (P Q : Point) : Decidable (Relate P Q) := decidable_of_iff _ (relate_iff P Q).symm

/-- **F — relating is symmetric.** -/
theorem relate_symm (P Q : Point) : Relate P Q → Relate Q P := by
  rw [relate_iff, relate_iff]; revert P Q; decide

/-- **F — each point relates to four.** -/
theorem each_point_relates_to_four (P : Point) :
    (Finset.univ.filter (fun Q => Relate P Q)).card = 4 := by
  simp only [relate_iff]; revert P; decide

/-! ## §4 — the extent -/

/-- The doubling's **pairing** of two steps: the real part of the one times the other's conjugate. -/
def pairing (k l : Fin 3) : ℤ := (step k * conj (step l)).re.re.re

/-- **F — the pairing is `1` on a step with itself and `0` on distinct steps.** -/
theorem pairing_eq (k l : Fin 3) : pairing k l = if k = l then 1 else 0 := by
  revert k l; decide

/-- The **extent** of a weighting of the steps: the pairing summed against it. -/
noncomputable def extent (c : Fin 3 → ℝ) : ℝ := ∑ k, ∑ l, (pairing k l : ℝ) * c k * c l

/-- **F — the extent is the sum of the squared weights.** -/
theorem extent_eq_sum_sq (c : Fin 3 → ℝ) : extent c = ∑ k, c k ^ 2 := by
  unfold extent
  simp only [Fin.sum_univ_three, pairing_eq]
  norm_num [Fin.ext_iff]
  ring

/-! ## §5 — the orientation -/

/-- The three-way product of the steps in their doubling order. -/
def A : OO := threeWay (step 0) (step 1) (step 2)

/-- **F — on distinct steps the three-way product is `± A`.** -/
theorem orientation_two_valued (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    threeWay (step a) (step b) (step c) = A ∨ threeWay (step a) (step b) (step c) = -A := by
  revert a b c; decide

/-- **F — a cyclic rotation keeps it.** -/
theorem orientation_cyclic (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    threeWay (step b) (step c) (step a) = threeWay (step a) (step b) (step c) := by
  revert a b c; decide

/-- **F — an exchange of two negates it.** -/
theorem orientation_alternates (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    threeWay (step b) (step a) (step c) = -threeWay (step a) (step b) (step c) := by
  revert a b c; decide

/-- **F — and `A` is not its own negative**, so the two values are two. -/
theorem A_ne_neg_A : A ≠ -A := by decide

/-- The value each leg carries. -/
def orientValue : Leg → OO
  | .forward => A
  | .back => -A

/-- The third of two distinct steps. -/
def third (a b : Fin 3) : Fin 3 := if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

/-- The **successor** of a step on a leg's orientation: the step `b` whose three-way product with `a`
and the third is the leg's value. -/
def next (o : Leg) (a : Fin 3) : Fin 3 :=
  if threeWay (step a) (step (a + 1)) (step (third a (a + 1))) = orientValue o then a + 1 else a + 2

/-- **F — the successor is another step, and its three-way product is the leg's value.** -/
theorem next_spec (o : Leg) (a : Fin 3) :
    next o a ≠ a ∧ threeWay (step a) (step (next o a)) (step (third a (next o a))) = orientValue o := by
  revert o a; decide

/-- **F — and it is the only such step.** -/
theorem next_unique (o : Leg) (a b : Fin 3) (hab : b ≠ a)
    (h : threeWay (step a) (step b) (step (third a b)) = orientValue o) : b = next o a := by
  revert o a b; decide

/-! ## §6 — the source route: vector equilibrium -/

/-- A point's **absent** step. -/
def absent (P : Point) : Fin 3 := if P.1 0 = none then 0 else if P.1 1 = none then 1 else 2

/-- The sign a leg carries. -/
def legSign : Leg → ℤ
  | .forward => 1
  | .back => -1

/-- A point's **unit weighting**: each present step its leg's sign, the absent step `0`. -/
def unitWeight (P : Point) (k : Fin 3) : ℤ :=
  match P.1 k with
  | none => 0
  | some l => legSign l

/-- **F — some pair relates.** -/
theorem some_pair_relates : ∃ P Q : Point, Relate P Q := by
  have h : ∃ P Q : Point, RelateSteps P Q := by decide
  obtain ⟨P, Q, hPQ⟩ := h
  exact ⟨P, Q, (relate_iff P Q).mpr hPQ⟩

theorem unit_radial_sum (P : Point) : ∑ k, unitWeight P k ^ 2 = 2 := by
  revert P; decide

theorem unit_connective_sum (P Q : Point) (h : Relate P Q) :
    ∑ k, (unitWeight P k - unitWeight Q k) ^ 2 = 2 := by
  rw [relate_iff] at h; revert P Q; decide

/-- **F — VECTOR EQUILIBRIUM.** Every point's radial extent and every relating pair's connective extent
are both `2`. -/
theorem vector_equilibrium (P Q : Point) (h : Relate P Q) :
    extent (fun k => (unitWeight P k : ℝ)) = 2 ∧
    extent (fun k => (unitWeight P k : ℝ) - unitWeight Q k) = 2 := by
  constructor
  · rw [extent_eq_sum_sq]
    have := unit_radial_sum P
    exact_mod_cast this
  · rw [extent_eq_sum_sq]
    have := unit_connective_sum P Q h
    exact_mod_cast this

/-! ## §7 — the legs are read inversely -/

open RET.Convergence.GPNStrongReturnFlow (GenC ReturnRel)
open RET.Convergence.GPNStrongIntegerBase (degree degree_fwd degree_ret degree_respects)
open RET.Convergence.SevenCouplingTower (TowerLevel)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (Reading)

/-- A leg's **advance**: the degree its step adds on the return loop. -/
def legAdvance : Leg → ℤ
  | .forward => 1
  | .back => -1

/-- **F — the advances are the return loop's own degrees**: a forward step adds `legAdvance forward`, a
return step `legAdvance back`. -/
theorem legAdvance_is_the_degree {α : Type} (L : TowerLevel) (x : GenC α) :
    legAdvance .forward = degree (GenC.fwd L x) - degree x ∧
    legAdvance .back = degree (GenC.ret L x) - degree x := by
  rw [degree_fwd, degree_ret]; exact ⟨by simp [legAdvance], by simp [legAdvance]⟩

/-- **F (re-exported) — the closure advances nothing.** -/
theorem the_closure_advances_nothing {α : Type} (L : TowerLevel) (x : GenC α) :
    degree (GenC.fwd L (GenC.ret L x)) = degree x :=
  degree_respects (ReturnRel.close L x)

/-- **F — so the two legs' advances cancel.** -/
theorem the_legs_advances_cancel (l : Leg) : legAdvance l + legAdvance (legSwap l) = 0 := by
  cases l <;> rfl

/-- **F — THE LEGS ARE READ INVERSELY.** Every reading carries the two legs' advances to scales whose
product is `1`. -/
theorem the_legs_are_read_inversely (R : Reading ℤ ℝ) (l : Leg) :
    R.read (legAdvance l) * R.read (legAdvance (legSwap l)) = 1 := by
  rw [← R.compose, the_legs_advances_cancel, R.identity]

/-! ## §8 — the within presentation -/

/-- **F — the two legs' orientations give each step the two other steps as successors.** -/
theorem the_legs_successors_are_the_other_two (o : Leg) (a : Fin 3) :
    next (legSwap o) a ≠ next o a ∧ next (legSwap o) a ≠ a ∧ next o a ≠ a := by
  revert o a; decide

/-- A point's present step, as `(a, b)`: the leg's sign `a` if it is the absent step's successor on the
leg `o`'s orientation, the leg's sign `b` if on the other leg's. -/
def weightPoly (o : Leg) (P : Point) (k : Fin 3) : ℤ × ℤ :=
  match P.1 k with
  | none => (0, 0)
  | some l => if k = next o (absent P) then (legSign l, 0) else (0, legSign l)

/-- **F — a point's two present steps are the successors of its absent step on the two legs'
orientations.** -/
theorem the_present_steps_are_the_two_legs_successors (o : Leg) (P : Point) :
    P.1 (next o (absent P)) ≠ none ∧ P.1 (next (legSwap o) (absent P)) ≠ none ∧
    P.1 (absent P) = none := by
  revert o P; decide

/-- **F — exchanging the legs exchanges a point's two parts.** -/
theorem weightPoly_legSwap (o : Leg) (P : Point) (k : Fin 3) :
    weightPoly (legSwap o) P k = ((weightPoly o P k).2, (weightPoly o P k).1) := by
  revert o P k; decide

/-- **The weighting by a reading**: each present step scaled by the reading of the advance of the leg
whose successor it is. -/
def weightR (R : Reading ℤ ℝ) (o : Leg) (P : Point) (k : Fin 3) : ℝ :=
  (weightPoly o P k).1 * R.read (legAdvance o) + (weightPoly o P k).2 * R.read (legAdvance (legSwap o))

/-- The squared extent of a two-part weighting, as coefficients of `x², xy, y²`. -/
def sqPoly (c : Fin 3 → ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (∑ k, (c k).1 ^ 2, ∑ k, 2 * (c k).1 * (c k).2, ∑ k, (c k).2 ^ 2)

theorem extent_poly (c : Fin 3 → ℤ × ℤ) (x y : ℝ) :
    extent (fun k => (c k).1 * x + (c k).2 * y) =
      (sqPoly c).1 * x ^ 2 + (sqPoly c).2.1 * (x * y) + (sqPoly c).2.2 * y ^ 2 := by
  rw [extent_eq_sum_sq]
  simp only [sqPoly, Fin.sum_univ_three]
  push_cast
  ring

theorem radial_poly (o : Leg) (P : Point) : sqPoly (weightPoly o P) = (1, 0, 1) := by
  revert o P; decide

theorem connective_poly (o : Leg) (P Q : Point) (h : Relate P Q) :
    sqPoly (fun k => weightPoly o P k - weightPoly o Q k) = (2, -2, 2) := by
  rw [relate_iff] at h
  revert o P Q; decide

/-- **F — RADIAL EXTENT**: a point's is `x² + y²`, the two legs' scales squared. -/
theorem radial_extent (R : Reading ℤ ℝ) (o : Leg) (P : Point) :
    extent (weightR R o P) =
      R.read (legAdvance o) ^ 2 + R.read (legAdvance (legSwap o)) ^ 2 := by
  have h := extent_poly (weightPoly o P) (R.read (legAdvance o)) (R.read (legAdvance (legSwap o)))
  rw [radial_poly] at h
  have hw : weightR R o P = fun k => ((weightPoly o P k).1 : ℝ) * R.read (legAdvance o) +
      (weightPoly o P k).2 * R.read (legAdvance (legSwap o)) := rfl
  rw [hw, h]; push_cast; ring

/-- **F — CONNECTIVE EXTENT**: a relating pair's is `2x² − 2 + 2y²`. -/
theorem connective_extent (R : Reading ℤ ℝ) (o : Leg) (P Q : Point) (h : Relate P Q) :
    extent (fun k => weightR R o P k - weightR R o Q k) =
      2 * R.read (legAdvance o) ^ 2 - 2 + 2 * R.read (legAdvance (legSwap o)) ^ 2 := by
  have e := extent_poly (fun k => weightPoly o P k - weightPoly o Q k)
    (R.read (legAdvance o)) (R.read (legAdvance (legSwap o)))
  rw [connective_poly o P Q h, the_legs_are_read_inversely] at e
  have hfun : (fun k => weightR R o P k - weightR R o Q k) =
      fun k => (((fun k => weightPoly o P k - weightPoly o Q k) k).1 : ℝ) * R.read (legAdvance o) +
        (((fun k => weightPoly o P k - weightPoly o Q k) k).2 : ℝ) *
          R.read (legAdvance (legSwap o)) := by
    funext k
    simp only [weightR, Prod.fst_sub, Prod.snd_sub]
    push_cast; ring
  rw [hfun, e]; push_cast; ring

/-- **Equilibrium** under a reading: radial extent equals connective extent for every relating pair. -/
def Equilibrium (R : Reading ℤ ℝ) (o : Leg) : Prop :=
  ∀ P Q : Point, Relate P Q →
    extent (weightR R o P) = extent (fun k => weightR R o P k - weightR R o Q k)

/-- **F — EQUILIBRIUM IS THE LEGS READ ALIKE**: `x = y`. -/
theorem equilibrium_iff_read_alike (R : Reading ℤ ℝ) (o : Leg) :
    Equilibrium R o ↔ R.read (legAdvance o) = R.read (legAdvance (legSwap o)) := by
  have hxy := the_legs_are_read_inversely R o
  constructor
  · intro h
    obtain ⟨P, Q, hPQ⟩ := some_pair_relates
    have e := h P Q hPQ
    rw [radial_extent, connective_extent R o P Q hPQ] at e
    nlinarith [sq_nonneg (R.read (legAdvance o) - R.read (legAdvance (legSwap o)))]
  · intro hxy' P Q hPQ
    rw [radial_extent, connective_extent R o P Q hPQ, ← hxy']
    rw [← hxy'] at hxy
    nlinarith [hxy]

/-- **F — WHICH IS THE PAIR'S COLLAPSE**: the leg's scale is its own inverse, its square is `1`, and it
is `1` or `−1`. -/
theorem equilibrium_iff_collapse (R : Reading ℤ ℝ) (o : Leg) :
    (Equilibrium R o ↔ R.read (legAdvance o) = (R.read (legAdvance o))⁻¹) ∧
    (Equilibrium R o ↔ R.read (legAdvance o) ^ 2 = 1) ∧
    (Equilibrium R o ↔ R.read (legAdvance o) = 1 ∨ R.read (legAdvance o) = -1) := by
  have hxy := the_legs_are_read_inversely R o
  have hx : R.read (legAdvance o) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hxy; exact zero_ne_one hxy
  have hinv : R.read (legAdvance (legSwap o)) = (R.read (legAdvance o))⁻¹ :=
    (eq_inv_of_mul_eq_one_right hxy)
  have h1 : Equilibrium R o ↔ R.read (legAdvance o) = (R.read (legAdvance o))⁻¹ := by
    rw [equilibrium_iff_read_alike, hinv]
  have h2 : Equilibrium R o ↔ R.read (legAdvance o) ^ 2 = 1 := by
    rw [h1]; exact RET.Convergence.RadialBinaryCollapseIsTheTraceBoundary.collapse_iff_sq_one hx
  refine ⟨h1, h2, ?_⟩
  rw [h2]
  constructor
  · intro h
    have : (R.read (legAdvance o) - 1) * (R.read (legAdvance o) + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h' | h'
    · left; linarith
    · right; linarith
  · rintro (h | h) <;> rw [h] <;> norm_num

/-- **F — and radial extent is the trace of the pair the two legs' scales square to.** -/
theorem radial_extent_is_the_trace (R : Reading ℤ ℝ) (o : Leg) (P : Point) :
    extent (weightR R o P) =
      RET.Convergence.RadialBinaryCollapseIsTheTraceBoundary.traceOf (R.read (legAdvance o) ^ 2) := by
  have hxy := the_legs_are_read_inversely R o
  have hinv : R.read (legAdvance (legSwap o)) = (R.read (legAdvance o))⁻¹ :=
    eq_inv_of_mul_eq_one_right hxy
  rw [radial_extent, hinv]
  simp [RET.Convergence.RadialBinaryCollapseIsTheTraceBoundary.traceOf, inv_pow]

/-! ## §9 — the outside presentation, and the weld -/

/-- **The leg swap on the ambient**: every present step carried on its other leg. -/
def swapLegs (P : Point) : Point :=
  ⟨fun k => (P.1 k).map legSwap, by
    have h : (Finset.univ.filter (fun k => (P.1 k).map legSwap = none)) =
        Finset.univ.filter (fun k => P.1 k = none) := by
      ext k; simp
    rw [h]; exact P.2⟩

/-- **F — the leg swap is an involution with no fixed point.** -/
theorem swapLegs_involutive (P : Point) : swapLegs (swapLegs P) = P ∧ swapLegs P ≠ P := by
  revert P; decide

/-- **F — it negates the unit weighting.** -/
theorem unitWeight_swapLegs (P : Point) (k : Fin 3) : unitWeight (swapLegs P) k = -unitWeight P k := by
  revert P k; decide

theorem weightPoly_sum (o : Leg) (P : Point) (k : Fin 3) :
    (weightPoly o P k).1 + (weightPoly o P k).2 = unitWeight P k := by
  revert o P k; decide

/-- **F — THE WELD'S TWO MODES, READ FROM OUTSIDE.** Where the legs are read alike, at scale `1` the
reading's weighting is every point's unit weighting — the identity — and at scale `−1` it is the unit
weighting of every point's leg swap. -/
theorem the_weld_read_from_outside (R : Reading ℤ ℝ) (o : Leg) :
    (R.read (legAdvance o) = 1 → ∀ P : Point, weightR R o P = fun k => (unitWeight P k : ℝ)) ∧
    (R.read (legAdvance o) = -1 →
      ∀ P : Point, weightR R o P = fun k => (unitWeight (swapLegs P) k : ℝ)) := by
  have hxy := the_legs_are_read_inversely R o
  constructor
  · intro h P
    have hy : R.read (legAdvance (legSwap o)) = 1 := by rw [h, one_mul] at hxy; exact hxy
    funext k
    simp only [weightR, h, hy, mul_one]
    exact_mod_cast weightPoly_sum o P k
  · intro h P
    have hy : R.read (legAdvance (legSwap o)) = -1 := by rw [h] at hxy; linarith
    funext k
    simp only [weightR, h, hy, unitWeight_swapLegs]
    have := weightPoly_sum o P k
    push_cast; rw [← this]; push_cast; ring

/-- The **reversed reading**: the reading of the reversed advance. -/
def revReading (R : Reading ℤ ℝ) : Reading ℤ ℝ where
  read n := R.read (-n)
  identity := by simp [R.identity]
  compose s t := by rw [neg_add, R.compose]

/-- **F — the weighting does not depend on which leg is named first**: each present step is read by its
own leg's advance either way. -/
theorem weightR_leg_independent (R : Reading ℤ ℝ) (o : Leg) (P : Point) :
    weightR R (legSwap o) P = weightR R o P := by
  funext k
  have h2 : legSwap (legSwap o) = o := legSwap_involutive o
  simp only [weightR, weightPoly_legSwap, h2]
  ring

/-- **F — EXCHANGING THE LEGS IS READING THE ADVANCE REVERSED**: the reversed reading gives each leg the
other leg's scale, exchanging expansion with collapse. -/
theorem the_legs_exchange_is_the_reversed_reading (R : Reading ℤ ℝ) (l : Leg) :
    (revReading R).read (legAdvance l) = R.read (legAdvance (legSwap l)) := by
  cases l <;> rfl

theorem weightPoly_at_next (o : Leg) (P : Point) :
    weightPoly o P (next o (absent P)) = (1, 0) ∨ weightPoly o P (next o (absent P)) = (-1, 0) := by
  revert o P; decide

/-- **F — THE WELD**: a reading and its reversal read every point alike exactly where the two legs'
scales are alike. -/
theorem the_legs_agree_iff (R : Reading ℤ ℝ) (o : Leg) :
    (∀ P : Point, weightR R o P = weightR (revReading R) o P) ↔
      R.read (legAdvance o) = R.read (legAdvance (legSwap o)) := by
  have hr1 := the_legs_exchange_is_the_reversed_reading R o
  have hr2 := the_legs_exchange_is_the_reversed_reading R (legSwap o)
  rw [legSwap_involutive] at hr2
  constructor
  · intro h
    obtain ⟨P, -⟩ := some_pair_relates
    have e := congrFun (h P) (next o (absent P))
    unfold weightR at e
    rw [hr1, hr2] at e
    rcases weightPoly_at_next o P with hP | hP <;> rw [hP] at e <;> push_cast at e <;> linarith
  · intro hxy P
    funext k
    unfold weightR
    rw [hr1, hr2, hxy]

/-! ## §9b — regularity -/

/-- Two points are **opposite at a step**: same absent step, the given step carried on the other leg,
the third carried alike. -/
def OppAt (P Q : Point) (k : Fin 3) : Prop :=
  absent P = absent Q ∧ P.1 k ≠ Q.1 k ∧ ∀ j, j ≠ k → P.1 j = Q.1 j

instance (P Q : Point) (k : Fin 3) : Decidable (OppAt P Q k) := by unfold OppAt; infer_instance

theorem opposite_poly (o : Leg) (P Q : Point) (h : OppAt P Q (next o (absent P))) :
    sqPoly (fun k => weightPoly o P k - weightPoly o Q k) = (4, 0, 0) := by
  revert o P Q; decide

theorem some_opposite_pair (o : Leg) : ∃ P Q : Point, OppAt P Q (next o (absent P)) := by
  revert o; decide

/-- **F — two points opposite at the leg's successor step are `4x²` apart.** -/
theorem opposite_extent (R : Reading ℤ ℝ) (o : Leg) (P Q : Point) (h : OppAt P Q (next o (absent P))) :
    extent (fun k => weightR R o P k - weightR R o Q k) = 4 * R.read (legAdvance o) ^ 2 := by
  have e := extent_poly (fun k => weightPoly o P k - weightPoly o Q k)
    (R.read (legAdvance o)) (R.read (legAdvance (legSwap o)))
  rw [opposite_poly o P Q h] at e
  have hfun : (fun k => weightR R o P k - weightR R o Q k) =
      fun k => (((fun k => weightPoly o P k - weightPoly o Q k) k).1 : ℝ) * R.read (legAdvance o) +
        (((fun k => weightPoly o P k - weightPoly o Q k) k).2 : ℝ) *
          R.read (legAdvance (legSwap o)) := by
    funext k
    simp only [weightR, Prod.fst_sub, Prod.snd_sub]
    push_cast; ring
  rw [hfun, e]; push_cast; ring

/-- **Regularity** on a leg: every relating pair is as far apart as every pair opposite at that leg's
successor step. -/
def Regular (R : Reading ℤ ℝ) (o : Leg) : Prop :=
  ∀ P Q P' Q' : Point, Relate P Q → OppAt P' Q' (next o (absent P')) →
    extent (fun k => weightR R o P k - weightR R o Q k) =
      extent (fun k => weightR R o P' k - weightR R o Q' k)

/-- **F — REGULARITY ON A LEG FORCES THE GOLDEN EQUATION ON THE OTHER LEG'S SQUARED SCALE**, and so
that squared scale is `φ`: it is a square, hence positive, and the golden equation has one positive
root. -/
theorem regular_iff_golden (R : Reading ℤ ℝ) (o : Leg) :
    (Regular R o ↔ (R.read (legAdvance (legSwap o)) ^ 2) ^ 2 = R.read (legAdvance (legSwap o)) ^ 2 + 1) ∧
    (Regular R o ↔ R.read (legAdvance (legSwap o)) ^ 2 =
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi) := by
  have hxy := the_legs_are_read_inversely R o
  set x := R.read (legAdvance o)
  set y := R.read (legAdvance (legSwap o))
  have hy : y ≠ 0 := by intro h0; rw [h0, mul_zero] at hxy; exact zero_ne_one hxy
  have hx2 : x ^ 2 * y ^ 2 = 1 := by rw [← mul_pow, hxy]; norm_num
  have hreg : Regular R o ↔ 2 * x ^ 2 - 2 + 2 * y ^ 2 = 4 * x ^ 2 := by
    constructor
    · intro h
      obtain ⟨P, Q, hPQ⟩ := some_pair_relates
      obtain ⟨P', Q', hO⟩ := some_opposite_pair o
      have e := h P Q P' Q' hPQ hO
      rw [connective_extent R o P Q hPQ, opposite_extent R o P' Q' hO] at e
      exact e
    · intro h P Q P' Q' hPQ hO
      rw [connective_extent R o P Q hPQ, opposite_extent R o P' Q' hO]
      exact h
  have hgold : Regular R o ↔ (y ^ 2) ^ 2 = y ^ 2 + 1 := by
    rw [hreg]
    have hy2 : 0 < y ^ 2 := by positivity
    constructor
    · intro h
      have h1 : y ^ 2 - x ^ 2 = 1 := by linarith
      have : y ^ 2 * (y ^ 2 - x ^ 2) = y ^ 2 := by rw [h1, mul_one]
      nlinarith [hx2]
    · intro h
      have : y ^ 2 * (y ^ 2 - x ^ 2 - 1) = 0 := by nlinarith [hx2]
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hy2.ne'
      · linarith
  refine ⟨hgold, hgold.trans ?_⟩
  exact RET.Convergence.GoldenThreeRouteConvergence.golden_unique_positive_root (by positivity)

/-- **F — and on the reversed reading the leg's own squared scale is `φ`**: the two legs' regularities
are the two orientations. -/
theorem regular_rev_iff (R : Reading ℤ ℝ) (o : Leg) :
    Regular (revReading R) o ↔ R.read (legAdvance o) ^ 2 =
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi := by
  rw [(regular_iff_golden (revReading R) o).2, the_legs_exchange_is_the_reversed_reading,
    legSwap_involutive]

/-! ## Capstone (two routes, two presentations) -/

/-- **F (capstone) — the ambient is forced twice.**

(i) Source: every point's radial extent and every relating pair's connective extent are `2`.
(ii) Every reading reads the two legs' advances inversely.
(iii) Within: under a reading, equilibrium holds exactly when the legs are read alike — the pair's
collapse, scale `1` or `−1` — and radial extent is the trace of the squared scale.
(iv) Sink: exchanging the legs is reading the advance reversed, and a reading and its reversal read
every point alike exactly where equilibrium holds.
(v) Outside: at scale `1` the weighting is the identity on the points, at scale `−1` the leg swap, an
involution with no fixed point. -/
theorem the_ambient_is_forced_twice (R : Reading ℤ ℝ) (o : Leg) :
    (∀ P Q : Point, Relate P Q → extent (fun k => (unitWeight P k : ℝ)) = 2 ∧
      extent (fun k => (unitWeight P k : ℝ) - unitWeight Q k) = 2) ∧
    R.read (legAdvance o) * R.read (legAdvance (legSwap o)) = 1 ∧
    (Equilibrium R o ↔ R.read (legAdvance o) = 1 ∨ R.read (legAdvance o) = -1) ∧
    (∀ l : Leg, (revReading R).read (legAdvance l) = R.read (legAdvance (legSwap l))) ∧
    ((∀ P : Point, weightR R o P = weightR (revReading R) o P) ↔ Equilibrium R o) ∧
    (R.read (legAdvance o) = 1 → ∀ P : Point, weightR R o P = fun k => (unitWeight P k : ℝ)) ∧
    (R.read (legAdvance o) = -1 →
      ∀ P : Point, weightR R o P = fun k => (unitWeight (swapLegs P) k : ℝ)) ∧
    (∀ P : Point, swapLegs (swapLegs P) = P ∧ swapLegs P ≠ P) :=
  ⟨vector_equilibrium, the_legs_are_read_inversely R o, (equilibrium_iff_collapse R o).2.2,
   the_legs_exchange_is_the_reversed_reading R,
   (the_legs_agree_iff R o).trans (equilibrium_iff_read_alike R o).symm,
   (the_weld_read_from_outside R o).1, (the_weld_read_from_outside R o).2, swapLegs_involutive⟩

/-! ## §10 — the two face families -/

/-- A **signed triple**: each of the three steps carried on a leg. -/
abbrev Triple : Type := Fin 3 → Leg

/-- **F — a signed triple's steps compose within pairwise, and their three-way product is not zero.** -/
theorem a_triple_composes_and_generates (T : Triple) :
    (∀ k l : Fin 3, k ≠ l → ComposeWithin (k, T k) (l, T l)) ∧
    threeWay (sunit (0, T 0)) (sunit (1, T 1)) (sunit (2, T 2)) ≠ 0 := by
  simp only [composeWithin_iff_distinct]
  revert T; decide

/-- The points of a signed triple: those whose present signed steps lie in it. -/
def triangle (T : Triple) : Finset Point := Finset.univ.filter (fun P => ∀ k, P.1 k = none ∨ P.1 k = some (T k))

/-- The points around a signed step: those carrying it. -/
def square (a : SignedStep) : Finset Point := Finset.univ.filter (fun P => a ∈ present P)

/-- The **two-way product around a step**: the other two steps composed, in the order the forward leg's
orientation gives them. -/
def quarter (k : Fin 3) : OO := step (next .forward k) * step (next .back k)

/-- **F — it squares to the half-turn**, the real unit's negative, so it is not at the ambient and its
order is four. -/
theorem quarter_sq (k : Fin 3) :
    quarter k * quarter k = -one ∧ quarter k ≠ one ∧ quarter k ≠ -one ∧
    (quarter k * quarter k) * (quarter k * quarter k) = one := by
  revert k; decide

/-- The signed steps composing within with a step `k`: the other two steps, on either leg. -/
def link (k : Fin 3) : Finset OO :=
  (Finset.univ.filter (fun a : SignedStep => a.1 ≠ k)).image sunit

theorem link_card (k : Fin 3) : (link k).card = 4 := by revert k; decide

/-- **F — THE SQUARE IS THE QUARTER-TURN'S ORBIT.** Starting from the forward leg's successor, the
two-way product of the other two steps carries it around the four signed steps composing within with
`k` and back: four distinct, two applications reaching its other leg, four returning. -/
theorem the_square_is_the_quarter_turns_orbit (k : Fin 3) :
    ({step (next .forward k), step (next .forward k) * quarter k,
      (step (next .forward k) * quarter k) * quarter k,
      ((step (next .forward k) * quarter k) * quarter k) * quarter k} : Finset OO) = link k ∧
    (step (next .forward k) * quarter k) * quarter k = -step (next .forward k) ∧
    (((step (next .forward k) * quarter k) * quarter k) * quarter k) * quarter k
      = step (next .forward k) := by
  revert k; decide

/-- **F — the quarter-turn maps the link onto itself.** -/
theorem the_quarter_turn_keeps_the_link (k : Fin 3) : (link k).image (· * quarter k) = link k := by
  revert k; decide

/-- **F — the reverse order turns the square the other way**: composing by the two steps in the other
order undoes one quarter-turn. -/
theorem the_reverse_order_turns_back (k : Fin 3) :
    ∀ x ∈ link k, (x * quarter k) * (step (next .back k) * step (next .forward k)) = x := by
  revert k; decide

/-- **F — each signed step composing within with `a` is the partner of `a` in exactly one point around
`a`**, so the four points around a signed step are its link. -/
theorem the_square_around_a_is_its_link (a b : SignedStep) (h : b.1 ≠ a.1) :
    ∃ P ∈ square a, present P = {a, b} := by
  obtain ⟨P, hP, -⟩ := each_composing_pair_is_one_point a b
    ((composeWithin_iff_distinct a b).mpr (Ne.symm h))
  refine ⟨P, ?_, hP⟩
  simp [square, hP]

theorem card_triple : Fintype.card Triple = 8 := by decide
theorem card_signedStep : Fintype.card SignedStep = 6 := by decide

/-- **F — a signed triple carries three points, a signed step four.** -/
theorem triangle_card (T : Triple) : (triangle T).card = 3 := by revert T; decide
theorem square_card (a : SignedStep) : (square a).card = 4 := by revert a; decide

/-- **F — every point lies on exactly two signed triples and exactly two signed steps.** -/
theorem each_point_on_two_of_each (P : Point) :
    (Finset.univ.filter (fun T => P ∈ triangle T)).card = 2 ∧
    (Finset.univ.filter (fun a => P ∈ square a)).card = 2 := by
  revert P; decide

/-- **F — two points relate exactly when they are distinct points of one signed triple.** -/
theorem relate_iff_one_triangle (P Q : Point) :
    Relate P Q ↔ P ≠ Q ∧ ∃ T : Triple, P ∈ triangle T ∧ Q ∈ triangle T := by
  rw [relate_iff]; revert P Q; decide

/-- **F — every relating pair borders exactly one signed triple and exactly one signed step.** -/
theorem each_relating_pair_borders_one_of_each (P Q : Point) (h : Relate P Q) :
    (Finset.univ.filter (fun T => P ∈ triangle T ∧ Q ∈ triangle T)).card = 1 ∧
    (Finset.univ.filter (fun a => P ∈ square a ∧ Q ∈ square a)).card = 1 := by
  rw [relate_iff] at h; revert P Q; decide

/-- The relating pairs, ordered. -/
def relatingOrdered : Finset (Point × Point) :=
  Finset.univ.filter (fun pq => RelateSteps pq.1 pq.2)

/-- **F — there are forty-eight ordered relating pairs**, each unordered pair counted twice by
`relate_symm`. -/
theorem card_relatingOrdered : relatingOrdered.card = 48 := by decide

/-- The number of relating pairs, unordered. -/
def relatingPairCount : ℕ := relatingOrdered.card / 2

/-- **F — the ambient's counts: twelve points, twenty-four relating pairs, eight triples and six
signed steps.** -/
theorem the_ambient_counts :
    Fintype.card Point = 12 ∧ relatingPairCount = 24 ∧
    Fintype.card Triple + Fintype.card SignedStep = 14 := by
  refine ⟨card_point, by rw [relatingPairCount, card_relatingOrdered], by decide⟩

/-! ## §11 — the two exchanges of vertex and face -/

/-- **The untwisted reading.** Vertices are the signed triples, edges the points, faces the signed
steps. Two vertices are joined by an edge when they share a point. -/
def cubeJoined (T U : Triple) : Prop := T ≠ U ∧ ∃ P : Point, P ∈ triangle T ∧ P ∈ triangle U

instance (T U : Triple) : Decidable (cubeJoined T U) := by unfold cubeJoined; infer_instance

/-- **F — in the untwisted reading two vertices are joined exactly when they differ on one step's
leg.** -/
theorem cube_joined_iff (T U : Triple) :
    cubeJoined T U ↔ (Finset.univ.filter (fun k => T k ≠ U k)).card = 1 := by
  revert T U; decide

/-- **F — the untwisted reading closes.** Each edge has two vertices and borders two faces; each vertex
meets three edges; each face has four edges. -/
theorem the_untwisted_reading_closes :
    (∀ P : Point, (Finset.univ.filter (fun T => P ∈ triangle T)).card = 2 ∧
      (Finset.univ.filter (fun a => P ∈ square a)).card = 2) ∧
    (∀ T : Triple, (triangle T).card = 3) ∧
    (∀ a : SignedStep, (square a).card = 4) ∧
    (Fintype.card Triple = 8 ∧ Fintype.card Point = 12 ∧ Fintype.card SignedStep = 6) :=
  ⟨each_point_on_two_of_each, triangle_card, square_card, card_triple, card_point, card_signedStep⟩

/-- **The twisted reading.** Vertices are the signed steps, edges the points, faces the signed triples.
Two vertices are joined by an edge when they are a point's present pair. -/
def octaJoined (a b : SignedStep) : Prop := ∃ P : Point, present P = {a, b}

/-- **F — in the twisted reading two vertices are joined exactly when they compose within.** -/
theorem octa_joined_iff (a b : SignedStep) : octaJoined a b ↔ ComposeWithin a b := by
  constructor
  · rintro ⟨P, hP⟩
    have ha : a ∈ present P := by rw [hP]; simp
    have hb : b ∈ present P := by rw [hP]; simp
    have hab : a ≠ b := by
      intro e; subst e
      have := present_card P
      rw [hP] at this; simp at this
    exact present_compose_within P a ha b hb hab
  · intro h
    obtain ⟨P, hP, -⟩ := each_composing_pair_is_one_point a b h
    exact ⟨P, hP⟩

/-- **F — the twisted reading closes.** Each edge has two vertices and borders two faces; each vertex
meets four edges; each face has three edges. -/
theorem the_twisted_reading_closes :
    (∀ P : Point, (present P).card = 2 ∧ (Finset.univ.filter (fun T => P ∈ triangle T)).card = 2) ∧
    (∀ a : SignedStep, (square a).card = 4) ∧
    (∀ T : Triple, (triangle T).card = 3) ∧
    (Fintype.card SignedStep = 6 ∧ Fintype.card Point = 12 ∧ Fintype.card Triple = 8) :=
  ⟨fun P => ⟨present_card P, (each_point_on_two_of_each P).1⟩, square_card, triangle_card,
   card_signedStep, card_point, card_triple⟩

/-- **F — THE LEG SWITCH.** The two readings read the same incidences with the roles of vertex and face
exchanged: a signed triple is a vertex of the one and a face of the other, a signed step a face of the
one and a vertex of the other, and both share the points as edges. A vertex lies on a face in one
reading exactly when, read in the other, the face lies on the vertex. -/
theorem the_leg_switch_exchanges_vertex_and_face (T : Triple) (a : SignedStep) :
    (∃ P : Point, P ∈ triangle T ∧ P ∈ square a) ↔ T a.1 = a.2 := by
  revert T a; decide

/-! ## §12 — shadows -/

open RET.Convergence.JitterbugHalfSystolePassage (PolyCount Platonic cubocta)

/-- **F — the readings' counts agree with the shipped records**, which no step above used. -/
theorem the_shadows_agree :
    (⟨Fintype.card Triple, Fintype.card Point, Fintype.card SignedStep⟩ : PolyCount)
      = Platonic.cube.count ∧
    (⟨Fintype.card SignedStep, Fintype.card Point, Fintype.card Triple⟩ : PolyCount)
      = Platonic.octa.count ∧
    (⟨Fintype.card Point, relatingPairCount, Fintype.card Triple + Fintype.card SignedStep⟩ : PolyCount)
      = cubocta := by
  refine ⟨by decide, by decide, ?_⟩
  rw [relatingPairCount, card_relatingOrdered]; decide

/-- **F — THE TWELVE-POINT FAMILY IS THE WITHIN PRESENTATION, RESCALED.** With `t` the return leg's
squared scale, a point's radial extent, a relating pair's connective extent and an opposite pair's
extent are the leg's squared scale times the shipped family's circumradius², cross distance² and short
side² at `t`; and regularity is the shipped all-edges-equal condition at `t`. -/
theorem the_twelve_point_family_is_the_within_presentation (R : Reading ℤ ℝ) (o : Leg)
    (P Q P' Q' : Point) (hPQ : Relate P Q) (hO : OppAt P' Q' (next o (absent P'))) :
    extent (weightR R o P) = R.read (legAdvance o) ^ 2 *
        RET.Convergence.JitterbugHalfSystolePassage.n2 0 1 (R.read (legAdvance (legSwap o)) ^ 2) ∧
    extent (fun k => weightR R o P k - weightR R o Q k) = R.read (legAdvance o) ^ 2 *
        RET.Convergence.JitterbugHalfSystolePassage.d2 0 1 (R.read (legAdvance (legSwap o)) ^ 2)
          (R.read (legAdvance (legSwap o)) ^ 2) 0 1 ∧
    extent (fun k => weightR R o P' k - weightR R o Q' k) = R.read (legAdvance o) ^ 2 *
        RET.Convergence.JitterbugHalfSystolePassage.d2 0 1 (R.read (legAdvance (legSwap o)) ^ 2) 0 (-1)
          (R.read (legAdvance (legSwap o)) ^ 2) ∧
    (Regular R o ↔
      RET.Convergence.JitterbugHalfSystolePassage.AllEdgesEqual (R.read (legAdvance (legSwap o)) ^ 2)) := by
  have hxy := the_legs_are_read_inversely R o
  have hx2 : R.read (legAdvance o) ^ 2 * R.read (legAdvance (legSwap o)) ^ 2 = 1 := by
    rw [← mul_pow, hxy]; norm_num
  rw [RET.Convergence.JitterbugHalfSystolePassage.circum_sq,
    RET.Convergence.JitterbugHalfSystolePassage.cross_sq,
    RET.Convergence.JitterbugHalfSystolePassage.shortSide_sq,
    radial_extent, connective_extent R o P Q hPQ, opposite_extent R o P' Q' hO]
  refine ⟨by nlinarith [hx2], by nlinarith [hx2], by ring, ?_⟩
  rw [(regular_iff_golden R o).1, RET.Convergence.JitterbugHalfSystolePassage.allEdgesEqual_iff_golden]

/-! ## Axiom footprint -/

#print axioms composeWithin_iff_distinct
#print axioms composeWithin_iff_anticommute
#print axioms each_composing_pair_is_one_point
#print axioms card_point
#print axioms each_point_relates_to_four
#print axioms extent_eq_sum_sq
#print axioms orientation_two_valued
#print axioms next_spec
#print axioms next_unique
#print axioms radial_extent
#print axioms connective_extent
#print axioms vector_equilibrium
#print axioms the_legs_are_read_inversely
#print axioms equilibrium_iff_read_alike
#print axioms equilibrium_iff_collapse
#print axioms radial_extent_is_the_trace
#print axioms the_weld_read_from_outside
#print axioms weightR_leg_independent
#print axioms the_legs_agree_iff
#print axioms opposite_extent
#print axioms regular_iff_golden
#print axioms regular_rev_iff
#print axioms the_ambient_is_forced_twice
#print axioms a_triple_composes_and_generates
#print axioms quarter_sq
#print axioms the_square_is_the_quarter_turns_orbit
#print axioms the_reverse_order_turns_back
#print axioms each_point_on_two_of_each
#print axioms relate_iff_one_triangle
#print axioms each_relating_pair_borders_one_of_each
#print axioms the_ambient_counts
#print axioms cube_joined_iff
#print axioms octa_joined_iff
#print axioms the_leg_switch_exchanges_vertex_and_face
#print axioms the_shadows_agree
#print axioms the_twelve_point_family_is_the_within_presentation

end RET.Convergence.TheAmbientIsForcedByItsEquilibriumAndItsWeld
