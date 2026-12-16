/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheVertexStarIsTheAmbientsTwistedExchange — around a vertex the cells are the signed triples, the faces
  between them the points, the edges leaving it the signed steps; a flag is a signed triple with one of
  its steps; the turn is the three-way product's successor, the crossing is forced as the one other flag
  on the same face, and the passage around an edge is the quarter-turn; so the star counts
  `8 − 12 + 6 = 2`, is generated, returns as the arrow, and its loops cancel

## §1 — flags, faces, edges

A **flag** is a signed triple with one of its steps (`SFlag`); there are twenty-four (`card_sflag`). A
triple's three-way product is its leg's orientation value (`tripleLeg`, `tripleLeg_spec`). A flag's
**edge** is its signed step, and its **face** is the point carrying its step and that step's successor
on the triple's orientation (`faceOf`); the face is a point of the flag's triple and carries its edge
(`face_is_a_point_of_the_cell`).

## §2 — the turn

The **turn** keeps the triple and moves the step to its successor (`turn`); it has order three and no
fixed point (`turn_cube`, `turn_no_fixed_point`).

## §3 — the crossing is forced

The **crossing** (`cross`) carries a flag to a flag on the same face in the face's other triple. It is
the only flag other than the flag itself on that face (`the_crossing_is_the_other_flag_on_the_face`), its
triple is the face's other triple (`the_crossing_reaches_the_faces_other_triple`), and it is an
involution with no fixed point (`cross_involutive`, `cross_no_fixed_point`).

## §4 — the passage is the quarter-turn

The **passage** is the turn after the crossing (`pass`). It keeps the flag's edge
(`the_passage_keeps_the_edge`), has period four (`the_passage_has_period_four`), runs through every flag
on its edge (`the_passage_runs_around_the_edge`), and moves the flag's face partner by the quarter-turn
of its edge, one way or the other (`the_passage_is_the_quarter_turn`).

## §5 — the counts

The turn has eight orbits, the crossing twelve and the passage six (`cyc_turn`, `cyc_cross`,
`cyc_pass`): `8 − 12 + 6 = 2` (`cells_less_faces_plus_edges`), and `2·6 + 2·8 = 24 + 4`
(`the_star_count`). The turn and the crossing connect the flags (`connected`). Every edge's passage
orbit has four flags, so `8 + Σ (4 − 4) = 8` (`the_counting_identity`).

## §6 — the star returns as the arrow

The star is generated up to the passage (`the_star_is_generated`), returns as the arrow
(`the_star_returns_as_the_arrow`), has a based arrangement of its passage loops that cancels
(`the_star_loops_cancel`), and its passages and crossings are even in number (`passages_and_crossings_even`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheAmbientIsForcedByItsEquilibriumAndItsWeld
import RET.Convergence.TheExchangesThatConnectMustReturn
import RET.Convergence.TheGeneratedStarReturnsAsTheArrow
import RET.Convergence.TheStarsExchangesArrangeItsEdgeCycles
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange

open Equiv Equiv.Perm
open RET.Convergence.TheAmbientIsForcedByItsEquilibriumAndItsWeld
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)
open RET.Convergence.TheLegsForceTheDoubling (legSwap)
open RET.Convergence.TheExchangesThatConnectMustReturn
  (cyc part parts mem_part part_eq_iff sameCycle_equivalence sameCycle_of_pow)

/-! ## §1 — flags, faces, edges -/

/-- A **flag**: a signed triple with one of its steps. -/
abbrev SFlag : Type := Triple × Fin 3

theorem card_sflag : Fintype.card SFlag = 24 := by decide

/-- A triple's **leg**: the leg whose orientation value is its signed steps' three-way product. -/
def tripleLeg (T : Triple) : Leg :=
  if threeWay (sunit (0, T 0)) (sunit (1, T 1)) (sunit (2, T 2)) = A then .forward else .back

/-- **F — a triple's three-way product is its leg's orientation value.** -/
theorem tripleLeg_spec (T : Triple) :
    threeWay (sunit (0, T 0)) (sunit (1, T 1)) (sunit (2, T 2)) = orientValue (tripleLeg T) := by
  revert T; decide

/-- The successor of a flag's step on its triple's orientation. -/
def succ (x : SFlag) : Fin 3 := next (tripleLeg x.1) x.2

/-- The step a flag's face leaves out. -/
def faceGap (x : SFlag) : Fin 3 := third x.2 (succ x)

/-- A flag's **face**: the point carrying its step and that step's successor, each on the triple's leg. -/
def faceOf (x : SFlag) : Point :=
  ⟨fun j => if j = faceGap x then none else some (x.1 j), by revert x; decide⟩

/-- **F — a flag's face is a point of its triple and carries its edge.** -/
theorem face_is_a_point_of_the_cell (x : SFlag) :
    faceOf x ∈ triangle x.1 ∧ (x.2, x.1 x.2) ∈ present (faceOf x) := by
  revert x; decide

/-! ## §2 — the turn -/

/-- The **turn**: the same triple, the step moved to its successor. -/
def turnF (x : SFlag) : SFlag := (x.1, succ x)

/-- The turn back. -/
def turnInvF (x : SFlag) : SFlag := (x.1, next (legSwap (tripleLeg x.1)) x.2)

def turn : Perm SFlag :=
  ⟨turnF, turnInvF, fun x => by revert x; decide, fun x => by revert x; decide⟩

/-- **F — the turn has order three, no fixed point, and keeps the triple.** -/
theorem turn_cube (x : SFlag) : turn (turn (turn x)) = x := by revert x; decide

theorem turn_no_fixed_point (x : SFlag) : turn x ≠ x ∧ (turn x).1 = x.1 := by revert x; decide

/-! ## §3 — the crossing is forced -/

/-- Carry a triple's step on its other leg. -/
def flipAt (T : Triple) (k : Fin 3) : Triple := Function.update T k (legSwap (T k))

/-- The **crossing**: to the face's other triple, at the step's successor. -/
def crossF (x : SFlag) : SFlag := (flipAt x.1 (faceGap x), succ x)

def cross : Perm SFlag :=
  ⟨crossF, crossF, fun x => by revert x; decide, fun x => by revert x; decide⟩

/-! ### the same maps, tabulated

The successor and a triple's leg, computed once from the three-way product, as tables; the maps above
are these tables (`turnF_eq`, `crossF_eq`). Used only to make the decisions below cheap. -/

def nextC : Leg → Fin 3 → Fin 3
  | .forward, k => k + 1
  | .back, k => k + 2

theorem next_eq (o : Leg) (k : Fin 3) : next o k = nextC o k := by revert o k; decide

def legC (T : Triple) : Leg :=
  if xor (xor (decide (T 0 = .back)) (decide (T 1 = .back))) (decide (T 2 = .back)) then .back
  else .forward

theorem tripleLeg_eq (T : Triple) : tripleLeg T = legC T := by revert T; decide

def turnC (x : SFlag) : SFlag := (x.1, nextC (legC x.1) x.2)

def crossC (x : SFlag) : SFlag :=
  (flipAt x.1 (third x.2 (nextC (legC x.1) x.2)), nextC (legC x.1) x.2)

theorem turnF_eq : turnF = turnC := by
  funext x; simp only [turnF, turnC, succ, tripleLeg_eq, next_eq]

theorem crossF_eq : crossF = crossC := by
  funext x; simp only [crossF, crossC, succ, faceGap, tripleLeg_eq, next_eq]

/-- **F — THE CROSSING IS THE OTHER FLAG ON THE FACE.** It shares the face, is not the flag itself, and
every flag on that face is the one or the other. -/
theorem the_crossing_is_the_other_flag_on_the_face (x : SFlag) :
    faceOf (cross x) = faceOf x ∧ cross x ≠ x ∧
    ∀ y : SFlag, faceOf y = faceOf x → y = x ∨ y = cross x := by
  revert x; decide

/-- **F — its triple is the face's other triple**: the face lies on exactly two triples. -/
theorem the_crossing_reaches_the_faces_other_triple (x : SFlag) :
    (cross x).1 ≠ x.1 ∧ faceOf x ∈ triangle (cross x).1 ∧
    ∀ T : Triple, faceOf x ∈ triangle T → T = x.1 ∨ T = (cross x).1 := by
  revert x; decide

theorem cross_involutive (x : SFlag) : cross (cross x) = x := by revert x; decide

theorem cross_no_fixed_point (x : SFlag) : cross x ≠ x := by revert x; decide

/-! ## §4 — the passage is the quarter-turn -/

/-- The **passage**: the turn after the crossing. -/
def pass : Perm SFlag := turn * cross

theorem pass_apply (x : SFlag) : pass x = turnF (crossF x) := rfl

/-- **F — the passage keeps the flag's edge.** -/
theorem the_passage_keeps_the_edge (x : SFlag) : (pass x).2 = x.2 ∧ (pass x).1 x.2 = x.1 x.2 := by
  rw [pass_apply]; revert x; decide

set_option maxRecDepth 100000 in
/-- **F — the passage has period four.** -/
theorem the_passage_has_period_four (x : SFlag) :
    turnF (crossF (turnF (crossF (turnF (crossF (turnF (crossF x))))))) = x ∧
    turnF (crossF x) ≠ x ∧ turnF (crossF (turnF (crossF x))) ≠ x := by
  rw [turnF_eq, crossF_eq]; revert x; decide

/-- **F — the passage runs through every flag on its edge.** -/
theorem the_passage_runs_around_the_edge (x y : SFlag) (h : y.2 = x.2 ∧ y.1 x.2 = x.1 x.2) :
    y = x ∨ y = pass x ∨ y = pass (pass x) ∨ y = pass (pass (pass x)) := by
  simp only [pass_apply, turnF_eq, crossF_eq]
  revert x y; decide

/-- A flag's **face partner**: the face's other signed step. -/
def partner (x : SFlag) : RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.OO :=
  sunit (succ x, x.1 (succ x))

set_option maxRecDepth 100000 in
/-- **F — THE PASSAGE IS THE QUARTER-TURN.** It moves the flag's face partner by the two-way product of
the other two steps, one way or the other. -/
theorem the_passage_is_the_quarter_turn (x : SFlag) :
    partner (pass x) = partner x * quarter x.2 ∨ partner (pass x) * quarter x.2 = partner x := by
  rw [pass_apply]; revert x; decide

/-! ## §5 — the counts -/

section counts

variable {X : Type} [Fintype X] [DecidableEq X]

theorem card_eq_mul_parts {r : X → X → Prop} [DecidableRel r] (hr : Equivalence r) (k : ℕ)
    (hk : ∀ x, (part r x).card = k) : Fintype.card X = k * parts r := by
  have hU : (Finset.univ.image (part r)).biUnion id = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    rw [Finset.mem_biUnion]
    exact ⟨part r x, Finset.mem_image_of_mem _ (Finset.mem_univ x), mem_part.mpr (hr.refl x)⟩
  have hd : ((Finset.univ.image (part r) : Finset (Finset X)) : Set (Finset X)).PairwiseDisjoint id := by
    intro P hP Q hQ hPQ
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hQ
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro w hw hw'
    exact hPQ ((part_eq_iff hr y z).mpr (hr.trans (mem_part.mp hw) (hr.symm (mem_part.mp hw'))))
  rw [← Finset.card_univ, ← hU, Finset.card_biUnion hd, parts,
    Finset.sum_congr rfl (g := fun _ => k) (fun P hP => show (id P).card = k from by
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hP; exact hk y),
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- **F — relations relating the same pairs have the same number of parts.** -/
theorem parts_congr {r r' : X → X → Prop} {i : DecidableRel r} {i' : DecidableRel r'}
    (h : ∀ x y, r x y ↔ r' x y) : @parts X _ _ r i = @parts X _ _ r' i' := by
  unfold parts
  have : part r = part r' := by
    funext x; ext y; rw [mem_part, mem_part, h]
  rw [this]

/-- **F — a permutation of period dividing `n` has as its orbit through `x` the first `n` iterates.** -/
theorem part_of_period (f : Perm X) (n : ℕ) (hn : 0 < n) (hfn : ∀ x, (f ^ n) x = x) (x : X) :
    part (SameCycle f) x = (Finset.range n).image (fun i => (f ^ i) x) := by
  have h1 : f ^ n = 1 := Equiv.ext hfn
  have hle : orderOf f ≤ n := orderOf_le_of_pow_eq_one hn h1
  ext y
  rw [mem_part, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨i, hi, hy⟩ := h.exists_pow_eq'
    exact ⟨i, Finset.mem_range.mpr (lt_of_lt_of_le hi hle), hy⟩
  · rintro ⟨i, -, hy⟩
    exact sameCycle_of_pow i hy

end counts

theorem turn_pow (i : ℕ) (x : SFlag) : (turn ^ i) x = turnF^[i] x := by
  rw [Equiv.Perm.coe_pow]; rfl

theorem cross_pow (i : ℕ) (x : SFlag) : (cross ^ i) x = crossF^[i] x := by
  rw [Equiv.Perm.coe_pow]; rfl

theorem pass_pow (i : ℕ) (x : SFlag) : (pass ^ i) x = (turnF ∘ crossF)^[i] x := by
  rw [Equiv.Perm.coe_pow]; rfl

theorem turn_part_card (x : SFlag) : (part (SameCycle turn) x).card = 3 := by
  rw [part_of_period turn 3 (by norm_num) (fun y => by rw [turn_pow, turnF_eq]; revert y; decide)]
  simp only [turn_pow, turnF_eq]; revert x; decide

theorem cross_part_card (x : SFlag) : (part (SameCycle cross) x).card = 2 := by
  rw [part_of_period cross 2 (by norm_num) (fun y => by rw [cross_pow, crossF_eq]; revert y; decide)]
  simp only [cross_pow, crossF_eq]; revert x; decide

theorem pass_part_card (x : SFlag) : (part (SameCycle pass) x).card = 4 := by
  rw [part_of_period pass 4 (by norm_num) (fun y => by
    rw [pass_pow, turnF_eq, crossF_eq]; revert y; decide)]
  simp only [pass_pow, turnF_eq, crossF_eq]; revert x; decide

/-- **F — the turn has eight orbits: the cells.** -/
theorem cyc_turn : cyc turn = 8 := by
  have h := card_eq_mul_parts (sameCycle_equivalence turn) 3 turn_part_card
  rw [card_sflag] at h; unfold cyc; omega

/-- **F — the crossing has twelve: the faces.** -/
theorem cyc_cross : cyc cross = 12 := by
  have h := card_eq_mul_parts (sameCycle_equivalence cross) 2 cross_part_card
  rw [card_sflag] at h; unfold cyc; omega

/-- **F — the passage has six: the edges.** -/
theorem cyc_pass : cyc pass = 6 := by
  have h := card_eq_mul_parts (sameCycle_equivalence pass) 4 pass_part_card
  rw [card_sflag] at h; unfold cyc; omega

/-- **F — cells less faces plus edges is two.** -/
theorem cells_less_faces_plus_edges : (cyc turn : ℤ) - cyc cross + cyc pass = 2 := by
  rw [cyc_turn, cyc_cross, cyc_pass]; norm_num

/-- **F — the star's count: `2·(passage) + 2·(turn) = flags + 4`.** -/
theorem the_star_count : 2 * cyc (turn * cross) + 2 * cyc turn = Fintype.card SFlag + 4 := by
  have : turn * cross = pass := rfl
  rw [this, cyc_pass, cyc_turn, card_sflag]

/-- One step of reaching: add every turn and every crossing. -/
def reachStep (S : Finset SFlag) : Finset SFlag := S ∪ S.image turnC ∪ S.image crossC

/-- The base flag. -/
def base : SFlag := (fun _ => .forward, 0)

theorem reach_connected (n : ℕ) (y : SFlag) (hy : y ∈ reachStep^[n] {base}) :
    Relation.EqvGen (fun u v => v = turn u ∨ v = cross u) base y := by
  induction n generalizing y with
  | zero =>
      simp only [Function.iterate_zero, id, Finset.mem_singleton] at hy
      subst hy; exact Relation.EqvGen.refl _
  | succ n ih =>
      rw [Function.iterate_succ_apply'] at hy
      simp only [reachStep, Finset.mem_union, Finset.mem_image] at hy
      rcases hy with (hy | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩
      · exact ih y hy
      · exact Relation.EqvGen.trans _ _ _ (ih u hu)
          (Relation.EqvGen.rel _ _ (Or.inl (by rw [← turnF_eq]; rfl)))
      · exact Relation.EqvGen.trans _ _ _ (ih u hu)
          (Relation.EqvGen.rel _ _ (Or.inr (by rw [← crossF_eq]; rfl)))

/-- **F — seven steps reach every flag.** -/
theorem reach_all : reachStep^[7] {base} = Finset.univ := by decide +kernel

/-- **F — the turn and the crossing connect the flags.** -/
theorem connected (x y : SFlag) : Relation.EqvGen (fun u v => v = turn u ∨ v = cross u) x y := by
  have hx := reach_connected 7 x (by rw [reach_all]; exact Finset.mem_univ x)
  have hy := reach_connected 7 y (by rw [reach_all]; exact Finset.mem_univ y)
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hx) hy

/-- **F — THE COUNTING IDENTITY.** Cells plus the edges' excess over four is eight. -/
theorem the_counting_identity :
    (cyc turn : ℤ) + ∑ P ∈ Finset.univ.image (part (SameCycle pass)), (4 - (P.card : ℤ)) = 8 := by
  have h : ∀ P ∈ Finset.univ.image (part (SameCycle pass)), (4 - (P.card : ℤ)) = 0 := by
    intro P hP
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hP
    rw [pass_part_card]; norm_num
  rw [Finset.sum_eq_zero h, cyc_turn]; norm_num

/-! ## §6 — the star returns as the arrow -/

instance : Nonempty SFlag := ⟨base⟩

/-- **F — the star is generated up to the passage.** -/
theorem the_star_is_generated :
    ∃ L, RET.Convergence.TheGeneratedStarReturnsAsTheArrow.Generated turn cross (turn * cross)
      (fun _ => true) L :=
  RET.Convergence.TheGeneratedStarReturnsAsTheArrow.exists_generation
    cross_involutive cross_no_fixed_point connected the_star_count

/-- **F — THE STAR RETURNS AS THE ARROW.** -/
theorem the_star_returns_as_the_arrow :
    RET.Convergence.TheVertexsReturnIsOnePassageOfTheArrow.ReturnsAsTheArrow turn⁻¹ cross := by
  rw [RET.Convergence.TheVertexsReturnIsOnePassageOfTheArrow.returnsAsTheArrow_iff]
  unfold RET.Convergence.TheVertexsReturnIsOnePassageOfTheArrow.starTotal
  have hinv : cyc turn⁻¹ = cyc turn := by
    unfold cyc; exact parts_congr (fun x y => Equiv.Perm.sameCycle_inv)
  have hp : turn⁻¹⁻¹ * cross = pass := by rw [inv_inv]; rfl
  rw [hinv, hp, cyc_turn, cyc_pass, card_sflag]; norm_num

/-- **F — its passage loops, based and concatenated, cancel.** -/
theorem the_star_loops_cancel :
    ∃ xs : List (List SFlag × SFlag),
      (xs.Pairwise fun e f => ¬ SameCycle (turn * cross) e.2 f.2) ∧
      (∀ z, ∃ e ∈ xs, SameCycle (turn * cross) e.2 z) ∧
      RET.Convergence.TheStarsExchangesArrangeItsEdgeCycles.Cancels (cross : SFlag → SFlag)
        (xs.flatMap fun e => e.1 ++
          RET.Convergence.TheStarsExchangesArrangeItsEdgeCycles.walk (turn * cross) (fun _ => true) e.2
            (Function.minimalPeriod (turn * cross) e.2) ++
          RET.Convergence.TheStarsExchangesArrangeItsEdgeCycles.back (cross : SFlag → SFlag) e.1) [] :=
  RET.Convergence.TheStarsExchangesArrangeItsEdgeCycles.the_arrangement
    cross_involutive cross_no_fixed_point the_star_count connected

/-- **F — passages and crossings are even in number.** -/
theorem passages_and_crossings_even : Even (cyc pass + cyc cross) := by
  rw [cyc_pass, cyc_cross]; decide

/-! ## Capstone -/

/-- **F (capstone) — the vertex star is the ambient's twisted exchange.**

(i) Twenty-four flags, a signed triple with one of its steps; a flag's face is a point of its triple.
(ii) The turn has order three; the crossing is the one other flag on the same face, in the face's other
triple, an involution with no fixed point.
(iii) The passage keeps the edge, has period four, runs around the edge, and moves the face partner by
the edge's quarter-turn.
(iv) Eight cells, twelve faces, six edges: `8 − 12 + 6 = 2`, and the counting identity is `8`.
(v) The star is generated, returns as the arrow, and its passage loops cancel. -/
theorem the_vertex_star_is_the_ambients_twisted_exchange :
    Fintype.card SFlag = 24 ∧
    (∀ x : SFlag, faceOf x ∈ triangle x.1) ∧
    (∀ x : SFlag, turn (turn (turn x)) = x ∧ turn x ≠ x) ∧
    (∀ x : SFlag, faceOf (cross x) = faceOf x ∧ cross x ≠ x ∧
      ∀ y : SFlag, faceOf y = faceOf x → y = x ∨ y = cross x) ∧
    (∀ x : SFlag, (pass x).2 = x.2 ∧ (pass x).1 x.2 = x.1 x.2) ∧
    (∀ x : SFlag, partner (pass x) = partner x * quarter x.2 ∨
      partner (pass x) * quarter x.2 = partner x) ∧
    (cyc turn = 8 ∧ cyc cross = 12 ∧ cyc pass = 6) ∧
    ((cyc turn : ℤ) - cyc cross + cyc pass = 2) ∧
    ((cyc turn : ℤ) + ∑ P ∈ Finset.univ.image (part (SameCycle pass)), (4 - (P.card : ℤ)) = 8) ∧
    RET.Convergence.TheVertexsReturnIsOnePassageOfTheArrow.ReturnsAsTheArrow turn⁻¹ cross ∧
    (∃ L, RET.Convergence.TheGeneratedStarReturnsAsTheArrow.Generated turn cross (turn * cross)
      (fun _ => true) L) :=
  ⟨card_sflag, fun x => (face_is_a_point_of_the_cell x).1,
   fun x => ⟨turn_cube x, (turn_no_fixed_point x).1⟩, the_crossing_is_the_other_flag_on_the_face,
   the_passage_keeps_the_edge, the_passage_is_the_quarter_turn, ⟨cyc_turn, cyc_cross, cyc_pass⟩,
   cells_less_faces_plus_edges, the_counting_identity, the_star_returns_as_the_arrow,
   the_star_is_generated⟩

/-! ## Axiom footprint -/

#print axioms tripleLeg_spec
#print axioms the_crossing_is_the_other_flag_on_the_face
#print axioms the_crossing_reaches_the_faces_other_triple
#print axioms the_passage_keeps_the_edge
#print axioms the_passage_has_period_four
#print axioms the_passage_runs_around_the_edge
#print axioms the_passage_is_the_quarter_turn
#print axioms cyc_turn
#print axioms cyc_cross
#print axioms cyc_pass
#print axioms connected
#print axioms the_counting_identity
#print axioms the_star_is_generated
#print axioms the_star_returns_as_the_arrow
#print axioms the_star_loops_cancel
#print axioms the_vertex_star_is_the_ambients_twisted_exchange

end RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange
