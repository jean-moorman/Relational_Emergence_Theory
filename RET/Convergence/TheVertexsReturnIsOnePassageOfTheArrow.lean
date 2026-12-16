/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheVertexsReturnIsOnePassageOfTheArrow — a vertex's return is one completed passage of Nothing's arrow
  when its total, carried at the lift's period, lands where the arrow's passage lands: residue at the
  source's degree, carried count at the sink's degree; a gluing carrying that law at every interior
  vertex has every interior vertex close once; the regular block's star carries it; and there is star
  data — a turn of order three and a crossing back, both moving every flag, together connecting them —
  that carries no such return

## §1 — the law, on star data

For a turn `τ` and a crossing back `σ` on a finite carrier, the **total** is `cyc τ + 4 · cyc (τ⁻¹σ) − |X|`
(`starTotal`): the corners, and each passage orbit's shortfall from four quarter-turns. The star data
**returns as the arrow** (`ReturnsAsTheArrow`) when its total, carried at the lift's period eight, has
residue the arrow's source degree and carried count the arrow's sink degree. That is exactly a total of
eight (`returnsAsTheArrow_iff`), the carry of one completed passage
(`TheVertexsReturnCarriesItsWindings.eight_quarter_turns_carry_once`).

## §2 — at an interior vertex

The vertex's turn and crossing back have total `TheVertexsReturnCarriesItsWindings.total`
(`starTotal_at`). If they return as the arrow, the carried winding count is one
(`the_law_carries_one_winding`).

## §3 — a returning gluing

A **returning gluing** (`ReturningGluing`) is a gluing whose every interior vertex returns as the arrow.
At each of its interior vertices the corners less the crossings back plus the passages are two
(`the_closure_count_is_two`), every return step keeps closures apart and the arranged edges' lifted
holonomies close once (`every_interior_vertex_closes_once`), and a lone singular edge has passage
period `4` modulo `8` (`the_lone_singular_edge`).

## §4 — the regular block's star returns as the arrow

At the regular block's shared corner the total is `8 + 4·6 − 24 = 8` (`the_regular_star_returns_as_the_arrow`).

## §5 — star data that carries no such return

On forty-two flags (`tρ`, `tσ`): the turn's cube is the identity and it moves every flag, the crossing back
is an involution moving every flag, and the inverse turn and the crossing back connect the flags. The turn,
the crossing back and the passage have fourteen, twenty-one and seven orbits, so the total is `0`: the data
does not return as the arrow (`the_data_does_not_return_as_the_arrow`), and its return does not keep
closures apart (`its_return_does_not_keep_closures_apart`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheVertexsReturnCarriesItsWindings
import RET.Convergence.TheStarsCountingIdentity
import RET.Philosophy.MinimalityIsTheArrowsTwoEnds
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.TheVertexsReturnIsOnePassageOfTheArrow

open Equiv Equiv.Perm
open RET.Convergence.TheExchangesThatConnectMustReturn (cyc part)
open RET.Neuro.WeldIsCarryNotErasure (residue carried carry_conserves)
open RET.Philosophy.PriorityFromInitiality (Source Sink)
open RET.Convergence.TheVertexsReturnCarriesItsWindings
  (total windings closureCount carry_of_a_multiple_of_eight windings_eq_one_iff
   one_winding_closes_once)

/-! ## §1 — the law, on star data -/

section law

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The **total** of star data: the corners, and each passage orbit's shortfall from four
quarter-turns. -/
def starTotal (τ σ : Perm X) : ℤ :=
  (cyc τ : ℤ) + 4 * (cyc (τ⁻¹ * σ) : ℤ) - (Fintype.card X : ℤ)

/-- The star data **returns as the arrow**: its total, carried at the lift's period, has residue the
arrow's source degree and carried count the arrow's sink degree. -/
def ReturnsAsTheArrow (τ σ : Perm X) : Prop :=
  residue 8 (starTotal τ σ : ℝ) = (Fintype.card Source.{0} : ℝ) ∧
  carried 8 (starTotal τ σ : ℝ) = (Fintype.card Sink.{0} : ℤ)

/-- **F — RETURNING AS THE ARROW IS A TOTAL OF EIGHT.** -/
theorem returnsAsTheArrow_iff (τ σ : Perm X) : ReturnsAsTheArrow τ σ ↔ starTotal τ σ = 8 := by
  unfold ReturnsAsTheArrow
  rw [RET.Philosophy.MinimalityIsTheArrowsTwoEnds.source_degree,
    RET.Philosophy.MinimalityIsTheArrowsTwoEnds.sink_degree]
  constructor
  · rintro ⟨h0, h1⟩
    have hc := carry_conserves 8 (starTotal τ σ : ℝ)
    rw [h0, h1] at hc
    have : ((starTotal τ σ : ℤ) : ℝ) = ((8 : ℤ) : ℝ) := by push_cast at hc ⊢; linarith
    exact_mod_cast this
  · intro h
    have h8 := carry_of_a_multiple_of_eight 1
    rw [h]
    norm_num at h8 ⊢
    exact h8

end law

/-! ## §2 — at an interior vertex -/

open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Sub)
open RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary (MeshGluing)
open RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo
  (StarFlag Interior rho sigma passS inv_rho_sigma the_star_count)

section vertex

variable {M : Type} [Fintype M] [DecidableEq M] {G : MeshGluing M} {v : M × Sub}

/-- **F — the vertex's turn and crossing back have the vertex's total.** -/
theorem starTotal_at (hI : Interior G v) : starTotal (rho (G := G) v) (sigma hI) = total hI := by
  have hsum := RET.Convergence.TheStarsCountingIdentity.sum_card_parts
    (RET.Convergence.TheExchangesThatConnectMustReturn.sameCycle_equivalence (passS hI))
  have hE : (Finset.univ.image (part (SameCycle (passS hI)))).card = cyc (passS hI) := rfl
  have hcast : (∑ P ∈ Finset.univ.image (part (SameCycle (passS hI))), (P.card : ℤ)) =
      (Fintype.card (StarFlag G v) : ℤ) := by exact_mod_cast hsum
  unfold starTotal total
  rw [inv_rho_sigma, Finset.sum_sub_distrib, Finset.sum_const, hE, nsmul_eq_mul, hcast]
  ring

/-- **F — A VERTEX RETURNING AS THE ARROW CARRIES ONE WINDING.** -/
theorem the_law_carries_one_winding (hI : Interior G v)
    (h : ReturnsAsTheArrow (rho (G := G) v) (sigma hI)) : windings hI = 1 := by
  have h2 := h.2
  rw [starTotal_at, RET.Philosophy.MinimalityIsTheArrowsTwoEnds.sink_degree] at h2
  exact h2

end vertex

/-! ## §3 — a returning gluing -/

/-- A **returning gluing**: a gluing every interior vertex of which returns as the arrow. -/
structure ReturningGluing (M : Type) [Fintype M] [DecidableEq M] extends MeshGluing M where
  returns_as_the_arrow : ∀ (v : M × Sub) (hI : Interior toMeshGluing v),
    ReturnsAsTheArrow (rho (G := toMeshGluing) v) (sigma hI)

section returning

variable {M : Type} [Fintype M] [DecidableEq M] (G : ReturningGluing M) {v : M × Sub}

/-- **F — at every interior vertex the corners less the crossings back plus the passages are two.** -/
theorem the_closure_count_is_two (hI : Interior G.toMeshGluing v) :
    (cyc (rho (G := G.toMeshGluing) v) : ℤ) - cyc (sigma hI) + cyc (passS hI) = 2 :=
  (windings_eq_one_iff hI).1.mp (the_law_carries_one_winding hI (G.returns_as_the_arrow v hI))

/-- **F — EVERY INTERIOR VERTEX CLOSES ONCE.** Every return step keeps closures apart, and the arranged
edges' lifted holonomies close once. -/
theorem every_interior_vertex_closes_once (hI : Interior G.toMeshGluing v) :
    RET.Convergence.TheReturnLegCarriesEveryClosure.TheReturnKeepsApart hI ∧
    ∃ xs : List (List (StarFlag G.toMeshGluing v) × StarFlag G.toMeshGluing v),
      (xs.Pairwise fun e f => ¬ SameCycle (passS hI) e.2 f.2) ∧
      (∀ z, ∃ e ∈ xs, SameCycle (passS hI) e.2 z) ∧
      RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce.ClosesOnce
        (xs.reverse.map (RET.Convergence.TheStarsLiftedHolonomiesCloseOnce.edgeOf hI)) :=
  one_winding_closes_once hI (the_law_carries_one_winding hI (G.returns_as_the_arrow v hI))

/-- **F — THE LONE SINGULAR EDGE.** At every interior vertex, if every edge cycle but one has passage
period `4` modulo `8`, so has that one. -/
theorem the_lone_singular_edge (hI : Interior G.toMeshGluing v) (x₀ : StarFlag G.toMeshGluing v)
    (hothers : ∀ y, ¬ SameCycle (passS hI) x₀ y → Function.minimalPeriod (passS hI) y % 8 = 4) :
    Function.minimalPeriod (passS hI) x₀ % 8 = 4 :=
  RET.Convergence.TheReturnLegCarriesEveryClosure.the_lone_singular_edge_of_the_return hI
    (every_interior_vertex_closes_once G hI).1 x₀ hothers

end returning

/-! ## §4 — the regular block's star returns as the arrow -/

open RET.Convergence.TheStarsCountingIdentity (v₀ regular_interior the_regular_counts regular_card)
open RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary (regular)

/-- **F — THE REGULAR BLOCK'S STAR RETURNS AS THE ARROW.** -/
theorem the_regular_star_returns_as_the_arrow :
    ReturnsAsTheArrow (rho (G := regular) v₀) (sigma regular_interior) := by
  rw [returnsAsTheArrow_iff]
  obtain ⟨h8, -, h6⟩ := the_regular_counts
  unfold starTotal
  rw [inv_rho_sigma, h8, h6, regular_card]
  norm_num

/-! ## §5 — star data that carries no such return -/

/-- The turn on forty-two flags. -/
def rhoL : List (Fin 42) :=
  [1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24,
   28, 29, 27, 31, 32, 30, 34, 35, 33, 37, 38, 36, 40, 41, 39]

/-- The crossing back on forty-two flags. -/
def sigL : List (Fin 42) :=
  [34, 11, 3, 2, 12, 37, 40, 17, 9, 8, 18, 1, 4, 23, 15, 14, 24, 7, 10, 29, 21, 20, 30, 13, 16, 35,
   27, 26, 36, 19, 22, 41, 33, 32, 0, 25, 28, 5, 39, 38, 6, 31]

def rf (i : Fin 42) : Fin 42 := rhoL.get ⟨i, by simp [rhoL]⟩
def sf (i : Fin 42) : Fin 42 := sigL.get ⟨i, by simp [sigL]⟩

/-- The turn. -/
def tρ : Perm (Fin 42) := ⟨rf, fun i => rf (rf i), by decide, by decide⟩

/-- The crossing back. -/
def tσ : Perm (Fin 42) := ⟨sf, sf, by decide, by decide⟩

/-- **F — the turn's cube is the identity and it moves every flag; the crossing back is an involution
moving every flag.** -/
theorem the_data_is_star_data :
    (∀ x, tρ (tρ (tρ x)) = x) ∧ (∀ x, tρ x ≠ x) ∧ (∀ x, tσ (tσ x) = x) ∧ (∀ x, tσ x ≠ x) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Moves from a flag: `true` the inverse turn, `false` the crossing back. -/
def applyMoves (x : Fin 42) : List Bool → Fin 42
  | [] => x
  | b :: l => applyMoves (if b then tρ⁻¹ x else tσ x) l

theorem applyMoves_linked (l : List Bool) (x : Fin 42) :
    Relation.EqvGen (fun u w => w = tρ⁻¹ u ∨ w = tσ u) x (applyMoves x l) := by
  induction l generalizing x with
  | nil => exact Relation.EqvGen.refl x
  | cons b l ih =>
      refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ?_) (ih _)
      cases b
      · exact Or.inr rfl
      · exact Or.inl rfl

/-- A path from the first flag to each flag. -/
def paths : List (List Bool) :=
  [[], [true, true], [true], [true, false], [true, false, true, true], [true, false, true],
   [false, true, false, true, false, true, false], [true, true, false, true, true, false, true],
   [true, true, false, true, true, false], [true, true, false, true, true], [true, true, false, true],
   [true, true, false], [true, false, true, true, false], [true, false, true, true, false, true, true],
   [true, false, true, true, false, true], [true, false, true, true, false, true, false],
   [false, true, true, false, true, false], [true, true, false, true, true, false, true, false],
   [true, true, false, true, false], [true, true, false, true, false, true, true],
   [true, true, false, true, false, true], [true, true, false, true, false, true, false],
   [false, true, false, true, true, false], [true, true, false, true, false, true, false, true],
   [false, true, true, false, true], [false, true, true, false], [false, true, true, false, true, true],
   [true, false, true, false, true, false, true], [true, false, true, false, true, false],
   [true, true, false, true, false, true, true, false], [false, true, false, true, true],
   [false, true, false, true], [false, true, false], [false, true], [false], [false, true, true],
   [true, false, true, false, true], [true, false, true, false], [true, false, true, false, true, true],
   [true, false, true, false, true, true, false], [false, true, false, true, false, true],
   [false, true, false, true, false]]

set_option maxRecDepth 100000 in
theorem paths_reach : ∀ i : Fin 42, applyMoves 0 (paths.getD i []) = i := by decide +kernel

/-- **F — the inverse turn and the crossing back connect the flags.** -/
theorem the_data_is_connected (x y : Fin 42) :
    Relation.EqvGen (fun u w => w = tρ⁻¹ u ∨ w = tσ u) x y := by
  have hx := applyMoves_linked (paths.getD x []) 0
  have hy := applyMoves_linked (paths.getD y []) 0
  rw [paths_reach] at hx hy
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hx) hy

set_option maxRecDepth 100000 in
theorem cyc_turn : cyc tρ = 14 := by decide +kernel

set_option maxRecDepth 100000 in
theorem cyc_inverse_turn : cyc tρ⁻¹ = 14 := by decide +kernel

set_option maxRecDepth 100000 in
theorem cyc_crossing_back : cyc tσ = 21 := by decide +kernel

set_option maxRecDepth 100000 in
theorem cyc_passage : cyc (tρ⁻¹ * tσ) = 7 := by decide +kernel

/-- **F — the corners less the crossings back plus the passages are nothing, and the total is `0`.** -/
theorem the_data_counts_nothing :
    (cyc tρ : ℤ) - cyc tσ + cyc (tρ⁻¹ * tσ) = 0 ∧ starTotal tρ tσ = 0 := by
  unfold starTotal
  rw [cyc_turn, cyc_crossing_back, cyc_passage, Fintype.card_fin]
  norm_num

/-- **F — THE DATA DOES NOT RETURN AS THE ARROW.** -/
theorem the_data_does_not_return_as_the_arrow : ¬ ReturnsAsTheArrow tρ tσ := by
  rw [returnsAsTheArrow_iff, the_data_counts_nothing.2]
  norm_num

/-- **F — AND ITS RETURN DOES NOT KEEP CLOSURES APART.** -/
theorem its_return_does_not_keep_closures_apart :
    ¬ RET.Convergence.TheReturnLegCarriesEveryClosure.ReturnKeepsApart tρ⁻¹ tσ := by
  intro h
  have hc := (RET.Convergence.TheReturnLegCarriesEveryClosure.the_return_arrangement
    (ρ := tρ⁻¹) (σ := tσ) (by decide) (by decide) h the_data_is_connected).2
  rw [cyc_passage, cyc_inverse_turn, Fintype.card_fin] at hc
  omega

/-! ## §6 — capstone -/

/-- **F (capstone) — the vertex's return is one passage of the arrow.**

(i) Star data returns as the arrow — its total carried at the lift's period lands at the arrow's source
degree with carried count the arrow's sink degree — exactly when its total is eight.
(ii) In a returning gluing every interior vertex has closure count two and closes once.
(iii) The regular block's star returns as the arrow.
(iv) There is connected star data, the turn of order three and the crossing back an involution, both
moving every flag, whose total is `0`: it does not return as the arrow, and its return does not keep
closures apart. -/
theorem the_vertexs_return_is_one_passage_of_the_arrow :
    (∀ {X : Type} [Fintype X] [DecidableEq X] (τ σ : Perm X),
      ReturnsAsTheArrow τ σ ↔ starTotal τ σ = 8) ∧
    (∀ {M : Type} [Fintype M] [DecidableEq M] (G : ReturningGluing M) (v : M × Sub)
      (hI : Interior G.toMeshGluing v),
      (cyc (rho (G := G.toMeshGluing) v) : ℤ) - cyc (sigma hI) + cyc (passS hI) = 2) ∧
    ReturnsAsTheArrow (rho (G := regular) v₀) (sigma regular_interior) ∧
    ((∀ x, tρ (tρ (tρ x)) = x) ∧ (∀ x, tρ x ≠ x) ∧ (∀ x, tσ (tσ x) = x) ∧ (∀ x, tσ x ≠ x)) ∧
    (∀ x y : Fin 42, Relation.EqvGen (fun u w => w = tρ⁻¹ u ∨ w = tσ u) x y) ∧
    ¬ ReturnsAsTheArrow tρ tσ ∧
    ¬ RET.Convergence.TheReturnLegCarriesEveryClosure.ReturnKeepsApart tρ⁻¹ tσ :=
  ⟨fun τ σ => returnsAsTheArrow_iff τ σ, fun G v hI => the_closure_count_is_two G hI,
   the_regular_star_returns_as_the_arrow, the_data_is_star_data, the_data_is_connected,
   the_data_does_not_return_as_the_arrow, its_return_does_not_keep_closures_apart⟩

/-! ## Axiom footprint -/

#print axioms returnsAsTheArrow_iff
#print axioms starTotal_at
#print axioms the_law_carries_one_winding
#print axioms the_closure_count_is_two
#print axioms every_interior_vertex_closes_once
#print axioms the_lone_singular_edge
#print axioms the_regular_star_returns_as_the_arrow
#print axioms the_data_is_star_data
#print axioms the_data_is_connected
#print axioms the_data_counts_nothing
#print axioms the_data_does_not_return_as_the_arrow
#print axioms its_return_does_not_keep_closures_apart
#print axioms the_vertexs_return_is_one_passage_of_the_arrow

end RET.Convergence.TheVertexsReturnIsOnePassageOfTheArrow
