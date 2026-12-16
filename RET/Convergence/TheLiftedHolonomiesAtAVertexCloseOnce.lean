/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheLiftedHolonomiesAtAVertexCloseOnce — around an edge each cell steps by the lifted quarter-turn about
  the edge's axis; the edge's lifted holonomy is its steps against the one-winding closure of a loop around
  an edge, which lifted is `(1+i)⁴ = −1`; at an interior vertex the lifted holonomies of the edges through
  it, composed in the order the cells link them, close once, at `+1`; so a lone singular edge has lifted
  holonomy `+1`, its valence `≡ 4 (mod 8)`; a lone edge of valence eight has identity turn and lifted
  holonomy `−1`, excluded by the lift alone

## §1 — the step: the lifted quarter-turn about the first axis

`1 + i` keeps the first axis and carries the second axis to the third and the third to the negated second
(`one_plus_i_is_the_quarter_turn`): one quarter-turn about the first axis. Its powers repeat with period
eight (`cpow_period`), and its turn returns every axis exactly when the exponent is a multiple of four
(`turn_returns_iff`).

## §2 — the lifted holonomy of an edge

The loop around an edge closes in one winding of the circle: four quarter-turns, which lifted is
`(1+i)⁴ = −1` (`the_closure_lifted`). An edge of valence `d` steps `d` quarter-turns. Its **lifted
holonomy** is the steps against the closure, `holLift d = (1+i)^d · (1+i)⁴` (`holLift`), periodic in `d`
with period eight (`holLift_period`). It is `+1` exactly when `d ≡ 4 (mod 8)` (`holLift_eq_one_iff`); its
turn is the identity exactly when `d ≡ 0 (mod 4)` (`holLift_turn_identity_iff`).

## §3 — an edge along any direction

An edge along another direction carries its holonomy conjugated by an element sending the first axis
there (`conjBy`). The sign of that element does not matter (`conjBy_neg`), conjugation keeps `+1`
(`conjBy_one`), and a conjugate is `+1` only if the holonomy is (`conjBy_eq_one_iff`).

## §4 — the vertex closes once

An interior vertex's edges, in the order the cells link them, each with a frame element and a valence
(`Star`). It **closes once** when the conjugated lifted holonomies compose to `+1` (`ClosesOnce`): the
one-winding closure, taken once. If every edge but one has lifted holonomy `+1`, the composite is the
remaining one's conjugate (`composite_of_a_lone_edge`), so a lone singular edge has lifted holonomy `+1`
(`the_lone_edge_law`) and valence `≡ 4 (mod 8)` (`the_lone_edge_valence`).

## §5 — the lift decides what the turn cannot

A lone edge of valence eight has identity turn and lifted holonomy `−1`: closing once excludes it, and
the turn alone does not see it (`valence_eight_is_excluded_by_the_lift`). For valences one through seven
other than four the lift is not `+1` (`the_valences_that_occur`); valence twelve's lift is `+1`
(`valence_twelve_lift`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheWholeLevelsFiberOverTheDirections
import Mathlib

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (HH conj)
open RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels
  (mk levelElements rotOn axis vD vS vB turnTriple)
open RET.Convergence.TheWholeLevelsDoubleCoverTheTurns (comp cpow normalize comp_closed)

/-! ## §1 — the step: the lifted quarter-turn about the first axis -/

/-- The **lifted quarter-turn** about the first axis. -/
def q : HH := mk 1 1 0 0

/-- **F — `1 + i` is the quarter-turn about the first axis**: it keeps the first axis and carries the
second to the third and the third to the negated second. -/
theorem one_plus_i_is_the_quarter_turn :
    rotOn q (axis vD) = axis vD ∧ rotOn q (axis vS) = axis vB ∧ rotOn q (axis vB) = -axis vS := by
  refine ⟨by decide, by decide, by decide⟩

/-- **F — its powers repeat with period eight.** -/
theorem cpow_period (n : ℕ) : cpow q (n + 8) = cpow q n := by
  induction n with
  | zero => decide
  | succ n ih =>
      show comp q (cpow q (n + 8)) = comp q (cpow q n)
      rw [ih]

theorem cpow_mod (n : ℕ) : cpow q n = cpow q (n % 8) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 8
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      rw [cpow_period, ih m (by omega)]
      congr 1; omega

/-- **F — its turn returns every axis exactly when the exponent is a multiple of four.** -/
theorem turn_returns_iff (n : ℕ) :
    turnTriple (cpow q n) = (axis vD, axis vS, axis vB) ↔ n % 4 = 0 := by
  rw [cpow_mod]
  have h : n % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have h48 : n % 4 = (n % 8) % 4 := (Nat.mod_mod_of_dvd n (by norm_num : 4 ∣ 8)).symm
  rw [h48]
  generalize n % 8 = m at h ⊢
  interval_cases m <;> decide

/-! ## §2 — the lifted holonomy of an edge -/

/-- **F — the one-winding closure of a loop around an edge, lifted**: four quarter-turns, `−1`. -/
theorem the_closure_lifted : cpow q 4 = mk (-1) 0 0 0 := by decide

/-- The **lifted holonomy** of an edge of valence `d`: its `d` quarter-turn steps, against the closure. -/
def holLift (d : ℕ) : HH := comp (cpow q d) (cpow q 4)

/-- **F — the lifted holonomy is periodic in the valence with period eight.** -/
theorem holLift_period (d : ℕ) : holLift d = holLift (d % 8) := by
  unfold holLift; rw [cpow_mod d]

/-- **F — a regular edge, valence four, has lifted holonomy `+1`.** -/
theorem holLift_four : holLift 4 = mk 1 0 0 0 := by decide

/-- **F — THE LIFTED HOLONOMY IS `+1` EXACTLY WHEN THE VALENCE IS `4` MODULO `8`.** -/
theorem holLift_eq_one_iff (d : ℕ) : holLift d = mk 1 0 0 0 ↔ d % 8 = 4 := by
  rw [holLift_period]
  have h : d % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize d % 8 = m at h ⊢
  interval_cases m <;> decide

/-- **F — its turn is the identity exactly when the valence is a multiple of four**: the turn group sees
only the valence modulo four. -/
theorem holLift_turn_identity_iff (d : ℕ) :
    turnTriple (holLift d) = (axis vD, axis vS, axis vB) ↔ d % 4 = 0 := by
  rw [holLift_period]
  have h : d % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have h48 : d % 4 = (d % 8) % 4 := (Nat.mod_mod_of_dvd d (by norm_num : 4 ∣ 8)).symm
  rw [h48]
  generalize d % 8 = m at h ⊢
  interval_cases m <;> decide

theorem holLift_mem (d : ℕ) : holLift d ∈ levelElements := by
  rw [holLift_period]
  have h : d % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize d % 8 = m at h ⊢
  interval_cases m <;> decide

/-! ## §3 — an edge along any direction -/

/-- The inverse of a whole-level element: its conjugate, magnitude divided out. -/
def inv (s : HH) : HH := normalize (conj s)

/-- A holonomy carried to another direction by a frame element. -/
def conjBy (s h : HH) : HH := comp (comp s h) (inv s)

/-- **F — the sign of the frame element does not matter.** -/
theorem conjBy_neg : ∀ s ∈ levelElements, ∀ h ∈ levelElements, conjBy (-s) h = conjBy s h := by
  decide +kernel

/-- **F — conjugation keeps `+1`.** -/
theorem conjBy_one : ∀ s ∈ levelElements, conjBy s (mk 1 0 0 0) = mk 1 0 0 0 := by decide

/-- **F — and a conjugate is `+1` only if the holonomy is.** -/
theorem conjBy_eq_one_iff : ∀ s ∈ levelElements, ∀ h ∈ levelElements,
    (conjBy s h = mk 1 0 0 0 ↔ h = mk 1 0 0 0) := by
  decide +kernel

theorem conjBy_mem : ∀ s ∈ levelElements, ∀ h ∈ levelElements, conjBy s h ∈ levelElements := by
  decide +kernel

/-! ## §4 — the vertex closes once -/

/-- An edge through a vertex: a frame element carrying the first axis onto it, and its valence. -/
structure Edge where
  frame : HH
  frame_mem : frame ∈ levelElements
  valence : ℕ

/-- The edge's lifted holonomy, in the common frame. -/
def Edge.lift (e : Edge) : HH := conjBy e.frame (holLift e.valence)

theorem Edge.lift_mem (e : Edge) : e.lift ∈ levelElements :=
  conjBy_mem e.frame e.frame_mem _ (holLift_mem e.valence)

/-- The composite of a list of elements, in order. -/
def composite : List HH → HH
  | [] => mk 1 0 0 0
  | h :: t => comp h (composite t)

theorem composite_mem (l : List HH) (hl : ∀ x ∈ l, x ∈ levelElements) :
    composite l ∈ levelElements := by
  induction l with
  | nil => decide
  | cons h t ih =>
      exact comp_closed h (hl h (List.mem_cons_self ..)) _
        (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

/-- An interior vertex's edges, in the order the cells link them. -/
abbrev Star := List Edge

/-- **The vertex closes once**: the lifted holonomies, composed in order, are `+1` — the one-winding
closure taken once. -/
def ClosesOnce (st : Star) : Prop := composite (st.map Edge.lift) = mk 1 0 0 0

theorem comp_one_left : ∀ x ∈ levelElements, comp (mk 1 0 0 0) x = x := by decide

theorem comp_one_right : ∀ x ∈ levelElements, comp x (mk 1 0 0 0) = x := by decide

/-- **F — with every edge but one at `+1`, the composite is the remaining edge's lift.** -/
theorem composite_of_a_lone_edge (pre post : Star) (e : Edge)
    (hpre : ∀ f ∈ pre, f.lift = mk 1 0 0 0) (hpost : ∀ f ∈ post, f.lift = mk 1 0 0 0) :
    composite ((pre ++ e :: post).map Edge.lift) = e.lift := by
  have hpost' : composite (post.map Edge.lift) = mk 1 0 0 0 := by
    induction post with
    | nil => rfl
    | cons f t ih =>
        show comp f.lift (composite (t.map Edge.lift)) = _
        rw [hpost f (List.mem_cons_self ..), ih (fun g hg => hpost g (List.mem_cons_of_mem _ hg))]
        decide
  induction pre with
  | nil =>
      show comp e.lift (composite (post.map Edge.lift)) = e.lift
      rw [hpost', comp_one_right _ e.lift_mem]
  | cons f t ih =>
      show comp f.lift (composite ((t ++ e :: post).map Edge.lift)) = e.lift
      rw [hpre f (List.mem_cons_self ..), ih (fun g hg => hpre g (List.mem_cons_of_mem _ hg)),
        comp_one_left _ e.lift_mem]

/-- **F — THE LONE-EDGE LAW.** At a vertex that closes once, an edge whose companions all have lifted
holonomy `+1` has lifted holonomy `+1` itself. -/
theorem the_lone_edge_law (pre post : Star) (e : Edge) (hc : ClosesOnce (pre ++ e :: post))
    (hpre : ∀ f ∈ pre, f.lift = mk 1 0 0 0) (hpost : ∀ f ∈ post, f.lift = mk 1 0 0 0) :
    holLift e.valence = mk 1 0 0 0 := by
  have h := composite_of_a_lone_edge pre post e hpre hpost
  unfold ClosesOnce at hc
  rw [h] at hc
  exact (conjBy_eq_one_iff e.frame e.frame_mem _ (holLift_mem _)).mp hc

/-- **F — so a lone singular edge has valence `≡ 4 (mod 8)`.** -/
theorem the_lone_edge_valence (pre post : Star) (e : Edge) (hc : ClosesOnce (pre ++ e :: post))
    (hpre : ∀ f ∈ pre, f.valence % 8 = 4) (hpost : ∀ f ∈ post, f.valence % 8 = 4) :
    e.valence % 8 = 4 := by
  have hone : ∀ f : Edge, f.valence % 8 = 4 → f.lift = mk 1 0 0 0 := fun f hf => by
    unfold Edge.lift
    rw [(holLift_eq_one_iff _).mpr hf]
    exact conjBy_one f.frame f.frame_mem
  exact (holLift_eq_one_iff _).mp
    (the_lone_edge_law pre post e hc (fun f hf => hone f (hpre f hf)) (fun f hf => hone f (hpost f hf)))

/-! ## §5 — the lift decides what the turn cannot -/

/-- **F — VALENCE EIGHT IS EXCLUDED BY THE LIFT ALONE.** Its turn is the identity, so the turn group
cannot exclude it; its lifted holonomy is `−1`, so a vertex where it stands alone does not close once. -/
theorem valence_eight_is_excluded_by_the_lift :
    turnTriple (holLift 8) = (axis vD, axis vS, axis vB) ∧ holLift 8 = mk (-1) 0 0 0 ∧
    ∀ (pre post : Star) (e : Edge), e.valence = 8 →
      (∀ f ∈ pre, f.valence % 8 = 4) → (∀ f ∈ post, f.valence % 8 = 4) →
      ¬ ClosesOnce (pre ++ e :: post) := by
  refine ⟨by decide, by decide, fun pre post e he hpre hpost hc => ?_⟩
  have := the_lone_edge_valence pre post e hc hpre hpost
  rw [he] at this
  exact absurd this (by decide)

/-- **F — for valences one through seven other than four, the lift is not `+1`**: these cannot stand
alone. -/
theorem the_valences_that_occur :
    ∀ d ∈ [1, 2, 3, 5, 6, 7], holLift d ≠ mk 1 0 0 0 := by decide

/-- **F — valence twelve's lift is `+1`**: closing once does not exclude it standing alone. -/
theorem valence_twelve_lift : holLift 12 = mk 1 0 0 0 := by decide

/-! ## §6 — capstone -/

/-- **F (capstone) — the lifted holonomies at a vertex close once.**

(i) `1 + i` is the quarter-turn about the first axis; its powers have period eight, and its turn returns
the axes exactly at multiples of four.
(ii) The one-winding closure of a loop around an edge, lifted, is `−1`; an edge's lifted holonomy is `+1`
exactly when its valence is `4` modulo `8`, while its turn is the identity exactly when the valence is a
multiple of four.
(iii) Carried to any direction by a frame element, the sign of the frame does not matter, and the conjugate
is `+1` exactly when the holonomy is.
(iv) At a vertex that closes once, a lone singular edge has lifted holonomy `+1` and valence `≡ 4 (mod 8)`.
(v) A lone edge of valence eight has identity turn and lifted holonomy `−1`, excluded by the lift alone. -/
theorem the_lifted_holonomies_at_a_vertex_close_once :
    (rotOn q (axis vD) = axis vD ∧ rotOn q (axis vS) = axis vB ∧ rotOn q (axis vB) = -axis vS) ∧
    (∀ n : ℕ, turnTriple (cpow q n) = (axis vD, axis vS, axis vB) ↔ n % 4 = 0) ∧
    cpow q 4 = mk (-1) 0 0 0 ∧
    (∀ d : ℕ, holLift d = mk 1 0 0 0 ↔ d % 8 = 4) ∧
    (∀ d : ℕ, turnTriple (holLift d) = (axis vD, axis vS, axis vB) ↔ d % 4 = 0) ∧
    (∀ s ∈ levelElements, ∀ h ∈ levelElements, conjBy (-s) h = conjBy s h) ∧
    (∀ (pre post : Star) (e : Edge), ClosesOnce (pre ++ e :: post) →
      (∀ f ∈ pre, f.valence % 8 = 4) → (∀ f ∈ post, f.valence % 8 = 4) → e.valence % 8 = 4) ∧
    (turnTriple (holLift 8) = (axis vD, axis vS, axis vB) ∧ holLift 8 = mk (-1) 0 0 0) :=
  ⟨one_plus_i_is_the_quarter_turn, turn_returns_iff, the_closure_lifted, holLift_eq_one_iff,
   holLift_turn_identity_iff, conjBy_neg, the_lone_edge_valence,
   ⟨valence_eight_is_excluded_by_the_lift.1, valence_eight_is_excluded_by_the_lift.2.1⟩⟩

/-! ## Axiom footprint -/

#print axioms one_plus_i_is_the_quarter_turn
#print axioms cpow_period
#print axioms turn_returns_iff
#print axioms the_closure_lifted
#print axioms holLift_eq_one_iff
#print axioms holLift_turn_identity_iff
#print axioms conjBy_neg
#print axioms conjBy_eq_one_iff
#print axioms composite_of_a_lone_edge
#print axioms the_lone_edge_law
#print axioms the_lone_edge_valence
#print axioms valence_eight_is_excluded_by_the_lift
#print axioms the_valences_that_occur
#print axioms valence_twelve_lift
#print axioms the_lifted_holonomies_at_a_vertex_close_once

end RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce
