/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheHalvesAlternateAroundEachDirection — at a vertex the octants are the subsets and the directions are
  the faces; each octant touches three directions and each direction four octants; adjacent octants lie in
  opposite halves of the doubling, so around each direction the octants alternate between the two closing
  figures; and a cycle of octants around a direction, closed up to a turn, has odd length exactly when
  that turn exchanges the halves, which is exactly when it is pair-supported

## §1 — octants, directions, incidence

An octant is a subset; a direction is a face; an octant touches a direction when it lies on that face.
Each octant touches exactly three directions, one per vertex of the trinary (`each_octant_touches_three`);
each direction is touched by exactly four octants (`each_direction_touches_four`); and the incidences
number `8 · 3 = 6 · 4` (`the_incidences_agree`).

## §2 — adjacent octants lie in opposite halves

Two octants at distance one — differing in one vertex — have opposite parity (`adjacent_flips_parity`).
On each face, every octant has exactly two neighbours at distance one (`each_octant_has_two_neighbours_on_a_face`),
so the four octants around a direction form one cycle, and along it the parity alternates: two in each
half (`TheClosingFigureAndItsMirrorAreTheDoublingsHalves.face_parity_split`).

## §3 — the parity law around a direction

Along any path of adjacent octants the parity after `k` steps is the starting parity changed `k` times
(`parity_along_a_path`). If such a path of `k` steps closes up to a turn — its start is the turn's image of
its end — then `k` is odd exactly when the turn is pair-supported (`odd_cycle_iff_pair_turn`). With no
turn, the cycle has even length (`untwisted_cycle_is_even`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheHalvesAlternateAroundEachDirection

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (HH)
open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves
  (Sub Face parity parity_symmDiff dist onFace faceSet face_parity_split)
open RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels
  (levelElements act supportSize exchanges_the_halves_iff_pair)

/-! ## §1 — octants, directions, incidence -/

/-- The directions an octant touches. -/
def directionsOf (S : Sub) : Finset Face := Finset.univ.filter (fun f => onFace f S = true)

/-- **F — each octant touches exactly three directions.** -/
theorem each_octant_touches_three : ∀ S : Sub, (directionsOf S).card = 3 := by decide

/-- **F — each direction is touched by exactly four octants.** -/
theorem each_direction_touches_four : ∀ f : Face, (faceSet f).card = 4 := by decide

/-- **F — the incidences agree: eight octants times three, six directions times four.** -/
theorem the_incidences_agree :
    (Finset.univ.filter (fun p : Sub × Face => onFace p.2 p.1 = true)).card = 8 * 3 ∧
    (Finset.univ.filter (fun p : Sub × Face => onFace p.2 p.1 = true)).card = 6 * 4 := by
  refine ⟨by decide, by decide⟩

/-! ## §2 — adjacent octants lie in opposite halves -/

/-- **F — ADJACENT OCTANTS LIE IN OPPOSITE HALVES.** Two octants at distance one have opposite parity. -/
theorem adjacent_flips_parity (S T : Sub) (h : dist S T = 1) : parity T = !parity S := by
  have hT : T = symmDiff S (symmDiff S T) := by rw [symmDiff_symmDiff_cancel_left]
  have hD : parity (symmDiff S T) = true := by
    have hc : (symmDiff S T).card = 1 := h
    show decide (Odd (symmDiff S T).card) = true
    rw [hc]; decide
  rw [hT, parity_symmDiff, hD]
  cases parity S <;> rfl

/-- **F — on each face, every octant has exactly two neighbours at distance one.** -/
theorem each_octant_has_two_neighbours_on_a_face :
    ∀ f : Face, ∀ S ∈ faceSet f, ((faceSet f).filter (fun T => dist S T = 1)).card = 2 := by
  decide

/-! ## §3 — the parity law around a direction -/

/-- **F — along a path of adjacent octants the parity changes at every step.** -/
theorem parity_along_a_path (o : ℕ → Sub) (k : ℕ) (h : ∀ i < k, dist (o i) (o (i + 1)) = 1) :
    parity (o k) = xor (parity (o 0)) (decide (Odd k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [adjacent_flips_parity (o k) (o (k + 1)) (h k (Nat.lt_succ_self k)),
        ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
      have hs : decide (Odd (k + 1)) = !decide (Odd k) := by
        rw [Bool.eq_iff_iff]; simp [Nat.odd_add_one]
      rw [hs]
      cases parity (o 0) <;> cases decide (Odd k) <;> rfl

/-- **F — THE PARITY LAW.** A path of `k` adjacent octants that closes up to a whole-level turn — its start
is the turn's image of its end — has odd length exactly when the turn is pair-supported, that is, exactly
when the turn exchanges the two halves. -/
theorem odd_cycle_iff_pair_turn (x : HH) (hx : x ∈ levelElements) (o : ℕ → Sub) (k : ℕ)
    (h : ∀ i < k, dist (o i) (o (i + 1)) = 1) (hclose : o 0 = act x (o k)) :
    Odd k ↔ supportSize x = 2 := by
  have h1 := parity_along_a_path o k h
  have h2 := exchanges_the_halves_iff_pair x hx (o k)
  rw [← hclose, h1] at h2
  have key : decide (Odd k) = decide (supportSize x = 2) := by
    revert h2
    generalize parity (o 0) = p
    generalize decide (Odd k) = a
    generalize decide (supportSize x = 2) = c
    cases p <;> cases a <;> cases c <;> decide
  exact decide_eq_decide.mp key

/-- **F — with no turn, the cycle has even length.** -/
theorem untwisted_cycle_is_even (o : ℕ → Sub) (k : ℕ) (h : ∀ i < k, dist (o i) (o (i + 1)) = 1)
    (hclose : o 0 = o k) : Even k := by
  have h1 := parity_along_a_path o k h
  rw [← hclose] at h1
  rcases Nat.even_or_odd k with he | ho
  · exact he
  · rcases hp : parity (o 0) <;> rw [hp] at h1 <;> simp [ho] at h1

/-! ## §4 — capstone -/

/-- **F (capstone) — the halves alternate around each direction.**

(i) Each octant touches three directions and each direction four octants; the incidences are `8·3 = 6·4`.
(ii) Adjacent octants lie in opposite halves, and on each face every octant has two neighbours: the four
octants around a direction form one alternating cycle.
(iii) Along a path of adjacent octants the parity changes at every step; a path closing up to a
whole-level turn has odd length exactly when the turn is pair-supported, and with no turn the length is
even. -/
theorem the_halves_alternate_around_each_direction :
    (∀ S : Sub, (directionsOf S).card = 3) ∧
    (∀ f : Face, (faceSet f).card = 4) ∧
    (∀ S T : Sub, dist S T = 1 → parity T = !parity S) ∧
    (∀ f : Face, ∀ S ∈ faceSet f, ((faceSet f).filter (fun T => dist S T = 1)).card = 2) ∧
    (∀ (x : HH), x ∈ levelElements → ∀ (o : ℕ → Sub) (k : ℕ),
      (∀ i < k, dist (o i) (o (i + 1)) = 1) → o 0 = act x (o k) → (Odd k ↔ supportSize x = 2)) ∧
    (∀ (o : ℕ → Sub) (k : ℕ), (∀ i < k, dist (o i) (o (i + 1)) = 1) → o 0 = o k → Even k) :=
  ⟨each_octant_touches_three, each_direction_touches_four, adjacent_flips_parity,
   each_octant_has_two_neighbours_on_a_face, odd_cycle_iff_pair_turn, untwisted_cycle_is_even⟩

/-! ## Axiom footprint -/

#print axioms each_octant_touches_three
#print axioms each_direction_touches_four
#print axioms the_incidences_agree
#print axioms adjacent_flips_parity
#print axioms each_octant_has_two_neighbours_on_a_face
#print axioms parity_along_a_path
#print axioms odd_cycle_iff_pair_turn
#print axioms untwisted_cycle_is_even
#print axioms the_halves_alternate_around_each_direction

end RET.Convergence.TheHalvesAlternateAroundEachDirection
