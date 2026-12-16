/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheWholeLevelsDoubleCoverTheTurns — the forty-eight whole-level elements at unit magnitude compose,
  with the radial factor divided out, into a group of order forty-eight; each turn is given by exactly
  two of them, an element and its negative; a turn of order four is given by elements of order eight,
  whose fourth power is the negative of the real unit, lying over the identity turn; and the turns do not
  commute

## §1 — composing whole levels

The product of two whole-level elements, with its single magnitude divided out (`normalize`), is again a
whole-level element at unit magnitude (`comp_closed`). Turning by a product is turning by the second
factor and then by the first (`turn_mul`, over every pair of depth-2 elements), so the composed element's
turn is the composite of the two turns (`comp_turns`).

## §2 — two elements per turn

Two whole-level elements give the same turn exactly when they are equal or negatives
(`same_turn_iff`). The two giving the identity turn are the real unit and its negative
(`identity_turn_iff`).

## §3 — order eight, and the negative over the identity

The element `1 + i` of the pair stratum, composed with itself, gives `i`, then `−1`, then `−i`, and
returns to `1` only after eight compositions (`one_plus_i_has_order_eight`). Its turn has order four
(`its_turn_has_order_four`). So four quarter-turns, which return every axis, lift to `−1`.

## §4 — the turns do not commute

There are two whole-level elements whose turns, composed in the two orders, differ
(`the_turns_do_not_commute`): at depth 2, `i·j ≠ j·i`.

## §5 — the single-address and whole-level elements are the closing figure's cover

The elements supported on one address or on the whole level are closed under composition
(`the_odd_part_is_closed`), number twenty-four, and have no element of order eight
(`no_order_eight_there`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels
import Mathlib

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace RET.Convergence.TheWholeLevelsDoubleCoverTheTurns

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (HH conj)
open RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels
  (mk mul_mk conj_mk turn turn_mk levelElements turnTriple rotOn ndiv supportSize axis vD vS vB eq_mk
   mk_ext)

/-! ## §1 — composing whole levels -/

/-- The largest coefficient magnitude: the single magnitude of a whole-level element. -/
def maxAbs (q : HH) : ℤ := max (max |q.re.re| |q.re.im|) (max |q.im.re| |q.im.im|)

/-- A whole-level element with its magnitude divided out. -/
def normalize (q : HH) : HH := ndiv q (maxAbs q)

/-- **Composition** of whole-level elements: the product, its magnitude divided out. -/
def comp (s t : HH) : HH := normalize (s * t)

/-- **F — turning by a product is turning by the second factor, then by the first.** -/
theorem turn_mul (q r x : HH) : turn (q * r) x = turn q (turn r x) := by
  rw [eq_mk q, eq_mk r, eq_mk x]
  simp only [turn, mul_mk, conj_mk, mk_ext]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **F — whole levels compose to whole levels.** -/
theorem comp_closed : ∀ s ∈ levelElements, ∀ t ∈ levelElements, comp s t ∈ levelElements := by
  decide +kernel

/-- The turn of a composite, on the three axes. -/
def composeTriples (s t : HH) : HH × HH × HH :=
  (rotOn s (rotOn t (axis vD)), rotOn s (rotOn t (axis vS)), rotOn s (rotOn t (axis vB)))

/-- **F — the composed element's turn is the composite of the two turns.** -/
theorem comp_turns : ∀ s ∈ levelElements, ∀ t ∈ levelElements,
    turnTriple (comp s t) = composeTriples s t := by
  decide +kernel

/-! ## §2 — two elements per turn -/

/-- **F — TWO ELEMENTS PER TURN.** Two whole-level elements give the same turn exactly when they are
equal or negatives. -/
theorem same_turn_iff : ∀ s ∈ levelElements, ∀ t ∈ levelElements,
    (turnTriple s = turnTriple t ↔ (t = s ∨ t = -s)) := by
  decide +kernel

/-- **F — the identity turn is given by the real unit and its negative.** -/
theorem identity_turn_iff : ∀ s ∈ levelElements,
    (turnTriple s = (axis vD, axis vS, axis vB) ↔ (s = mk 1 0 0 0 ∨ s = mk (-1) 0 0 0)) := by
  decide

/-! ## §3 — order eight, and the negative over the identity -/

/-- Composing an element with itself `n` times. -/
def cpow (s : HH) : ℕ → HH
  | 0 => mk 1 0 0 0
  | n + 1 => comp s (cpow s n)

/-- **F — `1 + i` HAS ORDER EIGHT**: its powers are `1 + i`, `i`, …, its fourth power is `−1`, and only its
eighth is `1`. -/
theorem one_plus_i_has_order_eight :
    cpow (mk 1 1 0 0) 2 = mk 0 1 0 0 ∧ cpow (mk 1 1 0 0) 4 = mk (-1) 0 0 0 ∧
    cpow (mk 1 1 0 0) 8 = mk 1 0 0 0 ∧ ∀ n ∈ [1, 2, 3, 4, 5, 6, 7], cpow (mk 1 1 0 0) n ≠ mk 1 0 0 0 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- **F — its turn has order four, and its fourth power, `−1`, gives the identity turn.** -/
theorem its_turn_has_order_four :
    turnTriple (cpow (mk 1 1 0 0) 4) = (axis vD, axis vS, axis vB) ∧
    turnTriple (cpow (mk 1 1 0 0) 2) ≠ (axis vD, axis vS, axis vB) ∧
    mk 1 1 0 0 ∈ levelElements ∧ supportSize (mk 1 1 0 0) = 2 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ## §4 — the turns do not commute -/

/-- **F — THE TURNS DO NOT COMMUTE.** -/
theorem the_turns_do_not_commute :
    mk 0 1 0 0 * mk 0 0 1 0 ≠ mk 0 0 1 0 * mk 0 1 0 0 ∧
    composeTriples (mk 1 1 0 0) (mk 1 0 1 0) ≠ composeTriples (mk 1 0 1 0) (mk 1 1 0 0) := by
  refine ⟨by decide, by decide⟩

/-! ## §5 — the single-address and whole-level elements -/

/-- The elements supported on one address or on the whole level. -/
def oddPart : List HH := levelElements.filter (fun s => supportSize s ≠ 2)

/-- **F — they are closed under composition and number twenty-four.** -/
theorem the_odd_part_is_closed :
    (∀ s ∈ oddPart, ∀ t ∈ oddPart, comp s t ∈ oddPart) ∧ oddPart.length = 24 := by
  refine ⟨by decide +kernel, by decide⟩

/-- **F — and none of them has order eight**: each returns to `1` after four or after six
compositions. -/
theorem no_order_eight_there : ∀ s ∈ oddPart, cpow s 4 = mk 1 0 0 0 ∨ cpow s 6 = mk 1 0 0 0 := by
  decide

/-- **F — while `1 + i` returns after neither.** -/
theorem one_plus_i_is_not_there : cpow (mk 1 1 0 0) 4 ≠ mk 1 0 0 0 ∧ cpow (mk 1 1 0 0) 6 ≠ mk 1 0 0 0 := by
  refine ⟨by decide, by decide⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — the whole levels double-cover the turns.**

(i) Turning by a product is turning by one factor and then the other; whole levels compose to whole
levels, and the composite's turn is the composite of the turns.
(ii) Two whole-level elements give the same turn exactly when they are equal or negatives; the identity
turn is given by `1` and `−1`.
(iii) `1 + i` has order eight; its fourth power is `−1`, over the identity turn; its turn has order four.
(iv) The turns do not commute.
(v) The single-address and whole-level elements form a closed set of twenty-four with no element of order
eight. -/
theorem the_whole_levels_double_cover_the_turns :
    (∀ q r x : HH, turn (q * r) x = turn q (turn r x)) ∧
    (∀ s ∈ levelElements, ∀ t ∈ levelElements, comp s t ∈ levelElements) ∧
    (∀ s ∈ levelElements, ∀ t ∈ levelElements, turnTriple (comp s t) = composeTriples s t) ∧
    (∀ s ∈ levelElements, ∀ t ∈ levelElements, (turnTriple s = turnTriple t ↔ (t = s ∨ t = -s))) ∧
    (cpow (mk 1 1 0 0) 4 = mk (-1) 0 0 0 ∧ cpow (mk 1 1 0 0) 8 = mk 1 0 0 0) ∧
    (composeTriples (mk 1 1 0 0) (mk 1 0 1 0) ≠ composeTriples (mk 1 0 1 0) (mk 1 1 0 0)) ∧
    ((∀ s ∈ oddPart, ∀ t ∈ oddPart, comp s t ∈ oddPart) ∧ oddPart.length = 24) :=
  ⟨turn_mul, comp_closed, comp_turns, same_turn_iff,
   ⟨one_plus_i_has_order_eight.2.1, one_plus_i_has_order_eight.2.2.1⟩,
   the_turns_do_not_commute.2, the_odd_part_is_closed⟩

/-! ## Axiom footprint -/

#print axioms turn_mul
#print axioms comp_closed
#print axioms comp_turns
#print axioms same_turn_iff
#print axioms identity_turn_iff
#print axioms one_plus_i_has_order_eight
#print axioms its_turn_has_order_four
#print axioms the_turns_do_not_commute
#print axioms the_odd_part_is_closed
#print axioms no_order_eight_there
#print axioms one_plus_i_is_not_there
#print axioms the_whole_levels_double_cover_the_turns

end RET.Convergence.TheWholeLevelsDoubleCoverTheTurns
