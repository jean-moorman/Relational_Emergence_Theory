/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheEdgeHolonomyIsTheQuarterTurnFromWithinAndFromOutside — the two-way products of the steps, with the
  real unit and their negatives, are eight units closed under the doubling's product and associating;
  around an edge, read from within, the holonomy is the quarter-turn `u` acting by one-sided product,
  closing at every fourth passage; read from outside it is `1 + u` acting by conjugation — the same
  rotation of the link — whose fourth power is the real unit's negative times four: a full turn lifts to
  the half-turn's sign, and two full turns close it

## §1 — the even units

The two-way products of the steps, `quarter k`, with the real unit and the negatives, are eight units
(`evenUnits`), closed under the product (`evenUnits_closed`) and associating (`evenUnits_associate`).
Each two-way product squares to the real unit's negative (`quarter_sq_neg`).

## §2 — from within

The **within holonomy** after `d` passages is `u` taken `d` times on the right (`uPow`). It repeats every
four (`uPow_add_four`) and is the real unit exactly when four divides `d` (`uPow_eq_one_iff`).

## §3 — from outside

The **outside lift** is `q = 1 + u` (`lift`). Conjugating by it is right multiplication by `−u` on the
edge's link (`the_lift_turns_the_link`), so it is the same quarter-turn read from the other side. It
squares to twice the quarter-turn (`lift_sq`): it is the quarter-turn's square root, up to the radial
scale `2`. So after `2d` passages the outside lift is the within holonomy after `d`, scaled by `2^d`
(`qPow_two_mul`), and after `4m` passages it is `4^m` times the real unit for even `m` and times its
negative for odd `m` (`qPow_at_closure`).

## §4 — the two presentations

Both close the link after four passages. From within the closure is the real unit; from outside it is the
real unit's negative, the half-turn's sign, and only eight passages bring it back positive
(`the_two_presentations`). An edge's outside lift has a regular edge's sign exactly when its passages
number `4 mod 8` (`same_sign_as_a_regular_edge_iff`). On the regular star every edge has four passages,
so every outside lift carries the half-turn's sign, and there are six, an even number
(`the_regular_star_lifts_to_the_real_unit`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheEdgeHolonomyIsTheQuarterTurnFromWithinAndFromOutside

open RET.Convergence.TheAmbientIsForcedByItsEquilibriumAndItsWeld
open RET.Convergence.TheExchangesThatConnectMustReturn (cyc)

abbrev OO := RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.OO

/-! ## §1 — the even units -/

/-- The **even units**: the real unit, the three two-way products, and their negatives. -/
def evenUnits : List OO :=
  [one, -one, quarter 0, -quarter 0, quarter 1, -quarter 1, quarter 2, -quarter 2]

/-- **F — the even units are closed under the doubling's product.** -/
theorem evenUnits_closed : ∀ a ∈ evenUnits, ∀ b ∈ evenUnits, a * b ∈ evenUnits := by decide

/-- **F — and they associate.** -/
theorem evenUnits_associate :
    ∀ a ∈ evenUnits, ∀ b ∈ evenUnits, ∀ c ∈ evenUnits, (a * b) * c = a * (b * c) := by decide

/-- **F — each two-way product squares to the real unit's negative.** -/
theorem quarter_sq_neg (k : Fin 3) : quarter k * quarter k = -one := by revert k; decide

/-! ## §2 — from within -/

/-- The **within holonomy** after `d` passages: the quarter-turn taken `d` times on the right. -/
def uPow (k : Fin 3) (d : ℕ) : OO := (fun x => x * quarter k)^[d] one

theorem uPow_succ (k : Fin 3) (d : ℕ) : uPow k (d + 1) = uPow k d * quarter k := by
  unfold uPow; rw [Function.iterate_succ_apply']

/-- **F — it repeats every four.** -/
theorem uPow_add_four (k : Fin 3) (d : ℕ) : uPow k (d + 4) = uPow k d := by
  induction d with
  | zero => revert k; decide
  | succ d ih => rw [show d + 1 + 4 = (d + 4) + 1 by ring, uPow_succ, ih, uPow_succ]

theorem uPow_mod (k : Fin 3) (d : ℕ) : uPow k d = uPow k (d % 4) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
      rcases Nat.lt_or_ge d 4 with h | h
      · rw [Nat.mod_eq_of_lt h]
      · obtain ⟨e, rfl⟩ : ∃ e, d = e + 4 := ⟨d - 4, by omega⟩
        rw [uPow_add_four, ih e (by omega), show (e + 4) % 4 = e % 4 by omega]

/-- **F — FROM WITHIN THE HOLONOMY CLOSES EXACTLY WHEN FOUR DIVIDES THE PASSAGES.** -/
theorem uPow_eq_one_iff (k : Fin 3) (d : ℕ) : uPow k d = one ↔ d % 4 = 0 := by
  rw [uPow_mod]
  have h4 : d % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize d % 4 = r at h4 ⊢
  revert k r; decide

/-! ## §3 — from outside -/

/-- The **outside lift** of an edge's quarter-turn. -/
def lift (k : Fin 3) : OO := one + quarter k

/-- **F — CONJUGATING BY THE LIFT IS THE QUARTER-TURN ON THE LINK.** On every signed step of another step,
`q x = (x · (−u)) q`. -/
theorem the_lift_turns_the_link (k : Fin 3) (a : SignedStep) (h : a.1 ≠ k) :
    lift k * sunit a = (sunit a * (-quarter k)) * lift k := by
  revert k a; decide

/-- **F — the lift squares to twice the quarter-turn**: it is the quarter-turn's square root, up to the
radial scale `2`. -/
theorem lift_sq (k : Fin 3) : lift k * lift k = (2 : ℤ) • quarter k := by revert k; decide

/-- The **outside lift** after `d` passages: the lift taken `d` times on the right. -/
def qPow (k : Fin 3) (d : ℕ) : OO := (fun x => x * lift k)^[d] one

theorem qPow_succ (k : Fin 3) (d : ℕ) : qPow k (d + 1) = qPow k d * lift k := by
  unfold qPow; rw [Function.iterate_succ_apply']

theorem uPow_mem (k : Fin 3) (d : ℕ) :
    uPow k d = one ∨ uPow k d = -one ∨ uPow k d = quarter k ∨ uPow k d = -quarter k := by
  rw [uPow_mod]
  have h4 : d % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize d % 4 = r at h4 ⊢
  revert k r; decide

theorem lift_twice (k : Fin 3) (y : OO)
    (hy : y = one ∨ y = -one ∨ y = quarter k ∨ y = -quarter k) :
    (y * lift k) * lift k = (2 : ℤ) • (y * quarter k) := by
  have key : ∀ k : Fin 3, ∀ y ∈ [one, -one, quarter k, -quarter k],
      (y * lift k) * lift k = (2 : ℤ) • (y * quarter k) := by decide
  apply key k y
  rcases hy with h | h | h | h <;> simp [h]

/-- **F — THE OUTSIDE LIFT SQUARES TO THE WITHIN HOLONOMY.** After `2d` passages the outside lift is the
within holonomy after `d`, scaled by `2^d`. -/
theorem qPow_two_mul (k : Fin 3) (d : ℕ) : qPow k (2 * d) = ((2 : ℤ) ^ d) • uPow k d := by
  induction d with
  | zero => simp [qPow, uPow]
  | succ d ih =>
      rw [show 2 * (d + 1) = 2 * d + 1 + 1 by ring, qPow_succ, qPow_succ, ih, smul_mul_assoc,
        smul_mul_assoc, lift_twice k (uPow k d) (uPow_mem k d), smul_smul, uPow_succ, pow_succ]

theorem uPow_two (k : Fin 3) : uPow k 2 = -one := by revert k; decide

/-- **F — AT CLOSURE THE OUTSIDE LIFT CARRIES THE HALF-TURN'S SIGN.** After `4m` passages the outside lift
is `4^m` times the real unit when `m` is even and times its negative when `m` is odd. -/
theorem qPow_at_closure (k : Fin 3) (m : ℕ) :
    qPow k (4 * m) = ((4 : ℤ) ^ m) • (if m % 2 = 0 then one else -one) := by
  rw [show 4 * m = 2 * (2 * m) by ring, qPow_two_mul, uPow_mod,
    show (2 : ℤ) ^ (2 * m) = 4 ^ m by rw [pow_mul]; norm_num]
  congr 1
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [show 2 * (j + j) % 4 = 0 by omega, if_pos (by omega)]; rfl
  · rw [show 2 * (2 * j + 1) % 4 = 2 by omega, if_neg (by omega), uPow_two]

/-! ## §4 — the two presentations -/

/-- **F — THE TWO PRESENTATIONS.** Around an edge, from within the holonomy closes at every fourth
passage and the closure is the real unit; from outside the same quarter-turn of the link, lifted, is the
quarter-turn's square root, and at the first closure, four passages, it is the real unit's negative —
the half-turn's sign — returning positive only at eight. -/
theorem the_two_presentations (k : Fin 3) :
    (∀ d : ℕ, uPow k d = one ↔ d % 4 = 0) ∧
    (∀ a : SignedStep, a.1 ≠ k → lift k * sunit a = (sunit a * (-quarter k)) * lift k) ∧
    (lift k * lift k = (2 : ℤ) • quarter k) ∧
    (∀ d : ℕ, qPow k (2 * d) = ((2 : ℤ) ^ d) • uPow k d) ∧
    qPow k 4 = (4 : ℤ) • (-one) ∧ qPow k 8 = (16 : ℤ) • one := by
  refine ⟨uPow_eq_one_iff k, the_lift_turns_the_link k, lift_sq k, qPow_two_mul k, ?_, ?_⟩
  · have := qPow_at_closure k 1; simpa using this
  · have := qPow_at_closure k 2; norm_num at this; exact this

/-- **F — an edge's lift at closure has a regular edge's sign exactly when its passages number
`4 mod 8`.** A regular edge has four. -/
theorem same_sign_as_a_regular_edge_iff (k : Fin 3) (m : ℕ) :
    (if m % 2 = 0 then one else -one) = (if (1 : ℕ) % 2 = 0 then one else -one) ↔ (4 * m) % 8 = 4 := by
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [if_pos (by omega), if_neg (by omega)]
    constructor
    · intro h; exact absurd h (by decide)
    · intro h; omega
  · rw [if_neg (by omega), if_neg (by omega)]
    constructor
    · intro _; omega
    · intro _; rfl

open RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange (pass cyc_pass pass_part_card)

/-- **F — on the regular star every edge has four passages, so every outside lift carries the half-turn's
sign, and the edges are six, an even number.** -/
theorem the_regular_star_lifts_to_the_real_unit :
    (∀ x, (RET.Convergence.TheExchangesThatConnectMustReturn.part (Equiv.Perm.SameCycle pass) x).card = 4) ∧
    (∀ k : Fin 3, qPow k 4 = (4 : ℤ) • (-one)) ∧ cyc pass = 6 ∧ Even (cyc pass) :=
  ⟨pass_part_card, fun k => (the_two_presentations k).2.2.2.2.1, cyc_pass, by rw [cyc_pass]; decide⟩

/-! ## Axiom footprint -/

#print axioms evenUnits_closed
#print axioms evenUnits_associate
#print axioms uPow_eq_one_iff
#print axioms the_lift_turns_the_link
#print axioms lift_sq
#print axioms qPow_two_mul
#print axioms qPow_at_closure
#print axioms the_two_presentations
#print axioms same_sign_as_a_regular_edge_iff
#print axioms the_regular_star_lifts_to_the_real_unit

end RET.Convergence.TheEdgeHolonomyIsTheQuarterTurnFromWithinAndFromOutside
