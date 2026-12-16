/-
Copyright (c) 2026 RET program. GPL-3.0.

# AFoldOfTheDoubledRimFixesTwoPositions — on the doubled circle `ZMod (2n)`, the reflection
  `k ↦ 2a − k` is an involution fixing exactly two positions, `a` and `a + n`, for every `a` and every
  `n ≥ 1`; the two have the same parity exactly when `n` is even

## §1 — the fold

`fold a k = 2a − k` (`fold`) is an involution (`fold_involutive`).

## §2 — its fixed positions

`2x = 0` in `ZMod (2n)` exactly when `x` is `0` or `n` (`two_mul_eq_zero_iff`); so the fold fixes `k`
exactly when `k = a` or `k = a + n` (`fold_fixed_iff`); these are distinct (`a_ne_a_add_n`), and the
fold fixes exactly two positions (`fold_fixed_card`).

## §3 — their parities

The two fixed positions have the same parity exactly when `n` is even (`fixed_parities`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.AFoldOfTheDoubledRimFixesTwoPositions

variable (n : ℕ) [NeZero n]

instance : NeZero (2 * n) := ⟨by have := NeZero.ne n; omega⟩

/-! ## §1 — the fold -/

/-- The **fold** of the doubled circle about `a`. -/
def fold (a k : ZMod (2 * n)) : ZMod (2 * n) := 2 * a - k

/-- **F — the fold is an involution.** -/
theorem fold_involutive (a k : ZMod (2 * n)) : fold n a (fold n a k) = k := by
  unfold fold; ring

/-! ## §2 — its fixed positions -/

/-- **F — `2x = 0` exactly at `0` and `n`.** -/
theorem two_mul_eq_zero_iff (x : ZMod (2 * n)) : 2 * x = 0 ↔ x = 0 ∨ x = (n : ZMod (2 * n)) := by
  have hx : ((x.val : ℕ) : ZMod (2 * n)) = x := ZMod.natCast_zmod_val x
  have hlt := ZMod.val_lt x
  have hn := NeZero.ne n
  constructor
  · intro h
    have h2 : ((2 * x.val : ℕ) : ZMod (2 * n)) = 0 := by push_cast; rw [hx]; exact h
    rw [ZMod.natCast_eq_zero_iff] at h2
    have hdvd : n ∣ x.val := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp h2
    obtain ⟨t, ht⟩ := hdvd
    have ht2 : t < 2 := by
      by_contra hc
      have h3 : n * 2 ≤ n * t := Nat.mul_le_mul_left n (not_lt.mp hc)
      rw [← ht] at h3
      omega
    interval_cases t
    · left; rw [← hx, ht]; simp
    · right; rw [← hx, ht]; simp
  · rintro (rfl | rfl)
    · simp
    · have : ((2 * n : ℕ) : ZMod (2 * n)) = 0 := ZMod.natCast_self _
      push_cast at this
      exact this

/-- **F — THE FOLD FIXES `k` EXACTLY AT `a` AND AT `a + n`.** -/
theorem fold_fixed_iff (a k : ZMod (2 * n)) :
    fold n a k = k ↔ k = a ∨ k = a + (n : ZMod (2 * n)) := by
  unfold fold
  have e : 2 * a - k = k ↔ 2 * (k - a) = 0 := by
    constructor <;> intro h <;> linear_combination -h
  rw [e, two_mul_eq_zero_iff]
  constructor
  · rintro (h | h)
    · left; linear_combination h
    · right; linear_combination h
  · rintro (h | h)
    · left; linear_combination h
    · right; linear_combination h

/-- **F — the two fixed positions are distinct.** -/
theorem a_ne_a_add_n (a : ZMod (2 * n)) : a ≠ a + (n : ZMod (2 * n)) := by
  intro h
  have h0 : ((n : ℕ) : ZMod (2 * n)) = 0 := by linear_combination -h
  rw [ZMod.natCast_eq_zero_iff] at h0
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) h0
  have := NeZero.ne n
  omega

/-- **F — THE FOLD FIXES EXACTLY TWO POSITIONS**, for every centre and every `n ≥ 1`. -/
theorem fold_fixed_card (a : ZMod (2 * n)) :
    (Finset.univ.filter (fun k => fold n a k = k)).card = 2 := by
  have : Finset.univ.filter (fun k => fold n a k = k) = {a, a + (n : ZMod (2 * n))} := by
    ext k
    simp [fold_fixed_iff]
  rw [this, Finset.card_pair (a_ne_a_add_n n a)]

/-! ## §3 — their parities -/

theorem even_mod_iff (s : ℕ) : Even (s % (2 * n)) ↔ Even s := by
  simp only [Nat.even_iff]
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 n)]

/-- **F — THE TWO FIXED POSITIONS HAVE THE SAME PARITY EXACTLY WHEN `n` IS EVEN.** -/
theorem fixed_parities (a : ZMod (2 * n)) :
    (Even a.val ↔ Even (a + (n : ZMod (2 * n))).val) ↔ Even n := by
  have hn : (n : ZMod (2 * n)).val = n := by
    rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by have := NeZero.ne n; omega)
  rw [ZMod.val_add, hn, even_mod_iff, Nat.even_add]
  tauto

/-! ## §4 — capstone -/

/-- **F (capstone) — a fold of the doubled rim fixes two positions.**

(i) The fold `k ↦ 2a − k` of `ZMod (2n)` is an involution.
(ii) It fixes `k` exactly when `k = a` or `k = a + n`; these differ; so it fixes exactly two positions.
(iii) The two have the same parity exactly when `n` is even. -/
theorem a_fold_of_the_doubled_rim_fixes_two_positions (a : ZMod (2 * n)) :
    (∀ k, fold n a (fold n a k) = k) ∧
    (∀ k, fold n a k = k ↔ k = a ∨ k = a + (n : ZMod (2 * n))) ∧
    (Finset.univ.filter (fun k => fold n a k = k)).card = 2 ∧
    ((Even a.val ↔ Even (a + (n : ZMod (2 * n))).val) ↔ Even n) :=
  ⟨fold_involutive n a, fold_fixed_iff n a, fold_fixed_card n a, fixed_parities n a⟩

/-! ## Axiom footprint -/

#print axioms two_mul_eq_zero_iff
#print axioms fold_fixed_iff
#print axioms fold_fixed_card
#print axioms fixed_parities
#print axioms a_fold_of_the_doubled_rim_fixes_two_positions

end RET.Convergence.AFoldOfTheDoubledRimFixesTwoPositions
