/-
  RET/Convergence/ImJBernoulli.lean

  WSG-num §60 — Route-(c) finite-cardinality artifact for the Im(J) / Bernoulli
  arithmetic leg of mechanism #4 (J-homomorphism as bridge functor).

  At k = 1, 2, 3, 4, 5:
      |Im J|_{4k-1} = denom(B_{2k} / 4k) = 24, 240, 504, 480, 264 respectively.
  (k ≥ 6 deferred: k = 6 carries a source-disagreement honest-flag per
   WSG-num §58.3; not shipped here. k = 4, 5 extension per WSG-num §61.8
   task #3; content authority WSG-num + Adams 1966 J(X) IV Theorem 5.1.)

  Substrate at WSG-num substrate-supplier-of-origin authority per Adams 1966
  J(X) IV Theorem 5.1; cited at WSG-num §58.3.

  Bridge to the structural-content identification IS NOT in this module:
    - J-homomorphism existence (KO + Steenrod): 24+ months Mathlib-out.
    - cofib(e_X) ↔ ℤ-content coherence: WS4 I7 / WS2 L1 LMIL gate.
    - α dualizability ↔ KO-mod-4 sub-cycle: WS3 §S234 substrate.

  This module ships ONLY the arithmetic shadow: the finite cyclic cardinality
  that the (yet-to-be-Lean'd) J-homomorphism maps the infinite π_{4k-1}(O) = ℤ
  onto. The shadow is finite and kernel-checkable.

  Axiom footprint (binding per the Lean floor): the standard trio
  `{propext, Classical.choice, Quot.sound}` — no `native_decide`, no
  `Lean.ofReduceBool`. An earlier version reported a Mathlib "gap" forcing
  `native_decide` (claiming `bernoulli` is not kernel-reducible); that wall was
  dissolved. The Bernoulli values are obtained kernel-checkably from the
  defining recurrence `sum_bernoulli` (a finite linear relation in the
  already-known smaller values), and the denominators by `norm_num` on the
  resulting rational. `bernoulli` is kernel-reducible via the recurrence; only
  naive `decide` / `simp`-unfolding of `bernoulli'` is impractical.
-/

import Mathlib.NumberTheory.Bernoulli
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

namespace RET.Convergence.ImJBernoulli

open scoped BigOperators

/-! ### §60.A — Bernoulli values at 2, 4, 6, 8, 10 (named, kernel-checkable).

Each value is solved from the defining recurrence `sum_bernoulli (2k+1)`
(`∑_{j < n} (n.choose j) · B_j = 0` for `n ≠ 1`), a finite linear relation in
the already-known smaller values — kernel-checkable, no `native_decide`. -/

/-- B₂ = 1/6. -/
theorem bernoulli_two : bernoulli 2 = 1 / 6 := by
  rw [_root_.bernoulli_two]; norm_num

/-- B₄ = -1/30. -/
theorem bernoulli_four : bernoulli 4 = -1 / 30 := by
  have h := sum_bernoulli 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two,
    bernoulli_eq_zero_of_odd (show Odd 3 by decide) (by norm_num)] at h
  norm_num [Nat.choose] at h; linarith

/-- B₆ = 1/42. -/
theorem bernoulli_six : bernoulli 6 = 1 / 42 := by
  have h := sum_bernoulli 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four,
    bernoulli_eq_zero_of_odd (show Odd 3 by decide) (by norm_num),
    bernoulli_eq_zero_of_odd (show Odd 5 by decide) (by norm_num)] at h
  norm_num [Nat.choose] at h; linarith

/-- B₈ = -1/30. -/
theorem bernoulli_eight : bernoulli 8 = -1 / 30 := by
  have h := sum_bernoulli 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four, bernoulli_six,
    bernoulli_eq_zero_of_odd (show Odd 3 by decide) (by norm_num),
    bernoulli_eq_zero_of_odd (show Odd 5 by decide) (by norm_num),
    bernoulli_eq_zero_of_odd (show Odd 7 by decide) (by norm_num)] at h
  norm_num [Nat.choose] at h; linarith

/-- B₁₀ = 5/66. -/
theorem bernoulli_ten : bernoulli 10 = 5 / 66 := by
  have h := sum_bernoulli 11
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four, bernoulli_six, bernoulli_eight,
    bernoulli_eq_zero_of_odd (show Odd 3 by decide) (by norm_num),
    bernoulli_eq_zero_of_odd (show Odd 5 by decide) (by norm_num),
    bernoulli_eq_zero_of_odd (show Odd 7 by decide) (by norm_num),
    bernoulli_eq_zero_of_odd (show Odd 9 by decide) (by norm_num)] at h
  norm_num [Nat.choose] at h; linarith

/-! ### §60.B — Im(J) cardinalities at k = 1, 2, 3 via Adams 1966 formula.

The Adams 1966 cardinality formula gives |Im J|_{4k-1} = denom(B_{2k}/4k).
The rational `bernoulli (2k) / (4k)` reduces to lowest terms; `.den : ℕ`
reads off the cardinality. Each case native-decidable.

These are the cardinalities — NOT the structural identification with Im J as
a subgroup of π_{4k-1}^s. That identification requires KO + Steenrod (24+ mo
Mathlib-out) and the categorical-functor lift (WS4 I7 / WS2 L1 LMIL).
-/

/-- k = 1, stem 3: denom(B₂ / 4) = 24. -/
theorem ImJ_card_k_one : (bernoulli 2 / 4).den = 24 := by
  rw [bernoulli_two]; norm_num

/-- k = 2, stem 7: denom(B₄ / 8) = 240. -/
theorem ImJ_card_k_two : (bernoulli 4 / 8).den = 240 := by
  rw [bernoulli_four]; norm_num

/-- k = 3, stem 11: denom(B₆ / 12) = 504. -/
theorem ImJ_card_k_three : (bernoulli 6 / 12).den = 504 := by
  rw [bernoulli_six]; norm_num

/-- k = 4, stem 15: denom(B₈ / 16) = 480. -/
theorem ImJ_card_k_four : (bernoulli 8 / 16).den = 480 := by
  rw [bernoulli_eight]; norm_num

/-- k = 5, stem 19: denom(B₁₀ / 20) = 264.
    (Stem 19 is the CA-0 non-dual stratum per WS5 §AA / WS3 §S234.) -/
theorem ImJ_card_k_five : (bernoulli 10 / 20).den = 264 := by
  rw [bernoulli_ten]; norm_num

/-! ### §60.C — Packaging: the three cardinalities as an explicit triple.

This is the route-(c) finite-cardinality artifact: the WSG-num arithmetic
image of mechanism #4 (J-homomorphism IS the bridge functor per WS3 §S234)
at the first three 4k-1 stems, materialized as a Lean-checked triple of
natural-number cardinalities.
-/

/-- The first three Im(J) cardinalities, packaged. -/
def imJCardTriple : ℕ × ℕ × ℕ :=
  ((bernoulli 2 / 4).den, (bernoulli 4 / 8).den, (bernoulli 6 / 12).den)

/-- The triple equals (24, 240, 504). -/
theorem imJCardTriple_eq : imJCardTriple = (24, 240, 504) := by
  unfold imJCardTriple
  rw [ImJ_card_k_one, ImJ_card_k_two, ImJ_card_k_three]

/-- The first five Im(J) cardinalities, packaged (k = 1 … 5). -/
def imJCardQuintuple : ℕ × ℕ × ℕ × ℕ × ℕ :=
  ((bernoulli 2 / 4).den, (bernoulli 4 / 8).den, (bernoulli 6 / 12).den,
   (bernoulli 8 / 16).den, (bernoulli 10 / 20).den)

/-- The quintuple equals (24, 240, 504, 480, 264). -/
theorem imJCardQuintuple_eq : imJCardQuintuple = (24, 240, 504, 480, 264) := by
  unfold imJCardQuintuple
  rw [ImJ_card_k_one, ImJ_card_k_two, ImJ_card_k_three, ImJ_card_k_four,
      ImJ_card_k_five]

end RET.Convergence.ImJBernoulli
