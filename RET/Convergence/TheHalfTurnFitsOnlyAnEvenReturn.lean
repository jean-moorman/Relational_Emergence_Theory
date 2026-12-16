/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheHalfTurnFitsOnlyAnEvenReturn — a return of period `n` passes through a half-turn exactly when `n`
  is even, and the orientation character descends to it exactly then; so the trinary's return, of odd
  period, carries no orientation, a doubling return always does, and an odd factor contributes nothing
  to a composite period; on the constructed unit group the half-turn sits at half of every even
  period, and every commutative readout of that group sends it to the unit

## The content, with no carrier group in it

Move 5's binary is evaluated on a **return**, not on an ambient group: `OrientationBinaryAndSystoleDoubling`
gives the orientation character `orient k = (−1)^k` on the return's step count, and
`MinimalBinaryIsTheOrientationCharacter` evaluates the binary at the carrier the return supplies. A return
that closes after `n` steps identifies step counts modulo `n`, so its register is `ZMod n`. A **half-turn**
of it is a displacement that is not a closure but whose double is — `z + z = 0`, `z ≠ 0` — the shape
`MinimalBinaryIsTheOrientationCharacter.half_turn_is_unique` uses on the phase circle.

  > **`hasHalfTurn_iff_even`** — for `0 < n`, a return of period `n` has a half-turn iff `n` is even;
  > **`halfTurn_is_unique`** — and it has at most one, sitting at half the period
  > (`halfTurn_val`).

  > **`orient_descends_iff_even`** — the orientation character is compatible with closing after `n`
  > steps (`orient (k + n) = orient k` for every `k`) iff `n` is even.

Two half-turns make one full turn, so an odd period closes before a half-turn fits. The two statements are
the same condition (`halfTurn_iff_orient_descends`).

## The two factors

* **The trinary modulus is odd** (`WeldIsCarryNotErasure.base`), so its return has no half-turn and the
  orientation character does not descend to it (`the_trinary_return_carries_no_orientation`).
* **Every period `2^(k+1)` has one** (`a_doubling_return_carries_the_half_turn`).
* **An odd factor is invisible** — `HasHalfTurn (a * b) ↔ HasHalfTurn b` for odd `a`
  (`odd_factor_is_invisible`); at the trinary modulus, `HasHalfTurn (base * m) ↔ HasHalfTurn m`. Whatever
  a composite period carries of the half-turn, it carries through its even part.

## On the constructed unit group

The per-return form on the 24 Hurwitz units is shipped: `AxisGateGroupIsCyclic.mirror_in_powers_iff_even'`
— the mirror `−1` lies in a unit's cyclic return iff that return's period is even — with
`odd_order_is_one_or_three`. It is re-exported here, not re-proved. Added:

* **the mirror sits at half of every even period** (`the_mirror_is_at_half_the_period`), which is §1's
  `halfTurn_val` on the group;
* **a period-3 return never passes it and a period-6 return always does**
  (`trinary_returns_miss_the_mirror`, `period_six_returns_pass_the_mirror`), each derived from the shipped
  equivalence rather than decided.

## A commutative readout cannot see it

The mirror is a commutator: `commutator iU jU = negOne` (`the_half_turn_is_a_commutator`). Hence
**any** map from the units into a commutative group that respects composition sends the mirror to the unit
(`every_commutative_readout_erases_the_half_turn`), while the mirror is not the unit. The aspect — the
abelianisation `ArborCarriesOnlyTheAspect` ships — gives the mirror the unit's value
(`the_aspect_does_not_see_the_half_turn`). So what a commutative readout reports about the mirror is fixed
before the mirror is consulted, while every even return passes through it (§4).

## What is proved (0-sorry, no `native_decide`)

The half-turn criterion, its uniqueness and its position; the orientation character's descent criterion
and its equivalence with the half-turn criterion; the trinary modulus's oddness and the consequences; the
power-of-two case; the invisibility of odd factors; the re-exported unit-group form, the mirror at half the
period, the period-3 and period-6 cases; the mirror as a commutator, the erasure by every commutative
readout, and the aspect's value at the mirror.

No domain term occurs in any statement. The structures `HiggsTwoFaceAsymmetricSplit` and
`StrongWeakNuSylow` (now `TwoGroupsOfOrderTwentyFour`) carried a statement of this shape as `Unit` fields (`z3NoRealCharacter`,
`z8AdmitsRealCharacter`), read on a declared `ZMod 24`; nothing here reads a declared group of order 24.
-/

import RET.Convergence.OrientationBinaryAndSystoleDoubling
import RET.Neuro.WeldIsCarryNotErasure
import RET.Neuro.AxisGateGroupIsCyclic
import RET.Neuro.ArborCarriesOnlyTheAspect
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheHalfTurnFitsOnlyAnEvenReturn

open RET.Convergence.OrientationBinaryAndSystoleDoubling
  (orient orient_eq_neg_one_pow reinforcing_iff_even)
open RET.Neuro.BinaryTetrahedralUnits
  (HQ units one negOne mul conj iU jU one_mem negOne_mem mul_closed inv_mem mul_conj)
open RET.Neuro.TwoTGateWidths (order)
open RET.Neuro.AxisGateGroupIsCyclic (npow powers mirror_in_powers_iff_even)

/-! ## §1 — the half-turn of a return of period `n` -/

/-- A **half-turn** of a return of period `n`: a displacement that is not a closure but whose double
is. -/
def IsHalfTurn {n : ℕ} (z : ZMod n) : Prop := z + z = 0 ∧ z ≠ 0

/-- A return of period `n` **has a half-turn** when some displacement is one. -/
def HasHalfTurn (n : ℕ) : Prop := ∃ z : ZMod n, IsHalfTurn z

/-- **F — a half-turn sits at exactly half the period.** Its step count, doubled, is the period. -/
theorem halfTurn_val {n : ℕ} (hn : 0 < n) {z : ZMod n} (h : IsHalfTurn z) : 2 * z.val = n := by
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨h2, h0⟩ := h
  have hlt : z.val < n := ZMod.val_lt z
  have hpos : 0 < z.val := by
    rcases Nat.eq_zero_or_pos z.val with hz | hz
    · exact absurd ((ZMod.val_eq_zero z).mp hz) h0
    · exact hz
  have hcast : ((2 * z.val : ℕ) : ZMod n) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, two_mul]
    exact h2
  have hdvd : n ∣ 2 * z.val := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  obtain ⟨c, hc⟩ := hdvd
  have hc1 : c = 1 := by
    rcases Nat.lt_or_ge c 2 with hlt2 | hge
    · interval_cases c
      · omega
      · rfl
    · nlinarith
  rw [hc, hc1, mul_one]

/-- **F — A RETURN HAS A HALF-TURN EXACTLY WHEN ITS PERIOD IS EVEN.** Two half-turns make one full turn,
so an odd period closes before a half-turn fits. -/
theorem hasHalfTurn_iff_even (n : ℕ) (hn : 0 < n) : HasHalfTurn n ↔ Even n := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z.val, by have := halfTurn_val hn hz; omega⟩
  · rintro ⟨m, hm⟩
    refine ⟨(m : ZMod n), ?_, ?_⟩
    · have h : ((m + m : ℕ) : ZMod n) = 0 := by rw [← hm]; exact ZMod.natCast_self n
      push_cast at h
      exact h
    · intro h0
      have hdvd : n ∣ m := (ZMod.natCast_eq_zero_iff _ _).mp h0
      have hmpos : 0 < m := by omega
      have := Nat.le_of_dvd hmpos hdvd
      omega

/-- **F — and the half-turn is unique.** Both candidates sit at half the period. -/
theorem halfTurn_is_unique {n : ℕ} (hn : 0 < n) {z w : ZMod n}
    (hz : IsHalfTurn z) (hw : IsHalfTurn w) : z = w := by
  haveI : NeZero n := ⟨hn.ne'⟩
  apply ZMod.val_injective
  have h1 := halfTurn_val hn hz
  have h2 := halfTurn_val hn hw
  omega

/-! ## §2 — the orientation character descends exactly to even periods -/

/-- **F — THE ORIENTATION CHARACTER IS COMPATIBLE WITH CLOSING AFTER `n` STEPS EXACTLY WHEN `n` IS
EVEN.** Forward: at `k = 0` the closure must be reinforcing, which is `reinforcing_iff_even`. Backward:
an even number of half-turns is a full turn. -/
theorem orient_descends_iff_even (n : ℕ) : (∀ k : ℕ, orient (k + n) = orient k) ↔ Even n := by
  constructor
  · intro h
    have h0 := h 0
    rw [zero_add] at h0
    have horient0 : orient 0 = 1 := by rw [orient_eq_neg_one_pow]; norm_num
    exact (reinforcing_iff_even n).mp (h0.trans horient0)
  · intro h k
    rw [orient_eq_neg_one_pow, orient_eq_neg_one_pow, pow_add, h.neg_one_pow, mul_one]

/-- **F — the two criteria are one condition.** A return of positive period has a half-turn exactly
when the orientation character descends to it. -/
theorem halfTurn_iff_orient_descends (n : ℕ) (hn : 0 < n) :
    HasHalfTurn n ↔ ∀ k : ℕ, orient (k + n) = orient k :=
  (hasHalfTurn_iff_even n hn).trans (orient_descends_iff_even n).symm

/-! ## §3 — the two factors -/

open RET.Neuro.WeldIsCarryNotErasure (base base_eq_three base_pos)

/-- **F — the trinary modulus is odd.** -/
theorem the_trinary_modulus_is_odd : Odd base := by
  rw [base_eq_three]; exact ⟨1, rfl⟩

/-- **F — THE TRINARY'S RETURN CARRIES NO ORIENTATION.** It has no half-turn, and the orientation
character does not descend to it. -/
theorem the_trinary_return_carries_no_orientation :
    ¬ HasHalfTurn base ∧ ¬ (∀ k : ℕ, orient (k + base) = orient k) := by
  have hne : ¬ Even base := Nat.not_even_iff_odd.mpr the_trinary_modulus_is_odd
  exact ⟨fun h => hne ((hasHalfTurn_iff_even base base_pos).mp h),
         fun h => hne ((orient_descends_iff_even base).mp h)⟩

/-- **F — A DOUBLING RETURN CARRIES THE HALF-TURN.** Every period `2^(k+1)` has one, and the orientation
character descends to it. -/
theorem a_doubling_return_carries_the_half_turn (k : ℕ) :
    HasHalfTurn (2 ^ (k + 1)) ∧ ∀ j : ℕ, orient (j + 2 ^ (k + 1)) = orient j := by
  have heven : Even (2 ^ (k + 1)) := ⟨2 ^ k, by ring⟩
  exact ⟨(hasHalfTurn_iff_even _ (by positivity)).mpr heven,
         (orient_descends_iff_even _).mpr heven⟩

/-- **F — AN ODD FACTOR IS INVISIBLE.** A composite period with an odd factor has a half-turn exactly
when the other factor does. -/
theorem odd_factor_is_invisible (a b : ℕ) (ha : Odd a) (hb : 0 < b) :
    HasHalfTurn (a * b) ↔ HasHalfTurn b := by
  have hab : 0 < a * b := Nat.mul_pos ha.pos hb
  rw [hasHalfTurn_iff_even _ hab, hasHalfTurn_iff_even _ hb, Nat.even_mul]
  have hne : ¬ Even a := Nat.not_even_iff_odd.mpr ha
  exact ⟨fun h => h.resolve_left hne, fun h => Or.inr h⟩

/-- **F — so the trinary factor contributes nothing to the half-turn** of any composite period. -/
theorem the_trinary_factor_contributes_nothing (m : ℕ) (hm : 0 < m) :
    HasHalfTurn (base * m) ↔ HasHalfTurn m :=
  odd_factor_is_invisible base m the_trinary_modulus_is_odd hm

/-! ## §4 — on the constructed unit group -/

/-- **F (re-exported) — the mirror lies in a unit's return exactly when the return's period is
even.** Shipped as `AxisGateGroupIsCyclic.mirror_in_powers_iff_even'`. -/
theorem the_mirror_is_in_a_return_iff_its_period_is_even (x : HQ) (hx : x ∈ units) :
    negOne ∈ powers x ↔ Even (order x) :=
  RET.Neuro.AxisGateGroupIsCyclic.mirror_in_powers_iff_even' x hx

/-- **F (re-exported) — the only odd periods are `1` and `3`.** -/
theorem the_odd_periods_are_one_and_three :
    ∀ x ∈ units, order x % 2 = 1 → order x = 1 ∨ order x = 3 :=
  RET.Neuro.AxisGateGroupIsCyclic.odd_order_is_one_or_three

/-- **F — THE MIRROR SITS AT HALF OF EVERY EVEN PERIOD.** §1's `halfTurn_val`, on the group: the step at
which an even return reaches `−1` is half its period. -/
theorem the_mirror_is_at_half_the_period :
    ∀ x ∈ units, order x % 2 = 0 → npow (order x / 2) x = negOne := by decide

/-- **F — and the mirror is a half-turn of its own return**: not the unit, and its double is. -/
theorem the_mirror_is_a_half_turn : negOne ≠ one ∧ mul negOne negOne = one ∧ order negOne = 2 := by
  decide

/-- **F — a period-3 return never passes the mirror.** From the shipped equivalence: `3` is odd. -/
theorem trinary_returns_miss_the_mirror (x : HQ) (hx : x ∈ units) (h3 : order x = 3) :
    negOne ∉ powers x := by
  intro hm
  have h := (mirror_in_powers_iff_even x hx).mp hm
  rw [h3] at h
  exact absurd h (by decide)

/-- **F — while a period-6 return always does.** From the same equivalence: `6 = 2 · 3` is even. -/
theorem period_six_returns_pass_the_mirror (x : HQ) (hx : x ∈ units) (h6 : order x = 6) :
    negOne ∈ powers x := by
  refine (mirror_in_powers_iff_even x hx).mpr ?_
  rw [h6]

/-! ## §5 — a commutative readout cannot see the half-turn -/

open RET.Neuro.ArborCarriesOnlyTheAspect (aspect)

/-- **F — the mirror is a commutator.** -/
theorem the_half_turn_is_a_commutator :
    RET.Neuro.ArborCarriesOnlyTheAspect.commutator iU jU = negOne := by decide

/-- **F — EVERY COMMUTATIVE READOUT ERASES THE HALF-TURN.** A map from the units into any commutative
group that respects composition sends the mirror to the unit: the mirror is a commutator, and a
commutative target forgets composition order. -/
theorem every_commutative_readout_erases_the_half_turn {M : Type*} [CommGroup M] (φ : HQ → M)
    (hφ : ∀ x ∈ units, ∀ y ∈ units, φ (mul x y) = φ x * φ y) : φ negOne = 1 := by
  have hone : φ one = 1 := by
    have h := hφ one one_mem one one_mem
    rw [show mul one one = one by decide] at h
    exact mul_left_cancel (a := φ one) (by rw [mul_one]; exact h.symm)
  have hinv : ∀ x ∈ units, φ (conj x) = (φ x)⁻¹ := by
    intro x hx
    have h := hφ x hx (conj x) (inv_mem x hx)
    rw [mul_conj x hx, hone] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  have hi : iU ∈ units := by decide
  have hj : jU ∈ units := by decide
  have hij : mul iU jU ∈ units := mul_closed iU hi jU hj
  have hiji : mul (mul iU jU) (conj iU) ∈ units := mul_closed _ hij _ (inv_mem iU hi)
  rw [← the_half_turn_is_a_commutator]
  unfold RET.Neuro.ArborCarriesOnlyTheAspect.commutator
  rw [hφ _ hiji _ (inv_mem jU hj), hφ _ hij _ (inv_mem iU hi), hφ _ hi _ hj,
    hinv iU hi, hinv jU hj]
  rw [mul_comm (φ iU) (φ jU), mul_assoc (φ jU), mul_inv_cancel, mul_one, mul_inv_cancel]

/-- **F — the aspect does not see it.** The abelianisation shipped as `aspect` gives the mirror the
unit's value, though the mirror is not the unit. -/
theorem the_aspect_does_not_see_the_half_turn : aspect negOne = aspect one ∧ negOne ≠ one := by
  decide

/-! ## §6 — capstone -/

/-- **F (capstone) — the half-turn fits only an even return.**

(i) A return of positive period `n` has a half-turn exactly when `n` is even; it has at most one, at half
the period.
(ii) The orientation character descends to a return of period `n` exactly when `n` is even, and for
positive `n` that is the half-turn criterion.
(iii) The trinary modulus is odd, so its return carries no orientation; every `2^(k+1)` does; and an odd
factor of a composite period contributes nothing to its half-turn.
(iv) On the constructed unit group the mirror lies in a return exactly at even period, at half of it; a
period-3 return misses it and a period-6 return passes it.
(v) The mirror is a commutator, so every composition-respecting map into a commutative group sends it
to the unit, and the aspect gives it the unit's value. -/
theorem the_half_turn_fits_only_an_even_return :
    (∀ n : ℕ, 0 < n → (HasHalfTurn n ↔ Even n)) ∧
    (∀ n : ℕ, 0 < n → ∀ z w : ZMod n, IsHalfTurn z → IsHalfTurn w → z = w) ∧
    (∀ n : ℕ, (∀ k : ℕ, orient (k + n) = orient k) ↔ Even n) ∧
    (¬ HasHalfTurn base ∧ ¬ (∀ k : ℕ, orient (k + base) = orient k)) ∧
    (∀ k : ℕ, HasHalfTurn (2 ^ (k + 1))) ∧
    (∀ m : ℕ, 0 < m → (HasHalfTurn (base * m) ↔ HasHalfTurn m)) ∧
    (∀ x ∈ units, (negOne ∈ powers x ↔ Even (order x))) ∧
    (∀ x ∈ units, order x % 2 = 0 → npow (order x / 2) x = negOne) ∧
    (∀ {M : Type} [CommGroup M] (φ : HQ → M),
      (∀ x ∈ units, ∀ y ∈ units, φ (mul x y) = φ x * φ y) → φ negOne = 1) ∧
    (aspect negOne = aspect one ∧ negOne ≠ one) :=
  ⟨hasHalfTurn_iff_even,
   fun n hn z w hz hw => halfTurn_is_unique hn hz hw,
   orient_descends_iff_even,
   the_trinary_return_carries_no_orientation,
   fun k => (a_doubling_return_carries_the_half_turn k).1,
   the_trinary_factor_contributes_nothing,
   the_mirror_is_in_a_return_iff_its_period_is_even,
   the_mirror_is_at_half_the_period,
   fun φ hφ => every_commutative_readout_erases_the_half_turn φ hφ,
   the_aspect_does_not_see_the_half_turn⟩

/-! ## Axiom footprint -/

#print axioms halfTurn_val
#print axioms hasHalfTurn_iff_even
#print axioms halfTurn_is_unique
#print axioms orient_descends_iff_even
#print axioms halfTurn_iff_orient_descends
#print axioms the_trinary_modulus_is_odd
#print axioms the_trinary_return_carries_no_orientation
#print axioms a_doubling_return_carries_the_half_turn
#print axioms odd_factor_is_invisible
#print axioms the_trinary_factor_contributes_nothing
#print axioms the_mirror_is_in_a_return_iff_its_period_is_even
#print axioms the_odd_periods_are_one_and_three
#print axioms the_mirror_is_at_half_the_period
#print axioms the_mirror_is_a_half_turn
#print axioms trinary_returns_miss_the_mirror
#print axioms period_six_returns_pass_the_mirror
#print axioms the_half_turn_is_a_commutator
#print axioms every_commutative_readout_erases_the_half_turn
#print axioms the_aspect_does_not_see_the_half_turn
#print axioms the_half_turn_fits_only_an_even_return

end RET.Convergence.TheHalfTurnFitsOnlyAnEvenReturn
