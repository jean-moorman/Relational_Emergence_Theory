/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheEndsExchangeIsForcedOnTheLine — on the line the carry builds, an exchange that swaps the arrow's
  two ends, privileges no point, and reverses the passage's direction is `x ↦ 1 − x` at every point;
  its one fixed point is the half, and it carries the forward leg onto the return leg

## §1 — the passage's order, from the readings

A placed position `y` is **ahead** of `x` when at some depth `y`'s reading is past `x`'s by more than one
forced advance: `C x k + 2 ≤ C y k` (`Ahead`). Readings at most one advance apart are compatible with one
position (`TheCarryAndTheGluingAreForced.not_separated_iff`), so being ahead is being separated in one
direction. A gap of two at one depth grows at every finer depth (`ahead_persists`, from
`TheLineAddsByTheCarry.far_grows`). Being ahead respects what no reading separates (`ahead_congr`), is
irreflexive and transitive (`ahead_irrefl`, `ahead_trans`), and two positions some reading separates are
ahead one way or the other (`ahead_total`). It is preserved by adding a position (`ahead_add`) and
reversed by negation (`ahead_neg`).

## §2 — the line is a linearly ordered group

`Prec` is `Ahead` on the line (`prec_lpt`). It makes the line a linear order (`lineLinearOrder`) in which
adding preserves the order (`lineOrderedAddMonoid`).

## §3 — rung bedrocks, and every point between two of them

`intPt n` is the bedrock of rung `n`; bedrocks add as their rung counts (`intPt_add`), and every point lies
between the bedrock of its rung and the next (`floor_bounds`, `exists_floor`).

## §4 — the line is Archimedean

A sum of `N` copies of a position has reading at least `N` times its reading (`C_repSum_ge`), so any
point ahead of zero has a multiple ahead of the unit rung (`archimedean`).

## §5 — the pinning

An additive map of the line that preserves the passage's order and fixes the unit rung's bedrock fixes
every point (`additive_monotone_fixing_one_is_id`): it fixes every rung bedrock, and a point it moved
would, multiplied past one rung, be moved past a bedrock that it fixes.

## §6 — the exchange is forced

`LineEndsExchange e` collects three conditions:

* **it exchanges the arrow's two ends**: rung `card Source = 0` and rung `card Sink = 1` are swapped;
* **it privileges no point**: `e (x + a) = e x + φ a` for one map `φ`;
* **it reverses the passage's direction**: if `x` precedes `y` then `e y` precedes `e x`.

The leg swap acts on the arrow's sites by exchanging the end and the direction at once
(`the_leg_swap_reverses_end_and_direction`, re-exported from `TheLegsForceTheDoubling.legSwap_site`).

  > **`the_exchange_is_forced`** — under these, `e x = 1 − x` for every point `x` of the line.

It is an involution (`the_exchange_is_an_involution`). The half `h` — the rung's first upper half, then
the bedrock (`halfPos`) — satisfies `h + h = 1` (`half_add_half`), the exchange fixes it, and it is the only
point fixed (`the_weld_is_forced`). Points between the source end and the half go to points between the
half and the sink end (`the_forward_leg_goes_to_the_return_leg`).

No domain term occurs in any statement, and no definition or theorem uses `ℝ`. 0-sorry, no
`native_decide`.
-/

import RET.Convergence.TheLineAddsByTheCarry
import RET.Convergence.TheLegsForceTheDoubling
import RET.Philosophy.MinimalityIsTheArrowsTwoEnds
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheEndsExchangeIsForcedOnTheLine

open RET.Convergence.TheCarryAndTheGluingAreForced
open RET.Convergence.TheCarryClosesTheDoublingTower
open RET.Convergence.TheClosedTowerIsTheLine
open RET.Convergence.TheLineAddsByTheCarry

/-! ## §1 — the passage's order, from the readings -/

/-- `y` is **ahead** of `x`: at some depth `y`'s reading is past `x`'s by more than one advance. -/
def Ahead (x y : ℤ × Bits) : Prop := ∃ k, C x k + 2 ≤ C y k

/-- **F — a gap of two persists at every finer depth.** -/
theorem ahead_persists {x y : ℤ × Bits} {k : ℕ} (h : C x k + 2 ≤ C y k) (m : ℕ) :
    C x (k + m) + 2 ≤ C y (k + m) := by
  have hg := far_grows y x k (by linarith) m
  have h1 : (1 : ℤ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  linarith

/-- **F — positions no reading separates are never ahead of one another.** -/
theorem not_ahead_of_indistinct {x y : ℤ × Bits} (h : Indistinct x y) : ¬ Ahead x y := by
  rintro ⟨k, hk⟩
  have := ((indistinct_iff_C x y).mp h k).2
  linarith

/-- **F — being ahead respects what no reading separates.** -/
theorem ahead_congr {x x' y y' : ℤ × Bits} (hx : Indistinct x x') (hy : Indistinct y y')
    (h : Ahead x y) : Ahead x' y' := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k + 2, ?_⟩
  have h2 := far_grows y x k (by linarith) 2
  have a := (indistinct_iff_C x x').mp hx (k + 2)
  have b := (indistinct_iff_C y y').mp hy (k + 2)
  norm_num at h2
  linarith [a.1, a.2, b.1, b.2]

theorem ahead_irrefl (x : ℤ × Bits) : ¬ Ahead x x := by
  rintro ⟨k, hk⟩; linarith

theorem ahead_trans {x y z : ℤ × Bits} (h1 : Ahead x y) (h2 : Ahead y z) : Ahead x z := by
  obtain ⟨k₁, h₁⟩ := h1
  obtain ⟨k₂, h₂⟩ := h2
  have a := ahead_persists h₁ k₂
  have b := ahead_persists h₂ k₁
  rw [Nat.add_comm k₂ k₁] at b
  exact ⟨k₁ + k₂, by linarith⟩

/-- **F — two positions some reading separates are ahead one way or the other.** -/
theorem ahead_total {x y : ℤ × Bits} (h : ¬ Indistinct x y) : Ahead x y ∨ Ahead y x := by
  rw [indistinct_iff_C] at h
  push Not at h
  obtain ⟨k, hk⟩ := h
  by_cases h1 : C x k - C y k ≤ 1
  · exact Or.inl ⟨k, by linarith [hk h1]⟩
  · push Not at h1
    exact Or.inr ⟨k, by linarith⟩

/-- **F — adding a position preserves being ahead.** -/
theorem ahead_add {x y : ℤ × Bits} (h : Ahead x y) (z : ℤ × Bits) :
    Ahead (sumPos x z) (sumPos y z) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k + 2, ?_⟩
  have h2 := far_grows y x k (by linarith) 2
  have hx := (isSum_iff _ _ _).mp (exists_sum x z) (k + 2)
  have hy := (isSum_iff _ _ _).mp (exists_sum y z) (k + 2)
  norm_num at h2
  linarith [hx.1, hx.2, hy.1, hy.2]

/-- **F — negation reverses being ahead.** -/
theorem ahead_neg {x y : ℤ × Bits} (h : Ahead x y) : Ahead (negPos y) (negPos x) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by rw [C_negPos, C_negPos]; linarith⟩

/-! ## §2 — the line is a linearly ordered group -/

theorem indistinct_symm {x y : ℤ × Bits} (h : Indistinct x y) : Indistinct y x :=
  indistinct_equivalence.symm h

/-- The passage's order on the line. -/
def Prec : Line → Line → Prop :=
  Quotient.lift₂ (s₁ := placedSetoid) (s₂ := placedSetoid) Ahead
    (fun _ _ _ _ ha hb => propext
      ⟨ahead_congr ha hb, ahead_congr (indistinct_symm ha) (indistinct_symm hb)⟩)

theorem prec_lpt (x y : ℤ × Bits) : Prec (lpt x) (lpt y) ↔ Ahead x y := Iff.rfl

theorem prec_irrefl (p : Line) : ¬ Prec p p := by
  induction p using Quotient.inductionOn with
  | h x => exact ahead_irrefl x

theorem prec_trans {p q r : Line} (h1 : Prec p q) (h2 : Prec q r) : Prec p r := by
  induction p using Quotient.inductionOn with | h x => ?_
  induction q using Quotient.inductionOn with | h y => ?_
  induction r using Quotient.inductionOn with | h z => ?_
  exact ahead_trans h1 h2

theorem prec_asymm {p q : Line} (h : Prec p q) : ¬ Prec q p :=
  fun h' => prec_irrefl p (prec_trans h h')

theorem prec_total {p q : Line} (h : p ≠ q) : Prec p q ∨ Prec q p := by
  induction p using Quotient.inductionOn with | h x => ?_
  induction q using Quotient.inductionOn with | h y => ?_
  exact ahead_total (fun hi => h (Quotient.sound hi))

theorem prec_add_right {p q : Line} (h : Prec p q) (r : Line) : Prec (p + r) (q + r) := by
  induction p using Quotient.inductionOn with | h x => ?_
  induction q using Quotient.inductionOn with | h y => ?_
  induction r using Quotient.inductionOn with | h z => ?_
  exact ahead_add h z

theorem prec_neg {p q : Line} (h : Prec p q) : Prec (-q) (-p) := by
  induction p using Quotient.inductionOn with | h x => ?_
  induction q using Quotient.inductionOn with | h y => ?_
  exact ahead_neg h

/-- **The line's linear order**: the passage's order. -/
noncomputable instance lineLinearOrder : LinearOrder Line where
  le p q := p = q ∨ Prec p q
  lt := Prec
  le_refl p := Or.inl rfl
  le_trans p q r := by
    rintro (rfl | h1) (rfl | h2)
    · exact Or.inl rfl
    · exact Or.inr h2
    · exact Or.inr h1
    · exact Or.inr (prec_trans h1 h2)
  le_antisymm p q := by
    rintro (rfl | h1) (h2 | h2)
    · rfl
    · rfl
    · exact h2.symm
    · exact (prec_asymm h1 h2).elim
  le_total p q := by
    by_cases h : p = q
    · exact Or.inl (Or.inl h)
    · rcases prec_total h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr (Or.inr h')
  lt_iff_le_not_ge p q := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (h' | h')
      · subst h'; exact prec_irrefl _ h
      · exact prec_asymm h h'
    · rintro ⟨h1 | h1, h2⟩
      · exact (h2 (Or.inl h1.symm)).elim
      · exact h1
  toDecidableLE := Classical.decRel _

theorem lt_iff_prec (p q : Line) : p < q ↔ Prec p q := Iff.rfl

/-- **F — adding preserves the order: the line is an ordered group.** -/
instance lineOrderedAddMonoid : IsOrderedAddMonoid Line where
  add_le_add_left a b h c := by
    rcases h with rfl | h
    · exact le_refl _
    · exact Or.inr (prec_add_right h c)

/-! ## §3 — rung bedrocks, and every point between two of them -/

/-- The **bedrock of rung `n`**. -/
def intPt (n : ℤ) : Line := lpt (n, bedrockBits)

/-- The unit rung's bedrock. -/
def one : Line := intPt 1

theorem intPt_zero : intPt 0 = 0 := rfl

/-- **F — bedrocks add as their rung counts.** -/
theorem intPt_add (n m : ℤ) : intPt n + intPt m = intPt (n + m) :=
  bedrocks_add_as_the_count n m

theorem C_bedrock (n : ℤ) (k : ℕ) : C (n, bedrockBits) k = n * 2 ^ k := by
  simp [C, cellIndex_bedrock]

/-- **F — every placed position lies between the bedrock of its rung and the next.** -/
theorem floor_bounds (x : ℤ × Bits) : intPt x.1 ≤ lpt x ∧ lpt x ≤ intPt (x.1 + 1) := by
  have hc : ∀ k, (0 : ℤ) ≤ cellIndex x.2 k ∧ (cellIndex x.2 k : ℤ) < 2 ^ k := fun k =>
    ⟨by positivity, by exact_mod_cast cellIndex_lt x.2 k⟩
  constructor
  · refine not_lt.mp ?_
    rintro ⟨k, hk⟩
    rw [C_bedrock] at hk
    simp only [C] at hk
    linarith [(hc k).1]
  · refine not_lt.mp ?_
    rintro ⟨k, hk⟩
    rw [C_bedrock] at hk
    simp only [C] at hk
    have := (hc k).2
    nlinarith

/-- **F — every point of the line lies between two consecutive rung bedrocks.** -/
theorem exists_floor (p : Line) : ∃ n : ℤ, intPt n ≤ p ∧ p ≤ intPt (n + 1) := by
  induction p using Quotient.inductionOn with
  | h x => exact ⟨x.1, floor_bounds x⟩

/-! ## §4 — the line is Archimedean -/

/-- The sum of `n` copies of a placed position. -/
noncomputable def repSum (x : ℤ × Bits) : ℕ → ℤ × Bits
  | 0 => zeroPos
  | n + 1 => sumPos (repSum x n) x

theorem lpt_repSum (x : ℤ × Bits) (n : ℕ) : lpt (repSum x n) = n • lpt x := by
  induction n with
  | zero => rw [zero_nsmul]; rfl
  | succ n ih => rw [succ_nsmul, ← ih]; rfl

/-- **F — `n` copies read at least `n` times one copy's reading.** -/
theorem C_repSum_ge (x : ℤ × Bits) (k : ℕ) (n : ℕ) : (n : ℤ) * C x k ≤ C (repSum x n) k := by
  induction n with
  | zero => simp [repSum, C_zeroPos]
  | succ n ih =>
    have h := ((isSum_iff _ _ _).mp (exists_sum (repSum x n) x) k).1
    show ((n + 1 : ℕ) : ℤ) * C x k ≤ C (sumPos (repSum x n) x) k
    push_cast
    linarith

/-- **F — THE LINE IS ARCHIMEDEAN.** A point ahead of zero has a multiple ahead of the unit rung. -/
theorem archimedean {p : Line} (hp : 0 < p) : ∃ N : ℕ, one < N • p := by
  induction p using Quotient.inductionOn with | h x => ?_
  obtain ⟨k, hk⟩ := hp
  rw [C_zeroPos] at hk
  refine ⟨2 ^ k + 1, ?_⟩
  show Prec (lpt (1, bedrockBits)) ((2 ^ k + 1 : ℕ) • lpt x)
  rw [← lpt_repSum]
  refine ⟨k, ?_⟩
  rw [C_bedrock]
  have := C_repSum_ge x k (2 ^ k + 1)
  push_cast at this
  have hp : (0 : ℤ) < 2 ^ k := by positivity
  nlinarith

/-! ## §5 — the pinning -/

/-- **F — AN ADDITIVE, ORDER-PRESERVING MAP FIXING THE UNIT RUNG FIXES EVERY POINT.** -/
theorem additive_monotone_fixing_one_is_id (f : Line → Line)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hmono : ∀ x y, x < y → f x < f y)
    (h1 : f one = one) : ∀ x, f x = x := by
  let F : Line →+ Line := AddMonoidHom.mk' f hadd
  have hF : ∀ x, F x = f x := fun _ => rfl
  have hle : ∀ x y, x ≤ y → f x ≤ f y := by
    intro x y h
    rcases eq_or_lt_of_le h with rfl | h
    · exact le_refl _
    · exact le_of_lt (hmono x y h)
  have hint : ∀ n : ℤ, f (intPt n) = intPt n := by
    intro n
    induction n using Int.induction_on with
    | zero => rw [intPt_zero, ← hF, map_zero]
    | succ n ih => rw [← intPt_add, hadd, ih]; exact congrArg (intPt n + ·) h1
    | pred n ih =>
      have e1 : intPt (-(n : ℤ)) = intPt (-(n : ℤ) - 1) + one := by
        rw [one, intPt_add]; congr 1; ring
      rw [e1, hadd, h1] at ih
      exact add_right_cancel ih
  intro x
  by_contra hne
  have hN : ∀ N : ℕ, f (N • x) = N • f x := fun N => by rw [← hF, map_nsmul]; rfl
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨N, hN1⟩ := archimedean (sub_pos.mpr hlt)
    obtain ⟨n, hn1, hn2⟩ := exists_floor (N • x)
    have hfy : f (N • x) = N • x - N • (x - f x) := by rw [hN, nsmul_sub]; abel
    have a : intPt n ≤ f (N • x) := by rw [← hint n]; exact hle _ _ hn1
    have b : f (N • x) < intPt n := by
      rw [hfy]
      calc N • x - N • (x - f x) ≤ intPt (n + 1) - N • (x - f x) := sub_le_sub_right hn2 _
        _ = intPt n + (one - N • (x - f x)) := by rw [one, ← intPt_add]; abel
        _ < intPt n := add_lt_of_neg_right _ (sub_neg.mpr hN1)
    exact absurd (lt_of_le_of_lt a b) (lt_irrefl _)
  · obtain ⟨N, hN1⟩ := archimedean (sub_pos.mpr hgt)
    obtain ⟨n, hn1, hn2⟩ := exists_floor (N • x)
    have hfy : f (N • x) = N • x + N • (f x - x) := by rw [hN, nsmul_sub]; abel
    have a : f (N • x) ≤ intPt (n + 1) := by rw [← hint (n + 1)]; exact hle _ _ hn2
    have b : intPt (n + 1) < f (N • x) := by
      rw [hfy]
      calc intPt (n + 1) = intPt n + one := by rw [one, intPt_add]
        _ < intPt n + N • (f x - x) := add_lt_add_of_le_of_lt le_rfl hN1
        _ ≤ N • x + N • (f x - x) := add_le_add hn1 le_rfl
    exact absurd (lt_of_le_of_lt a b) (lt_irrefl _)

/-! ## §6 — the exchange is forced -/

open RET.Philosophy.PriorityFromInitiality (Source Sink)
open RET.Philosophy.MinimalityIsTheArrowsTwoEnds (source_degree sink_degree)

/-- An **exchange of the arrow's ends** on the line: it swaps the source's and the sink's rung, privileges
no point, and reverses the passage's direction. -/
structure LineEndsExchange (e : Line → Line) : Prop where
  /-- it carries the source end to the sink end -/
  source_to_sink : e (intPt (Fintype.card Source.{0})) = intPt (Fintype.card Sink.{0})
  /-- and the sink end to the source end -/
  sink_to_source : e (intPt (Fintype.card Sink.{0})) = intPt (Fintype.card Source.{0})
  /-- its increment does not depend on the base point -/
  no_privileged_point : ∃ φ : Line → Line, ∀ x a, e (x + a) = e x + φ a
  /-- it reverses the passage's direction -/
  reverses_direction : ∀ x y, x < y → e y < e x

/-- **F (re-exported) — the leg swap exchanges the end and the direction at once.** -/
theorem the_leg_swap_reverses_end_and_direction
    (l : RET.Philosophy.TheTwoLegsAreTheMinimalBinary.Leg) :
    (RET.Convergence.TheLegsForceTheDoubling.legSwap l).site =
      (RET.Convergence.TheLegsForceTheDoubling.otherEnd l.site.1,
       RET.Convergence.TheLegsForceTheDoubling.otherDir l.site.2) :=
  RET.Convergence.TheLegsForceTheDoubling.legSwap_site l

theorem end_values {e : Line → Line} (h : LineEndsExchange e) : e 0 = one ∧ e one = 0 := by
  have h1 := h.source_to_sink
  have h2 := h.sink_to_source
  rw [source_degree, sink_degree] at h1 h2
  exact ⟨h1, h2⟩

/-- **F — THE EXCHANGE IS FORCED.** At every point of the line, `e x = 1 − x`. -/
theorem the_exchange_is_forced {e : Line → Line} (h : LineEndsExchange e) (x : Line) :
    e x = one - x := by
  obtain ⟨h0, h1⟩ := end_values h
  obtain ⟨φ, hφ⟩ := h.no_privileged_point
  have hφe : ∀ a, φ a = e a - one := fun a => by
    have := hφ 0 a; rw [zero_add, h0] at this; rw [this]; abel
  let f : Line → Line := fun y => one - e y
  have hadd : ∀ y z, f (y + z) = f y + f z := fun y z => by
    show one - e (y + z) = (one - e y) + (one - e z)
    rw [hφ, hφe]; abel
  have hmono : ∀ y z, y < z → f y < f z := fun y z hyz =>
    sub_lt_sub_left (h.reverses_direction y z hyz) one
  have hone : f one = one := by show one - e one = one; rw [h1, sub_zero]
  have hx : one - e x = x := additive_monotone_fixing_one_is_id f hadd hmono hone x
  calc e x = one - (one - e x) := by abel
    _ = one - x := by rw [hx]

/-- **F — it is an involution.** -/
theorem the_exchange_is_an_involution {e : Line → Line} (h : LineEndsExchange e) (x : Line) :
    e (e x) = x := by
  rw [the_exchange_is_forced h, the_exchange_is_forced h]; abel

/-! ### the weld -/

/-- The **half**: the rung's first upper half, then the bedrock. -/
def halfPos : ℤ × Bits := (0, highStart)

/-- The half, as a point. -/
def half : Line := lpt halfPos

theorem cellIndex_highStart (k : ℕ) : cellIndex highStart (k + 1) = 2 ^ k := by
  induction k with
  | zero => simp [cellIndex, highStart]
  | succ k ih =>
    rw [cellIndex_succ, ih, pow_succ]
    simp [highStart]; ring

/-- **F — two halves are one rung.** -/
theorem half_add_half : half + half = one := by
  apply lineAdd_lpt
  rw [isSum_iff]
  intro k
  cases k with
  | zero => simp [C, halfPos, cellIndex]
  | succ k =>
    simp only [C, halfPos, cellIndex_highStart, cellIndex_bedrock]
    push_cast
    rw [pow_succ]
    constructor <;> linarith

theorem self_add_eq_zero {d : Line} (h : d + d = 0) : d = 0 := by
  rcases lt_trichotomy d 0 with hd | hd | hd
  · have := add_neg hd hd; rw [h] at this; exact absurd this (lt_irrefl 0)
  · exact hd
  · have := add_pos hd hd; rw [h] at this; exact absurd this (lt_irrefl 0)

/-- **F — THE WELD IS FORCED.** The exchange fixes the half, and fixes no other point. -/
theorem the_weld_is_forced {e : Line → Line} (h : LineEndsExchange e) (x : Line) :
    e x = x ↔ x = half := by
  rw [the_exchange_is_forced h]
  constructor
  · intro hx
    have hx1 : x + x = one := by nth_rewrite 1 [← hx]; abel
    have hxx : x + x = half + half := hx1.trans half_add_half.symm
    have hd : (x - half) + (x - half) = 0 := by
      calc (x - half) + (x - half) = (x + x) - (half + half) := by abel
        _ = 0 := by rw [hxx, sub_self]
    exact sub_eq_zero.mp (self_add_eq_zero hd)
  · rintro rfl
    rw [← half_add_half]; abel

/-- **F — the forward leg goes to the return leg.** A point between the source end and the half goes to
a point between the half and the sink end. -/
theorem the_forward_leg_goes_to_the_return_leg {e : Line → Line} (h : LineEndsExchange e)
    {x : Line} (h0 : 0 ≤ x) (h1 : x ≤ half) : half ≤ e x ∧ e x ≤ one := by
  rw [the_exchange_is_forced h, ← half_add_half]
  constructor
  · have := sub_le_sub_left h1 (half + half)
    calc half = half + half - half := by abel
      _ ≤ half + half - x := this
  · have := sub_le_sub_left h0 (half + half)
    simpa using this

/-! ## §7 — capstone -/

/-- **F (capstone) — the ends' exchange is forced on the line.**

(i) Being ahead in the passage — a reading past another's by more than one advance — is a linear order
on the line, preserved by adding, and the line is Archimedean.
(ii) An additive map preserving that order and fixing the unit rung's bedrock fixes every point.
(iii) An exchange that swaps the arrow's two ends, privileges no point and reverses the passage's
direction is `x ↦ 1 − x` everywhere; it is an involution; it fixes exactly the half, which with itself
makes one rung; and it carries the forward leg onto the return leg. The leg swap exchanges end and
direction at once. -/
theorem the_ends_exchange_is_forced_on_the_line :
    (∀ p q r : Line, p < q → p + r < q + r) ∧
    (∀ p : Line, 0 < p → ∃ N : ℕ, one < N • p) ∧
    (∀ f : Line → Line, (∀ x y, f (x + y) = f x + f y) → (∀ x y, x < y → f x < f y) →
      f one = one → ∀ x, f x = x) ∧
    (∀ e : Line → Line, LineEndsExchange e → ∀ x, e x = one - x) ∧
    (∀ e : Line → Line, LineEndsExchange e → ∀ x, e (e x) = x) ∧
    (half + half = one) ∧
    (∀ e : Line → Line, LineEndsExchange e → ∀ x, e x = x ↔ x = half) ∧
    (∀ l : RET.Philosophy.TheTwoLegsAreTheMinimalBinary.Leg,
      (RET.Convergence.TheLegsForceTheDoubling.legSwap l).site =
        (RET.Convergence.TheLegsForceTheDoubling.otherEnd l.site.1,
         RET.Convergence.TheLegsForceTheDoubling.otherDir l.site.2)) :=
  ⟨fun p q r h => prec_add_right h r, fun _ hp => archimedean hp,
   additive_monotone_fixing_one_is_id,
   fun _ h x => the_exchange_is_forced h x, fun _ h x => the_exchange_is_an_involution h x,
   half_add_half, fun _ h x => the_weld_is_forced h x, the_leg_swap_reverses_end_and_direction⟩

/-! ## Axiom footprint -/

#print axioms ahead_congr
#print axioms ahead_total
#print axioms ahead_add
#print axioms lineLinearOrder
#print axioms lineOrderedAddMonoid
#print axioms floor_bounds
#print axioms archimedean
#print axioms additive_monotone_fixing_one_is_id
#print axioms the_exchange_is_forced
#print axioms the_exchange_is_an_involution
#print axioms half_add_half
#print axioms the_weld_is_forced
#print axioms the_forward_leg_goes_to_the_return_leg
#print axioms the_ends_exchange_is_forced_on_the_line

end RET.Convergence.TheEndsExchangeIsForcedOnTheLine
