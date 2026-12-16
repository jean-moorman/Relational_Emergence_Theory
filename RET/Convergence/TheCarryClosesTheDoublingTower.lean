/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCarryClosesTheDoublingTower — the closed rung is what no finite reading of the doubling tower
  separates: its points are the classes of streams no reading tells apart, those classes are exactly
  the carry pairs, and the jumps of the bare limit are exactly what they close; the closed rung is
  linear, dense, complete and bounded

## The bare limit

`TheCarryAndTheGluingAreForced` sets up the tower: a position within a rung is a stream `Bits`, one
bit per doubling depth, with its depth-`k` cell `cellIndex`. Two positions are ordered by the first
depth at which they differ (`Below`): a strict linear order (`below_irrefl`, `below_trans`,
`below_total`). Reading the greatest occupied cell at every depth gives every nonempty set of streams
a least upper bound (`streams_are_complete`).

## The bare limit has jumps, and they are the carry pairs

A **jump** is a pair with nothing strictly between. A **carry pair** splits at some depth `n` into the
two halves of one cell, the lower stream completing every finer passage after `n` and the upper one at
the bedrock after `n` (`Carry`); structurally it is the sink end of the cell's lower half against the
bedrock of its upper half (`carry_iff_sink_end_meets_bedrock`).

  > **`jump_iff_carry`** — a pair is a jump exactly when it is a carry pair,

and the bare limit has them (`the_bare_limit_has_jumps`): taken by itself it is not dense.

## The closed rung is what no reading separates

The passage's advance is forced to carry (`TheCarryAndTheGluingAreForced.the_advance_is_the_carry`),
so two finite readings one advance apart are compatible with one position, and two positions are
**indistinct** when no finite reading separates them (`RungIndistinct`). Within a rung:

  > **`rungIndistinct_iff_same`** — two streams are indistinct exactly when they are equal or a carry
  > pair (`Same`),

because a carry pair's cells are equal to the parting depth and then one apart (`carry_cells`), while
any other parted pair is two cells apart at some depth (`far_of_not_carry`). The **closed rung**
`Point` is the streams up to indistinctness. `Same` is the theorem describing its classes, not the
relation the quotient is taken by; each carry pair has a unique partner on each side
(`carry_upper_unique`, `carry_lower_unique`).

On the closed rung:

* the order is strict and linear (`lt_irrefl'`, `lt_trans'`, `lt_total'`);
* it is **dense** (`the_closed_tower_is_dense`);
* it is **complete** (`the_closed_tower_is_complete`);
* it has a bottom and a top, the rung's two ends, and they differ (`bot_le`, `le_top`, `bot_lt_top`).

No domain term occurs in any statement, and no definition or theorem uses `ℝ`. 0-sorry, no
`native_decide`.
-/

import RET.Convergence.TheCarryAndTheGluingAreForced
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheCarryClosesTheDoublingTower

open RET.Convergence.TheCarryAndTheGluingAreForced

/-! ## §1 — the tower's limit, and its order -/

/-- `a` lies **below** `b`: they agree to some depth `n`, where `a` takes the lower half and `b` the
upper. -/
def Below (a b : Bits) : Prop := ∃ n, (∀ i < n, a i = b i) ∧ a n = false ∧ b n = true

theorem below_irrefl (a : Bits) : ¬ Below a a := by
  rintro ⟨n, -, h1, h2⟩
  rw [h1] at h2
  exact Bool.false_ne_true h2

theorem below_trans {a b c : Bits} (hab : Below a b) (hbc : Below b c) : Below a c := by
  obtain ⟨n, hn, ha, hb⟩ := hab
  obtain ⟨m, hm, hb', hc⟩ := hbc
  rcases lt_trichotomy n m with h | h | h
  · refine ⟨n, fun i hi => (hn i hi).trans (hm i (lt_trans hi h)), ha, ?_⟩
    rw [← hm n h]; exact hb
  · subst h; rw [hb] at hb'; exact absurd hb' (by decide)
  · refine ⟨m, fun i hi => (hn i (lt_trans hi h)).trans (hm i hi), ?_, hc⟩
    rw [hn m h]; exact hb'

theorem below_asymm {a b : Bits} (h : Below a b) : ¬ Below b a :=
  fun h' => below_irrefl a (below_trans h h')

/-- **F — the order is linear**: two distinct positions are separated at their first differing
depth. -/
theorem below_total {a b : Bits} (h : a ≠ b) : Below a b ∨ Below b a := by
  classical
  have hex : ∃ i, a i ≠ b i := by
    by_contra hc
    push Not at hc
    exact h (funext hc)
  have hn : a (Nat.find hex) ≠ b (Nat.find hex) := Nat.find_spec hex
  have hlt : ∀ i < Nat.find hex, a i = b i := fun i hi => by
    have := Nat.find_min hex hi
    push Not at this
    exact this
  cases ha : a (Nat.find hex) <;> cases hb : b (Nat.find hex)
  · rw [ha, hb] at hn; exact absurd rfl hn
  · exact Or.inl ⟨_, hlt, ha, hb⟩
  · exact Or.inr ⟨_, fun i hi => (hlt i hi).symm, hb, ha⟩
  · rw [ha, hb] at hn; exact absurd rfl hn

/-! ## §2 — the carry pairs, and what they are -/

/-- A **carry pair**: at depth `n` the two streams take the two halves of one cell; after `n` the
lower one completes every finer passage and the upper one is rebased to the bedrock. -/
def Carry (a b : Bits) : Prop :=
  ∃ n, (∀ i < n, a i = b i) ∧ a n = false ∧ b n = true ∧
    (∀ i, n < i → a i = true) ∧ (∀ i, n < i → b i = false)

theorem carry_below {a b : Bits} (h : Carry a b) : Below a b := by
  obtain ⟨n, h1, h2, h3, -, -⟩ := h
  exact ⟨n, h1, h2, h3⟩

/-- The **sink end of the lower half** of `a`'s depth-`n` cell: `a`'s first `n` halves, then the lower
half, then every finer passage completed. -/
def lowerSink (a : Bits) (n : ℕ) : Bits := fun i => if i < n then a i else decide (n < i)

/-- The **bedrock of the upper half** of `a`'s depth-`n` cell: `a`'s first `n` halves, then the upper
half, then rebased. -/
def upperBedrock (a : Bits) (n : ℕ) : Bits := fun i => if i < n then a i else decide (i = n)

/-- **F — A CARRY PAIR IS THE SINK END OF A CELL'S LOWER HALF AGAINST THE BEDROCK OF ITS UPPER
HALF.** -/
theorem carry_iff_sink_end_meets_bedrock (a b : Bits) :
    Carry a b ↔ ∃ n, a = lowerSink a n ∧ b = upperBedrock a n := by
  constructor
  · rintro ⟨n, hn, ha, hb, hat, hbf⟩
    refine ⟨n, funext fun i => ?_, funext fun i => ?_⟩
    · rcases lt_trichotomy i n with h | rfl | h
      · simp [lowerSink, h]
      · simp [lowerSink, ha]
      · simp [lowerSink, show ¬ i < n by omega, h, hat i h]
    · rcases lt_trichotomy i n with h | rfl | h
      · simp [upperBedrock, h, hn i h]
      · simp [upperBedrock, hb]
      · simp [upperBedrock, show ¬ i < n by omega, show i ≠ n by omega, hbf i h]
  · rintro ⟨n, ha, hb⟩
    refine ⟨n, fun i hi => ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
    · have := congrFun hb i
      simp [upperBedrock, hi] at this
      exact this.symm
    · have := congrFun ha n
      simpa [lowerSink] using this
    · have := congrFun hb n
      simpa [upperBedrock] using this
    · have := congrFun ha i
      simpa [lowerSink, show ¬ i < n by omega, hi] using this
    · have := congrFun hb i
      simpa [upperBedrock, show ¬ i < n by omega, show i ≠ n by omega] using this

/-! ## §3 — the jumps of the bare limit are exactly the carry pairs -/

/-- A **jump**: a pair with nothing strictly between. -/
def Jump (a b : Bits) : Prop := Below a b ∧ ∀ c, ¬ (Below a c ∧ Below c b)

/-- **F — a carry pair is a jump.** -/
theorem carry_is_jump {a b : Bits} (h : Carry a b) : Jump a b := by
  obtain ⟨n, hn, ha, hb, hat, hbf⟩ := h
  refine ⟨⟨n, hn, ha, hb⟩, ?_⟩
  rintro c ⟨⟨m, hm, ham, hcm⟩, ⟨k, hk, hck, hbk⟩⟩
  rcases lt_trichotomy m n with h | h | h
  · apply below_asymm ⟨k, hk, hck, hbk⟩
    refine ⟨m, fun i hi => (hn i (lt_trans hi h)).symm.trans (hm i hi), ?_, hcm⟩
    rw [← hn m h]; exact ham
  · subst h
    rcases lt_trichotomy k m with h' | h' | h'
    · rw [← hm k h', hn k h'] at hck
      rw [hck] at hbk
      exact absurd hbk (by decide)
    · subst h'
      rw [hck] at hcm
      exact absurd hcm (by decide)
    · rw [hbf k h'] at hbk
      exact absurd hbk (by decide)
  · rw [hat m h] at ham
    exact absurd ham (by decide)

/-- **F — a jump is a carry pair.** If the lower stream failed to complete some finer passage, or the
upper one failed to rebase, the cell between them would hold a third position. -/
theorem jump_is_carry {a b : Bits} (h : Jump a b) : Carry a b := by
  obtain ⟨⟨n, hn, ha, hb⟩, hno⟩ := h
  refine ⟨n, hn, ha, hb, ?_, ?_⟩
  · intro i hi
    by_contra hai
    have hai' : a i = false := by simpa using hai
    apply hno (Function.update a i true)
    constructor
    · refine ⟨i, fun j hj => ?_, hai', by simp⟩
      rw [Function.update_of_ne (ne_of_lt hj)]
    · refine ⟨n, fun j hj => ?_, ?_, hb⟩
      · rw [Function.update_of_ne (by omega)]; exact hn j hj
      · rw [Function.update_of_ne (by omega)]; exact ha
  · intro i hi
    by_contra hbi
    have hbi' : b i = true := by simpa using hbi
    apply hno (Function.update b i false)
    constructor
    · refine ⟨n, fun j hj => ?_, ha, ?_⟩
      · rw [Function.update_of_ne (by omega)]; exact hn j hj
      · rw [Function.update_of_ne (by omega)]; exact hb
    · refine ⟨i, fun j hj => ?_, by simp, hbi'⟩
      rw [Function.update_of_ne (ne_of_lt hj)]

/-- **F — THE JUMPS ARE EXACTLY THE CARRY PAIRS.** -/
theorem jump_iff_carry (a b : Bits) : Jump a b ↔ Carry a b :=
  ⟨jump_is_carry, carry_is_jump⟩

/-- The sink end of the rung's lower half: `0` then every finer passage completed. -/
def lowEnd : Bits := fun i => decide (0 < i)

/-- The bedrock of the rung's upper half: `1` then rebased. -/
def highStart : Bits := fun i => decide (i = 0)

/-- **F — THE BARE LIMIT HAS JUMPS.** The rung's two halves meet in a pair with nothing between: the
bare tower's order is not dense. -/
theorem the_bare_limit_has_jumps : Jump lowEnd highStart := by
  apply carry_is_jump
  refine ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i), by simp [lowEnd], by simp [highStart],
    fun i hi => ?_, fun i hi => ?_⟩
  · simp [lowEnd, hi]
  · simp [highStart]; omega

/-! ## §4 — the carry identification -/

/-- **Same position**: a stream and its carry partner. -/
def Same (a b : Bits) : Prop := a = b ∨ Carry a b ∨ Carry b a

/-- **F — a carry pair's upper partner is unique.** -/
theorem carry_upper_unique {x y z : Bits} (h1 : Carry x y) (h2 : Carry x z) : y = z := by
  obtain ⟨n, hn, hxn, hyn, hxt, hyf⟩ := h1
  obtain ⟨m, hm, hxm, hzm, hxt', hzf⟩ := h2
  have hnm : n = m := by
    rcases lt_trichotomy n m with h | h | h
    · rw [hxt m h] at hxm; exact absurd hxm (by decide)
    · exact h
    · rw [hxt' n h] at hxn; exact absurd hxn (by decide)
  subst hnm
  funext i
  rcases lt_trichotomy i n with h | rfl | h
  · rw [← hn i h, hm i h]
  · rw [hyn, hzm]
  · rw [hyf i h, hzf i h]

/-- **F — and its lower partner is unique.** -/
theorem carry_lower_unique {x y z : Bits} (h1 : Carry y x) (h2 : Carry z x) : y = z := by
  obtain ⟨n, hn, hyn, hxn, hyt, hxf⟩ := h1
  obtain ⟨m, hm, hzm, hxm, hzt, hxf'⟩ := h2
  have hnm : n = m := by
    rcases lt_trichotomy n m with h | h | h
    · rw [hxf m h] at hxm; exact absurd hxm (by decide)
    · exact h
    · rw [hxf' n h] at hxn; exact absurd hxn (by decide)
  subst hnm
  funext i
  rcases lt_trichotomy i n with h | rfl | h
  · rw [hn i h, ← hm i h]
  · rw [hyn, hzm]
  · rw [hyt i h, hzt i h]

/-- **F — no stream is the upper partner of one carry and the lower partner of another.** -/
theorem no_carry_chain {x y z : Bits} (h1 : Carry x y) (h2 : Carry y z) : False := by
  obtain ⟨n, -, -, -, -, hyf⟩ := h1
  obtain ⟨m, -, -, -, hyt, -⟩ := h2
  have h1 := hyf (n + m + 1) (by omega)
  rw [hyt (n + m + 1) (by omega)] at h1
  exact absurd h1 (by decide)

/-- **F — the carry identification is an equivalence.** -/
theorem same_equivalence : Equivalence Same where
  refl a := Or.inl rfl
  symm := by
    rintro a b (h | h | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  trans := by
    rintro a b c (rfl | hab | hba) h2
    · exact h2
    · rcases h2 with rfl | hbc | hcb
      · exact Or.inr (Or.inl hab)
      · exact (no_carry_chain hab hbc).elim
      · exact Or.inl (carry_lower_unique hab hcb)
    · rcases h2 with rfl | hbc | hcb
      · exact Or.inr (Or.inr hba)
      · exact Or.inl (carry_upper_unique hba hbc)
      · exact (no_carry_chain hcb hba).elim

theorem same_symm {a b : Bits} (h : Same a b) : Same b a := same_equivalence.symm h

theorem same_trans {a b c : Bits} (h1 : Same a b) (h2 : Same b c) : Same a c :=
  same_equivalence.trans h1 h2

/-- **F — identified positions in order are a carry pair.** -/
theorem same_below_carry {a b : Bits} (hs : Same a b) (hb : Below a b) : Carry a b := by
  rcases hs with rfl | h | h
  · exact (below_irrefl a hb).elim
  · exact h
  · exact (below_asymm hb (carry_below h)).elim

/-- **F — a pair with a third position between them is not identified.** -/
theorem not_same_of_between {x y z : Bits} (h1 : Below x y) (h2 : Below y z) : ¬ Same x z := by
  intro hs
  exact (carry_is_jump (same_below_carry hs (below_trans h1 h2))).2 y ⟨h1, h2⟩

/-- **F — between a pair that is not identified there is a third position.** -/
theorem exists_mid {a b : Bits} (hab : Below a b) (hs : ¬ Same a b) :
    ∃ c, Below a c ∧ Below c b := by
  by_contra h
  push Not at h
  exact hs (Or.inr (Or.inl (jump_is_carry ⟨hab, fun c hc => h c hc.1 hc.2⟩)))

/-- **F — and it can be chosen identified with neither.** -/
theorem exists_strict_mid {a b : Bits} (hab : Below a b) (hs : ¬ Same a b) :
    ∃ c, Below a c ∧ Below c b ∧ ¬ Same a c ∧ ¬ Same c b := by
  obtain ⟨c₁, h1, h2⟩ := exists_mid hab hs
  by_cases ha : Same a c₁
  · have hc1b : ¬ Same c₁ b := fun h => hs (same_trans ha h)
    obtain ⟨c₂, h3, h4⟩ := exists_mid h2 hc1b
    have hc12 : ¬ Same c₁ c₂ := fun h =>
      no_carry_chain (same_below_carry ha h1) (same_below_carry h h3)
    obtain ⟨c₃, h5, h6⟩ := exists_mid h3 hc12
    exact ⟨c₃, below_trans h1 h5, below_trans h6 h4, not_same_of_between h1 h5,
      not_same_of_between h6 h4⟩
  · by_cases hb : Same c₁ b
    · obtain ⟨c₂, h3, h4⟩ := exists_mid h1 ha
      have hc21 : ¬ Same c₂ c₁ := fun h =>
        no_carry_chain (same_below_carry h h4) (same_below_carry hb h2)
      obtain ⟨c₃, h5, h6⟩ := exists_mid h4 hc21
      exact ⟨c₃, below_trans h3 h5, below_trans h6 h2, not_same_of_between h3 h5,
        not_same_of_between h6 h2⟩
    · exact ⟨c₁, h1, h2, ha, hb⟩

/-- **F — the order respects the identification on the right.** -/
theorem below_same_right {a b b' : Bits} (hab : Below a b) (hs : ¬ Same a b) (hb : Same b b') :
    Below a b' := by
  rcases hb with rfl | hbb' | hb'b
  · exact hab
  · exact below_trans hab (carry_below hbb')
  · by_cases hab' : a = b'
    · subst hab'; exact (hs (Or.inr (Or.inl hb'b))).elim
    · rcases below_total hab' with h | h
      · exact h
      · exact ((carry_is_jump hb'b).2 a ⟨h, hab⟩).elim

/-- **F — and on the left.** -/
theorem below_same_left {a a' b : Bits} (hab : Below a b) (hs : ¬ Same a b) (ha : Same a a') :
    Below a' b := by
  rcases ha with rfl | haa' | ha'a
  · exact hab
  · by_cases hab' : a' = b
    · subst hab'; exact (hs (Or.inr (Or.inl haa'))).elim
    · rcases below_total hab' with h | h
      · exact h
      · exact ((carry_is_jump haa').2 b ⟨hab, h⟩).elim
  · exact below_trans (carry_below ha'a) hab

theorem not_same_transport {a a' b b' : Bits} (hs : ¬ Same a b) (ha : Same a a') (hb : Same b b') :
    ¬ Same a' b' := fun h => hs (same_trans ha (same_trans h (same_symm hb)))

/-! ## §5 — the closed rung: what no finite reading separates -/

/-- **F — a carry pair's cells: equal to the parting depth, then one apart.** -/
theorem carry_cells {a b : Bits} {n : ℕ} (hn : ∀ i < n, a i = b i) (ha : a n = false)
    (hb : b n = true) (hat : ∀ i, n < i → a i = true) (hbf : ∀ i, n < i → b i = false) :
    ∀ j, cellIndex b (n + 1 + j) = cellIndex a (n + 1 + j) + 1 := by
  have h0 : cellIndex a n = cellIndex b n := (cellIndex_eq_iff a b n).mpr hn
  intro j
  induction j with
  | zero => rw [Nat.add_zero, cellIndex_succ, cellIndex_succ, ha, hb, h0]; simp
  | succ j ih =>
    rw [show n + 1 + (j + 1) = (n + 1 + j) + 1 by omega, cellIndex_succ, cellIndex_succ,
      hat _ (by omega), hbf _ (by omega), ih]
    simp; ring

/-- **F — a parted pair that is not a carry pair is two cells apart at some depth.** -/
theorem far_of_not_carry {a b : Bits} (hab : Below a b) (hnc : ¬ Carry a b) :
    ∃ k, 2 ≤ (cellIndex b k : ℤ) - cellIndex a k := by
  obtain ⟨n, hn, ha, hb⟩ := hab
  have hrec : ∀ k, (cellIndex b (k + 1) : ℤ) - cellIndex a (k + 1) =
      2 * ((cellIndex b k : ℤ) - cellIndex a k) + ((b k).toNat : ℤ) - (a k).toNat := by
    intro k; rw [cellIndex_succ, cellIndex_succ]; push_cast; ring
  have h0 : (cellIndex b (n + 1) : ℤ) - cellIndex a (n + 1) = 1 := by
    rw [hrec, (cellIndex_eq_iff a b n).mpr hn, ha, hb]; simp
  have hge : ∀ j, 1 ≤ (cellIndex b (n + 1 + j) : ℤ) - cellIndex a (n + 1 + j) := by
    intro j
    induction j with
    | zero => rw [Nat.add_zero, h0]
    | succ j ih =>
      rw [show n + 1 + (j + 1) = (n + 1 + j) + 1 by omega, hrec]
      cases a (n + 1 + j) <;> cases b (n + 1 + j) <;> simp <;> linarith
  have hex : ∃ i, n < i ∧ (a i = false ∨ b i = true) := by
    by_contra hc
    push Not at hc
    exact hnc ⟨n, hn, ha, hb, fun i hi => by simpa using (hc i hi).1,
      fun i hi => by simpa using (hc i hi).2⟩
  obtain ⟨i, hi, hab⟩ := hex
  refine ⟨i + 1, ?_⟩
  have hgi := hge (i - n - 1)
  rw [show n + 1 + (i - n - 1) = i by omega] at hgi
  rw [hrec]
  rcases hab with h | h <;> rw [h] <;> cases b i <;> cases a i <;> simp <;> linarith

/-- **F — WITHIN A RUNG, NEVER TWO CELLS APART IS THE CARRY IDENTIFICATION.** -/
theorem same_iff_cells_near (a b : Bits) :
    Same a b ↔ ∀ k, (cellIndex a k : ℤ) - cellIndex b k ≤ 1 ∧
      (cellIndex b k : ℤ) - cellIndex a k ≤ 1 := by
  constructor
  · rintro (rfl | ⟨n, hn, ha, hb, hat, hbf⟩ | ⟨n, hn, hb, ha, hbt, haf⟩) k
    · constructor <;> simp
    · by_cases hk : k ≤ n
      · have := (cellIndex_eq_iff a b k).mpr (fun i hi => hn i (by omega))
        rw [this]; constructor <;> simp
      · have := carry_cells hn ha hb hat hbf (k - n - 1)
        rw [show n + 1 + (k - n - 1) = k by omega] at this
        rw [this]; push_cast; constructor <;> linarith
    · by_cases hk : k ≤ n
      · have := (cellIndex_eq_iff b a k).mpr (fun i hi => hn i (by omega))
        rw [this]; constructor <;> simp
      · have := carry_cells hn hb ha hbt haf (k - n - 1)
        rw [show n + 1 + (k - n - 1) = k by omega] at this
        rw [this]; push_cast; constructor <;> linarith
  · intro h
    by_contra hs
    have hne : a ≠ b := fun he => hs (Or.inl he)
    rcases below_total hne with hab | hba
    · obtain ⟨k, hk⟩ := far_of_not_carry hab (fun hc => hs (Or.inr (Or.inl hc)))
      linarith [(h k).2]
    · obtain ⟨k, hk⟩ := far_of_not_carry hba (fun hc => hs (Or.inr (Or.inr hc)))
      linarith [(h k).1]

/-- Two streams of one rung are **indistinct** when no finite reading separates them. -/
def RungIndistinct (a b : Bits) : Prop := Indistinct (0, a) (0, b)

/-- **F — WITHIN A RUNG, WHAT NO READING SEPARATES IS EXACTLY THE CARRY PARTNERS.** -/
theorem rungIndistinct_iff_same (a b : Bits) : RungIndistinct a b ↔ Same a b := by
  rw [same_iff_cells_near]
  unfold RungIndistinct
  rw [indistinct_iff]
  constructor <;> intro h k <;> have := h k <;> dsimp only at this ⊢ <;>
    constructor <;> linarith [this.1, this.2]

theorem rungIndistinct_equivalence : Equivalence RungIndistinct :=
  ⟨fun a => (rungIndistinct_iff_same a a).mpr (Or.inl rfl),
   fun h => (rungIndistinct_iff_same _ _).mpr (same_symm ((rungIndistinct_iff_same _ _).mp h)),
   fun h1 h2 => (rungIndistinct_iff_same _ _).mpr
     (same_trans ((rungIndistinct_iff_same _ _).mp h1) ((rungIndistinct_iff_same _ _).mp h2))⟩

instance bitsSetoid : Setoid Bits := ⟨RungIndistinct, rungIndistinct_equivalence⟩

/-- A **point** of the closed rung: streams no finite reading separates. -/
def Point : Type := Quotient bitsSetoid

/-- The class of a stream. -/
def pt (a : Bits) : Point := Quotient.mk bitsSetoid a

/-- **F — two streams are one point exactly when they are equal or a carry pair.** -/
theorem pt_eq_iff (a b : Bits) : pt a = pt b ↔ Same a b :=
  ⟨fun h => (rungIndistinct_iff_same a b).mp (Quotient.exact h),
   fun h => Quotient.sound ((rungIndistinct_iff_same a b).mpr h)⟩

theorem pt_surjective (p : Point) : ∃ a, pt a = p := Quotient.exists_rep p

/-- The **order** of the closed tower: some representatives are in order and not identified. -/
def Lt (p q : Point) : Prop := ∃ a b, pt a = p ∧ pt b = q ∧ Below a b ∧ ¬ Same a b

def Le (p q : Point) : Prop := p = q ∨ Lt p q

/-- **F — from any representatives.** -/
theorem lt_reps {a b : Bits} (h : Lt (pt a) (pt b)) : Below a b ∧ ¬ Same a b := by
  obtain ⟨a', b', ha, hb, hab, hs⟩ := h
  have ha' : Same a' a := (pt_eq_iff _ _).mp ha
  have hb' : Same b' b := (pt_eq_iff _ _).mp hb
  exact ⟨below_same_left (below_same_right hab hs hb') (not_same_transport hs (Or.inl rfl) hb') ha',
    not_same_transport hs ha' hb'⟩

theorem lt_pt {a b : Bits} (h : Below a b) (hs : ¬ Same a b) : Lt (pt a) (pt b) :=
  ⟨a, b, rfl, rfl, h, hs⟩

/-- **F — irreflexive.** -/
theorem lt_irrefl' (p : Point) : ¬ Lt p p := by
  rintro ⟨a, b, ha, hb, -, hs⟩
  exact hs ((pt_eq_iff a b).mp (ha.trans hb.symm))

/-- **F — transitive.** -/
theorem lt_trans' {p q r : Point} (h1 : Lt p q) (h2 : Lt q r) : Lt p r := by
  obtain ⟨a, rfl⟩ := pt_surjective p
  obtain ⟨b, rfl⟩ := pt_surjective q
  obtain ⟨c, rfl⟩ := pt_surjective r
  obtain ⟨hab, -⟩ := lt_reps h1
  obtain ⟨hbc, -⟩ := lt_reps h2
  exact lt_pt (below_trans hab hbc) (not_same_of_between hab hbc)

/-- **F — linear.** -/
theorem lt_total' {p q : Point} (h : p ≠ q) : Lt p q ∨ Lt q p := by
  obtain ⟨a, rfl⟩ := pt_surjective p
  obtain ⟨b, rfl⟩ := pt_surjective q
  have hs : ¬ Same a b := fun hs => h ((pt_eq_iff a b).mpr hs)
  have hne : a ≠ b := fun he => hs (Or.inl he)
  rcases below_total hne with h' | h'
  · exact Or.inl (lt_pt h' hs)
  · exact Or.inr (lt_pt h' (fun h'' => hs (same_symm h'')))

/-- **F — THE CLOSED TOWER IS DENSE.** Between any two points there is a third. -/
theorem the_closed_tower_is_dense {p q : Point} (h : Lt p q) : ∃ r, Lt p r ∧ Lt r q := by
  obtain ⟨a, rfl⟩ := pt_surjective p
  obtain ⟨b, rfl⟩ := pt_surjective q
  obtain ⟨hab, hs⟩ := lt_reps h
  obtain ⟨c, h1, h2, h3, h4⟩ := exists_strict_mid hab hs
  exact ⟨pt c, lt_pt h1 h3, lt_pt h2 h4⟩

/-! ## §6 — completeness, from the cell counts -/

/-- The occupied depth-`n` cells of a set of streams. -/
def cells (S : Set Bits) (n : ℕ) : Set ℕ := (fun a => cellIndex a n) '' S

/-- The greatest occupied depth-`n` cell. -/
noncomputable def topCell (S : Set Bits) (n : ℕ) : ℕ := sSup (cells S n)

theorem cells_bdd (S : Set Bits) (n : ℕ) : BddAbove (cells S n) :=
  ⟨2 ^ n, by rintro _ ⟨a, -, rfl⟩; exact (cellIndex_lt a n).le⟩

theorem cells_nonempty {S : Set Bits} (hS : S.Nonempty) (n : ℕ) : (cells S n).Nonempty :=
  hS.image _

theorem topCell_mem {S : Set Bits} (hS : S.Nonempty) (n : ℕ) : topCell S n ∈ cells S n :=
  Nat.sSup_mem (cells_nonempty hS n) (cells_bdd S n)

theorem le_topCell {S : Set Bits} {a : Bits} (ha : a ∈ S) (n : ℕ) : cellIndex a n ≤ topCell S n :=
  le_csSup (cells_bdd S n) ⟨a, ha, rfl⟩

/-- **F — the greatest cell one depth down lies in the greatest cell.** -/
theorem topCell_succ_div_two {S : Set Bits} (hS : S.Nonempty) (n : ℕ) :
    topCell S (n + 1) / 2 = topCell S n := by
  apply le_antisymm
  · obtain ⟨a, ha, h⟩ := topCell_mem hS (n + 1)
    simp only at h
    rw [← h, cellIndex_div_two]
    exact le_topCell ha n
  · obtain ⟨a, ha, h⟩ := topCell_mem hS n
    simp only at h
    rw [← h, ← cellIndex_div_two]
    exact Nat.div_le_div_right (le_topCell ha (n + 1))

/-- The **supremum stream**: at each depth, the half the greatest occupied cell takes. -/
noncomputable def supStream (S : Set Bits) : Bits := fun n => decide (topCell S (n + 1) % 2 = 1)

theorem supStream_toNat (S : Set Bits) (n : ℕ) :
    (supStream S n).toNat = topCell S (n + 1) % 2 := by
  unfold supStream
  rcases Nat.mod_two_eq_zero_or_one (topCell S (n + 1)) with h | h <;> simp [h]

/-- **F — the supremum stream lies in the greatest occupied cell at every depth.** -/
theorem cellIndex_supStream {S : Set Bits} (hS : S.Nonempty) (n : ℕ) :
    cellIndex (supStream S) n = topCell S n := by
  induction n with
  | zero =>
    obtain ⟨a, ha, h⟩ := topCell_mem hS 0
    rw [← h]; rfl
  | succ n ih =>
    rw [cellIndex_succ, ih, supStream_toNat, ← topCell_succ_div_two hS n]
    omega

/-- **F — THE BARE LIMIT IS COMPLETE.** Every nonempty set of streams has a least upper bound. -/
theorem streams_are_complete (S : Set Bits) (hS : S.Nonempty) :
    (∀ a ∈ S, a = supStream S ∨ Below a (supStream S)) ∧
    ∀ u, (∀ a ∈ S, a = u ∨ Below a u) → supStream S = u ∨ Below (supStream S) u := by
  constructor
  · intro a ha
    by_cases he : a = supStream S
    · exact Or.inl he
    · rcases below_total he with h | h
      · exact Or.inr h
      · exfalso
        obtain ⟨n, hn, hs, hà⟩ := h
        have hagree : cellIndex (supStream S) n = cellIndex a n := (cellIndex_eq_iff _ _ n).mpr hn
        have hle := le_topCell ha (n + 1)
        rw [← cellIndex_supStream hS (n + 1), cellIndex_succ, cellIndex_succ, hagree, hs, hà] at hle
        simp at hle
  · intro u hu
    by_cases he : supStream S = u
    · exact Or.inl he
    · rcases below_total he with h | h
      · exact Or.inr h
      · exfalso
        obtain ⟨n, hn, hun, hsn⟩ := h
        obtain ⟨a, ha, hacell⟩ := topCell_mem hS (n + 1)
        rw [← cellIndex_supStream hS (n + 1)] at hacell
        have hagree := (cellIndex_eq_iff _ _ _).mp hacell
        have hau : Below u a :=
          ⟨n, fun i hi => (hn i hi).trans (hagree i (by omega)).symm, hun,
            (hagree n (by omega)).trans hsn⟩
        rcases hu a ha with rfl | h'
        · exact below_irrefl a hau
        · exact below_asymm h' hau

/-! ## §7 — the closed tower is complete and bounded -/

/-- The top representative of a stream's class: its upper carry partner if it has one. -/
noncomputable def upperRep (u : Bits) : Bits :=
  open Classical in if h : ∃ v, Carry u v then h.choose else u

theorem upperRep_same (u : Bits) : Same u (upperRep u) := by
  unfold upperRep
  split
  · next h => exact Or.inr (Or.inl h.choose_spec)
  · exact Or.inl rfl

theorem le_upperRep_of_same {a u : Bits} (h : Same a u) : a = upperRep u ∨ Below a (upperRep u) := by
  rcases h with rfl | hau | hua
  · unfold upperRep
    split
    · next h => exact Or.inr (carry_below h.choose_spec)
    · exact Or.inl rfl
  · unfold upperRep
    split
    · next h => exact Or.inr (below_trans (carry_below hau) (carry_below h.choose_spec))
    · exact Or.inr (carry_below hau)
  · unfold upperRep
    split
    · next h => exact Or.inl (carry_upper_unique hua h.choose_spec)
    · next h => exact (h ⟨a, hua⟩).elim

theorem le_pt_of_below {a b : Bits} (h : a = b ∨ Below a b) : Le (pt a) (pt b) := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · by_cases hs : Same a b
    · exact Or.inl ((pt_eq_iff a b).mpr hs)
    · exact Or.inr (lt_pt h hs)

/-- **F — THE CLOSED TOWER IS COMPLETE.** Every nonempty set of points has a least upper bound. -/
theorem the_closed_tower_is_complete (P : Set Point) (hP : P.Nonempty) :
    ∃ s : Point, (∀ p ∈ P, Le p s) ∧ ∀ q : Point, (∀ p ∈ P, Le p q) → Le s q := by
  set S : Set Bits := {a | pt a ∈ P}
  have hS : S.Nonempty := by
    obtain ⟨p, hp⟩ := hP
    obtain ⟨a, rfl⟩ := pt_surjective p
    exact ⟨a, hp⟩
  obtain ⟨hub, hleast⟩ := streams_are_complete S hS
  refine ⟨pt (supStream S), ?_, ?_⟩
  · intro p hp
    obtain ⟨a, rfl⟩ := pt_surjective p
    exact le_pt_of_below (hub a hp)
  · intro q hq
    obtain ⟨u, rfl⟩ := pt_surjective q
    have hupper : ∀ a ∈ S, a = upperRep u ∨ Below a (upperRep u) := by
      intro a ha
      rcases hq (pt a) ha with h | h
      · exact le_upperRep_of_same ((pt_eq_iff a u).mp h)
      · obtain ⟨hau, -⟩ := lt_reps h
        rcases le_upperRep_of_same (Or.inl rfl : Same u u) with h' | h'
        · rw [← h']; exact Or.inr hau
        · exact Or.inr (below_trans hau h')
    have h := le_pt_of_below (hleast (upperRep u) hupper)
    rwa [show pt (upperRep u) = pt u from ((pt_eq_iff _ _).mpr (same_symm (upperRep_same u)))] at h

/-- **F — the bedrock is the bottom.** -/
theorem bot_le (p : Point) : Le (pt bedrockBits) p := by
  obtain ⟨a, rfl⟩ := pt_surjective p
  apply le_pt_of_below
  by_cases h : bedrockBits = a
  · exact Or.inl h
  · rcases below_total h with h' | ⟨n, -, -, hn⟩
    · exact Or.inr h'
    · simp [bedrockBits] at hn

/-- **F — the sink end is the top.** -/
theorem le_top (p : Point) : Le p (pt sinkBits) := by
  obtain ⟨a, rfl⟩ := pt_surjective p
  apply le_pt_of_below
  by_cases h : a = sinkBits
  · exact Or.inl h
  · rcases below_total h with h' | ⟨n, -, hn, -⟩
    · exact Or.inr h'
    · simp [sinkBits] at hn

/-- **F — and they differ: the closed rung is not a point.** -/
theorem bot_lt_top : Lt (pt bedrockBits) (pt sinkBits) := by
  have hb : Below bedrockBits sinkBits :=
    ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i), rfl, rfl⟩
  refine lt_pt hb ?_
  rintro (h | h | h)
  · have := congrFun h 0; simp [bedrockBits, sinkBits] at this
  · obtain ⟨n, -, -, -, ht, -⟩ := h
    have := ht (n + 1) (by omega); simp [bedrockBits] at this
  · obtain ⟨n, -, hn, -⟩ := h
    simp [sinkBits] at hn

/-! ## §8 — capstone -/

/-- **F (capstone) — the carry closes the doubling tower.**

(i) The tower's limit is ordered linearly by first difference, and the bare limit is complete.
(ii) Its jumps — pairs with nothing between — are exactly the carry pairs, and a carry pair is the sink
end of a cell's lower half against the bedrock of its upper half; the bare limit has jumps.
(iii) Two streams no finite reading separates are exactly the carry partners, an equivalence; on the
closed rung — the streams up to that — the order is strict, linear, dense and complete, with the
rung's bedrock at the bottom and its sink end at the top, distinct. -/
theorem the_carry_closes_the_doubling_tower :
    (∀ a b : Bits, a ≠ b → Below a b ∨ Below b a) ∧
    (∀ S : Set Bits, S.Nonempty →
      (∀ a ∈ S, a = supStream S ∨ Below a (supStream S)) ∧
      ∀ u, (∀ a ∈ S, a = u ∨ Below a u) → supStream S = u ∨ Below (supStream S) u) ∧
    (∀ a b : Bits, Jump a b ↔ Carry a b) ∧
    (∀ a b : Bits, Carry a b ↔ ∃ n, a = lowerSink a n ∧ b = upperBedrock a n) ∧
    Jump lowEnd highStart ∧
    (∀ a b : Bits, RungIndistinct a b ↔ Same a b) ∧
    Equivalence Same ∧
    (∀ p : Point, ¬ Lt p p) ∧
    (∀ p q r : Point, Lt p q → Lt q r → Lt p r) ∧
    (∀ p q : Point, p ≠ q → Lt p q ∨ Lt q p) ∧
    (∀ p q : Point, Lt p q → ∃ r, Lt p r ∧ Lt r q) ∧
    (∀ P : Set Point, P.Nonempty →
      ∃ s : Point, (∀ p ∈ P, Le p s) ∧ ∀ q : Point, (∀ p ∈ P, Le p q) → Le s q) ∧
    (∀ p : Point, Le (pt bedrockBits) p ∧ Le p (pt sinkBits)) ∧
    Lt (pt bedrockBits) (pt sinkBits) :=
  ⟨fun _ _ h => below_total h, streams_are_complete, jump_iff_carry,
   carry_iff_sink_end_meets_bedrock, the_bare_limit_has_jumps, rungIndistinct_iff_same,
   same_equivalence,
   lt_irrefl', fun _ _ _ => lt_trans', fun _ _ h => lt_total' h,
   fun _ _ h => the_closed_tower_is_dense h, the_closed_tower_is_complete,
   fun p => ⟨bot_le p, le_top p⟩, bot_lt_top⟩

/-! ## Axiom footprint -/

#print axioms below_total
#print axioms carry_iff_sink_end_meets_bedrock
#print axioms jump_iff_carry
#print axioms the_bare_limit_has_jumps
#print axioms same_equivalence
#print axioms rungIndistinct_iff_same
#print axioms exists_strict_mid
#print axioms the_closed_tower_is_dense
#print axioms streams_are_complete
#print axioms the_closed_tower_is_complete
#print axioms bot_lt_top
#print axioms the_carry_closes_the_doubling_tower

end RET.Convergence.TheCarryClosesTheDoublingTower
