/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheLineAddsByTheCarry — adding is composing advances: at every depth the sum's reading is the
  composite of the two readings' forced advances, or one forced advance beyond (the carry from finer
  depths); such a position exists, is unique up to what no reading separates, and makes the line a
  commutative group whose bedrock points add as the integer count does

## Adding is composing advances

The bridge composes advances additively (`BridgeCompositionIsProduct`), and the passage's advance is
forced to be the carry (`TheCarryAndTheGluingAreForced.the_advance_is_the_carry`). Every count is a
stage (`ofCount`, `count_ofCount`, `ofCount_count`), and `m` forced advances add `m` to the count
(`count_iterate_next`). So at depth `k` the **composite** of two placed positions is the stage reached
from the first's reading by the second's count of advances (`composeAt`,
`composeAt_is_the_advances`).

## The sum, and the carry from finer depths

Carries from finer depths reach depth `k` as at most one further advance. A **sum** of `x` and `y` is a
placed position whose reading at every depth is the composite, or one forced advance beyond it
(`IsSum`); equivalently its count lies between the composite count and one more (`isSum_iff`).

* **It exists** (`exists_sum`): the composite counts, read down from every finer depth, increase and are
  bounded, so each depth has a greatest reading (`Z`); those readings cohere by the doubling
  (`Z_succ`), and they are the readings of one placed position (`C_sumPos`).
* **It is unique up to what no reading separates** (`isSum_unique`).
* **It respects what no reading separates** (`isSum_congr`), through the native fact that two
  positions whose counts stay within a bounded gap at every depth are indistinct
  (`indistinct_of_bounded`): a gap of two cells doubles less one at each depth and is unbounded
  (`far_grows`).

## The line is a commutative group

Adding descends to the line (`lineAdd`, `lineAdd_lpt`). With zero the bedrock of rung `0` and negation
the complement of every half on rung `−n − 1` (`negPos`, `C_negPos`), the line is a commutative group
(`lineAddCommGroup`). On rung bedrocks the sum is the rung counts' sum (`bedrocks_add_as_the_count`).

No domain term occurs in any statement, and no definition or theorem uses `ℝ`. 0-sorry, no
`native_decide`.
-/

import RET.Convergence.TheClosedTowerIsTheLine
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheLineAddsByTheCarry

open RET.Convergence.TheCarryAndTheGluingAreForced
open RET.Convergence.TheCarryClosesTheDoublingTower
open RET.Convergence.TheClosedTowerIsTheLine

/-! ## §1 — counts are stages, and advances add to the count -/

/-- The stage with a given count. -/
noncomputable def ofCount (k : ℕ) (N : ℤ) : Stage k :=
  ⟨N / 2 ^ k, (N % 2 ^ k).toNat, by
    have hP : (0 : ℤ) < 2 ^ k := by positivity
    have h1 := Int.emod_nonneg N hP.ne'
    have h2 := Int.emod_lt_of_pos N hP
    have : ((N % 2 ^ k).toNat : ℤ) < 2 ^ k := by rw [Int.toNat_of_nonneg h1]; exact h2
    exact_mod_cast this⟩

theorem count_ofCount (k : ℕ) (N : ℤ) : count (ofCount k N) = N := by
  have hP : (0 : ℤ) < 2 ^ k := by positivity
  unfold count ofCount
  simp only
  rw [Int.toNat_of_nonneg (Int.emod_nonneg N hP.ne')]
  have := Int.ediv_add_emod N (2 ^ k)
  linear_combination this

theorem ofCount_count {k : ℕ} (s : Stage k) : ofCount k (count s) = s :=
  count_injective (count_ofCount k (count s))

/-- **F — `m` forced advances add `m` to the count.** -/
theorem count_iterate_next {k : ℕ} (s : Stage k) (m : ℕ) :
    count (next^[m] s) = count s + m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', count_next, ih]; push_cast; ring

/-! ## §2 — a placed position's counts -/

/-- A placed position's **count** at depth `k`. -/
def C (x : ℤ × Bits) (k : ℕ) : ℤ := x.1 * 2 ^ k + cellIndex x.2 k

theorem count_read' (k : ℕ) (x : ℤ × Bits) : count (read k x) = C x k := rfl

theorem C_zero (x : ℤ × Bits) : C x 0 = x.1 := by simp [C, cellIndex]

theorem C_succ (x : ℤ × Bits) (k : ℕ) : C x (k + 1) = 2 * C x k + (x.2 k).toNat := by
  unfold C; rw [cellIndex_succ, pow_succ]; push_cast; ring

theorem indistinct_iff_C (x y : ℤ × Bits) :
    Indistinct x y ↔ ∀ k, C x k - C y k ≤ 1 ∧ C y k - C x k ≤ 1 :=
  indistinct_iff x y

/-! ## §3 — the composite, and the sum -/

/-- The **composite** at depth `k`: the stage reached from `x`'s reading by `y`'s count of advances. -/
noncomputable def composeAt (k : ℕ) (x y : ℤ × Bits) : Stage k := ofCount k (C x k + C y k)

theorem count_composeAt (k : ℕ) (x y : ℤ × Bits) : count (composeAt k x y) = C x k + C y k :=
  count_ofCount _ _

/-- **F — the composite is `y`'s count of forced advances from `x`'s reading.** -/
theorem composeAt_is_the_advances (k : ℕ) (x y : ℤ × Bits) (h : 0 ≤ C y k) :
    composeAt k x y = next^[(C y k).toNat] (read k x) := by
  apply count_injective
  rw [count_composeAt, count_iterate_next, count_read', Int.toNat_of_nonneg h]

/-- A **sum** of `x` and `y`: at every depth its reading is the composite, or one forced advance
beyond it. -/
def IsSum (x y z : ℤ × Bits) : Prop :=
  ∀ k, read k z = composeAt k x y ∨ read k z = next (composeAt k x y)

/-- **F — a sum's count lies between the composite count and one more.** -/
theorem isSum_iff (x y z : ℤ × Bits) :
    IsSum x y z ↔ ∀ k, C x k + C y k ≤ C z k ∧ C z k ≤ C x k + C y k + 1 := by
  constructor
  · intro h k
    rcases h k with e | e
    · have := congrArg count e
      rw [count_read', count_composeAt] at this
      constructor <;> linarith
    · have := congrArg count e
      rw [count_read', count_next, count_composeAt] at this
      constructor <;> linarith
  · intro h k
    obtain ⟨h1, h2⟩ := h k
    rcases (show C z k = C x k + C y k ∨ C z k = C x k + C y k + 1 by omega) with e | e
    · left; apply count_injective; rw [count_read', count_composeAt, e]
    · right; apply count_injective; rw [count_read', count_next, count_composeAt, e]

/-! ## §4 — a bounded gap at every depth is indistinct -/

/-- **F — a gap of two cells grows without bound**: at each depth it doubles, less at most one. -/
theorem far_grows (x y : ℤ × Bits) (k : ℕ) (h : 2 ≤ C x k - C y k) :
    ∀ m : ℕ, (2 : ℤ) ^ m + 1 ≤ C x (k + m) - C y (k + m) := by
  intro m
  induction m with
  | zero => simp; linarith
  | succ m ih =>
    rw [show k + (m + 1) = (k + m) + 1 by omega, C_succ, C_succ, pow_succ]
    have hx0 : (0 : ℤ) ≤ ((x.2 (k + m)).toNat : ℤ) := by positivity
    have hy1 : ((y.2 (k + m)).toNat : ℤ) ≤ 1 := by exact_mod_cast toNat_le_one _
    linarith

/-- **F — TWO POSITIONS WHOSE COUNTS STAY WITHIN A BOUNDED GAP AT EVERY DEPTH ARE INDISTINCT.** -/
theorem indistinct_of_bounded (x y : ℤ × Bits) (B : ℕ)
    (h : ∀ k, C x k - C y k ≤ B ∧ C y k - C x k ≤ B) : Indistinct x y := by
  rw [indistinct_iff_C]
  intro k
  have hB : (B : ℤ) < 2 ^ B := by exact_mod_cast Nat.lt_two_pow_self
  by_contra hc
  rw [not_and_or] at hc
  rcases hc with hc | hc
  · have h2 : 2 ≤ C x k - C y k := by push Not at hc; omega
    have := far_grows x y k h2 B
    linarith [(h (k + B)).1]
  · have h2 : 2 ≤ C y k - C x k := by push Not at hc; omega
    have := far_grows y x k h2 B
    linarith [(h (k + B)).2]

/-! ## §5 — the sum exists -/

/-- The composite count at depth `k`. -/
def S (x y : ℤ × Bits) (k : ℕ) : ℤ := C x k + C y k

theorem S_succ_bounds (x y : ℤ × Bits) (k : ℕ) :
    2 * S x y k ≤ S x y (k + 1) ∧ S x y (k + 1) ≤ 2 * S x y k + 2 := by
  unfold S
  rw [C_succ, C_succ]
  have hx0 : (0 : ℤ) ≤ ((x.2 k).toNat : ℤ) := by positivity
  have hy0 : (0 : ℤ) ≤ ((y.2 k).toNat : ℤ) := by positivity
  have hx1 : ((x.2 k).toNat : ℤ) ≤ 1 := by exact_mod_cast toNat_le_one _
  have hy1 : ((y.2 k).toNat : ℤ) ≤ 1 := by exact_mod_cast toNat_le_one _
  constructor <;> linarith

/-- The composite count at depth `k + j`, read down to depth `k`. -/
def A (x y : ℤ × Bits) (k j : ℕ) : ℤ := S x y (k + j) / 2 ^ j

theorem A_zero (x y : ℤ × Bits) (k : ℕ) : A x y k 0 = S x y k := by simp [A]

theorem A_succ (x y : ℤ × Bits) (k j : ℕ) :
    A x y k (j + 1) = S x y (k + j + 1) / 2 / 2 ^ j := by
  unfold A
  rw [Int.ediv_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2), ← pow_succ',
    show k + (j + 1) = k + j + 1 by omega]

theorem A_shift (x y : ℤ × Bits) (k j : ℕ) : A x y k (j + 1) = A x y (k + 1) j / 2 := by
  unfold A
  rw [Int.ediv_ediv_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ j), ← pow_succ,
    show k + (j + 1) = k + 1 + j by omega]

theorem A_mono_succ (x y : ℤ × Bits) (k j : ℕ) : A x y k j ≤ A x y k (j + 1) := by
  rw [A_succ]
  unfold A
  apply Int.ediv_le_ediv (by positivity)
  have := S_succ_bounds x y (k + j)
  omega

theorem A_mono (x y : ℤ × Bits) (k : ℕ) {j j' : ℕ} (h : j ≤ j') : A x y k j ≤ A x y k j' := by
  induction j', h using Nat.le_induction with
  | base => exact le_refl _
  | succ n _ ih => exact ih.trans (A_mono_succ x y k n)

theorem S_growth (x y : ℤ × Bits) (k : ℕ) :
    ∀ j, S x y (k + j) + 2 ≤ 2 ^ j * (S x y k + 2) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have := (S_succ_bounds x y (k + j)).2
    rw [show k + (j + 1) = k + j + 1 by omega, pow_succ]
    nlinarith

theorem A_le (x y : ℤ × Bits) (k j : ℕ) : A x y k j ≤ S x y k + 1 := by
  unfold A
  have hP : (0 : ℤ) < 2 ^ j := by positivity
  have hg := S_growth x y k j
  have hlt : S x y (k + j) / 2 ^ j < S x y k + 2 :=
    Int.ediv_lt_of_lt_mul hP (by nlinarith)
  omega

/-- The **greatest reading** at depth `k` of the composite counts from every finer depth. -/
noncomputable def Z (x y : ℤ × Bits) (k : ℕ) : ℤ := sSup (Set.range (A x y k))

theorem Z_bdd (x y : ℤ × Bits) (k : ℕ) : BddAbove (Set.range (A x y k)) :=
  ⟨S x y k + 1, by rintro _ ⟨j, rfl⟩; exact A_le x y k j⟩

theorem Z_mem (x y : ℤ × Bits) (k : ℕ) : Z x y k ∈ Set.range (A x y k) :=
  Int.csSup_mem (Set.range_nonempty _) (Z_bdd x y k)

theorem le_Z (x y : ℤ × Bits) (k j : ℕ) : A x y k j ≤ Z x y k :=
  le_csSup (Z_bdd x y k) ⟨j, rfl⟩

/-- **F — the greatest reading lies between the composite count and one more.** -/
theorem Z_bounds (x y : ℤ × Bits) (k : ℕ) : S x y k ≤ Z x y k ∧ Z x y k ≤ S x y k + 1 := by
  refine ⟨(A_zero x y k) ▸ le_Z x y k 0, ?_⟩
  obtain ⟨J, hJ⟩ := Z_mem x y k
  rw [← hJ]; exact A_le x y k J

/-- **F — THE GREATEST READINGS COHERE BY THE DOUBLING.** -/
theorem Z_succ (x y : ℤ × Bits) (k : ℕ) : Z x y (k + 1) / 2 = Z x y k := by
  obtain ⟨J, hJ⟩ := Z_mem x y (k + 1)
  have hstab : ∀ j, J ≤ j → A x y (k + 1) j = Z x y (k + 1) := fun j hj =>
    le_antisymm (le_Z x y (k + 1) j) (hJ ▸ A_mono x y (k + 1) hj)
  apply le_antisymm
  · rw [← hJ, ← A_shift]; exact le_Z x y k (J + 1)
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨j, rfl⟩
    calc A x y k j ≤ A x y k ((j + J) + 1) := A_mono x y k (by omega)
      _ = A x y (k + 1) (j + J) / 2 := A_shift x y k (j + J)
      _ = Z x y (k + 1) / 2 := by rw [hstab _ (by omega)]

/-- The sum's halves: whether the next depth's reading is the upper half of this one's. -/
noncomputable def sumBits (x y : ℤ × Bits) : Bits :=
  fun k => decide (Z x y (k + 1) = 2 * Z x y k + 1)

/-- **The sum**, as a placed position: rung the depth-`0` reading, halves read off the doubling. -/
noncomputable def sumPos (x y : ℤ × Bits) : ℤ × Bits := (Z x y 0, sumBits x y)

/-- **F — the sum's readings are the greatest readings.** -/
theorem C_sumPos (x y : ℤ × Bits) (k : ℕ) : C (sumPos x y) k = Z x y k := by
  induction k with
  | zero => rw [C_zero]; rfl
  | succ k ih =>
    rw [C_succ, ih]
    have h := Z_succ x y k
    by_cases hb : Z x y (k + 1) = 2 * Z x y k + 1
    · have : sumBits x y k = true := by simp [sumBits, hb]
      show 2 * Z x y k + ((sumBits x y k).toNat : ℤ) = Z x y (k + 1)
      rw [this]; simp; omega
    · have : sumBits x y k = false := by simp [sumBits, hb]
      show 2 * Z x y k + ((sumBits x y k).toNat : ℤ) = Z x y (k + 1)
      rw [this]; simp; omega

/-- **F — THE SUM EXISTS.** -/
theorem exists_sum (x y : ℤ × Bits) : IsSum x y (sumPos x y) := by
  rw [isSum_iff]
  intro k
  rw [C_sumPos]
  exact Z_bounds x y k

/-! ## §6 — the sum on the line -/

/-- **F — the sum is unique up to what no reading separates.** -/
theorem isSum_unique {x y z z' : ℤ × Bits} (h : IsSum x y z) (h' : IsSum x y z') :
    Indistinct z z' := by
  rw [isSum_iff] at h h'
  rw [indistinct_iff_C]
  intro k
  obtain ⟨h1, h2⟩ := h k
  obtain ⟨h3, h4⟩ := h' k
  constructor <;> linarith

/-- **F — the sum respects what no reading separates.** -/
theorem isSum_congr {x x' y y' z z' : ℤ × Bits} (hx : Indistinct x x') (hy : Indistinct y y')
    (h : IsSum x y z) (h' : IsSum x' y' z') : Indistinct z z' := by
  rw [isSum_iff] at h h'
  rw [indistinct_iff_C] at hx hy
  apply indistinct_of_bounded z z' 3
  intro k
  obtain ⟨h1, h2⟩ := h k
  obtain ⟨h3, h4⟩ := h' k
  obtain ⟨h5, h6⟩ := hx k
  obtain ⟨h7, h8⟩ := hy k
  push_cast
  constructor <;> linarith

/-- **Adding on the line.** -/
noncomputable def lineAdd : Line → Line → Line :=
  Quotient.lift₂ (s₁ := placedSetoid) (s₂ := placedSetoid) (fun x y => lpt (sumPos x y))
    (fun x y x' y' hx hy => Quotient.sound (isSum_congr hx hy (exists_sum x y) (exists_sum x' y')))

/-- **F — any sum of representatives is the sum of the points.** -/
theorem lineAdd_lpt {x y z : ℤ × Bits} (h : IsSum x y z) : lineAdd (lpt x) (lpt y) = lpt z :=
  Quotient.sound (isSum_unique (exists_sum x y) h)

/-! ## §7 — zero and negation -/

/-- **Zero**: the bedrock of rung `0`. -/
def zeroPos : ℤ × Bits := (0, bedrockBits)

theorem C_zeroPos (k : ℕ) : C zeroPos k = 0 := by
  simp [C, zeroPos, cellIndex_bedrock]

theorem cellIndex_not (a : Bits) (k : ℕ) :
    (cellIndex (fun i => !a i) k : ℤ) + cellIndex a k + 1 = 2 ^ k := by
  induction k with
  | zero => simp [cellIndex]
  | succ k ih =>
    rw [cellIndex_succ, cellIndex_succ, pow_succ]
    cases a k <;> simp <;> push_cast <;> linarith

/-- **Negation**: every half complemented, on rung `−n − 1`. -/
def negPos (x : ℤ × Bits) : ℤ × Bits := (-x.1 - 1, fun i => !x.2 i)

theorem C_negPos (x : ℤ × Bits) (k : ℕ) : C (negPos x) k = -C x k - 1 := by
  have := cellIndex_not x.2 k
  unfold C negPos
  simp only
  linear_combination this

theorem negPos_congr {x x' : ℤ × Bits} (h : Indistinct x x') : Indistinct (negPos x) (negPos x') := by
  rw [indistinct_iff_C] at h ⊢
  intro k
  rw [C_negPos, C_negPos]
  obtain ⟨h1, h2⟩ := h k
  constructor <;> linarith

/-- **Negating on the line.** -/
noncomputable def lineNeg : Line → Line :=
  Quotient.lift (s := placedSetoid) (fun x => lpt (negPos x))
    (fun x x' h => Quotient.sound (negPos_congr h))

theorem lineNeg_lpt (x : ℤ × Bits) : lineNeg (lpt x) = lpt (negPos x) := rfl

/-! ## §8 — the group laws -/

theorem lineAdd_comm (p q : Line) : lineAdd p q = lineAdd q p := by
  induction p using Quotient.inductionOn with | h x => ?_
  induction q using Quotient.inductionOn with | h y => ?_
  apply lineAdd_lpt
  rw [isSum_iff]
  intro k
  obtain ⟨h1, h2⟩ := (isSum_iff _ _ _).mp (exists_sum y x) k
  constructor <;> linarith

theorem lineAdd_zero (p : Line) : lineAdd p (lpt zeroPos) = p := by
  induction p using Quotient.inductionOn with | h x => ?_
  apply lineAdd_lpt
  rw [isSum_iff]
  intro k
  rw [C_zeroPos]
  constructor <;> linarith

theorem lineZero_add (p : Line) : lineAdd (lpt zeroPos) p = p := by
  rw [lineAdd_comm]; exact lineAdd_zero p

theorem lineNeg_add_cancel (p : Line) : lineAdd (lineNeg p) p = lpt zeroPos := by
  induction p using Quotient.inductionOn with | h x => ?_
  apply lineAdd_lpt
  rw [isSum_iff]
  intro k
  rw [C_negPos, C_zeroPos]
  constructor <;> linarith

theorem lineAdd_assoc (p q r : Line) : lineAdd (lineAdd p q) r = lineAdd p (lineAdd q r) := by
  induction p using Quotient.inductionOn with | h x => ?_
  induction q using Quotient.inductionOn with | h y => ?_
  induction r using Quotient.inductionOn with | h w => ?_
  show lpt (sumPos (sumPos x y) w) = lpt (sumPos x (sumPos y w))
  apply Quotient.sound
  apply indistinct_of_bounded _ _ 2
  intro k
  obtain ⟨h1, h2⟩ := (isSum_iff _ _ _).mp (exists_sum x y) k
  obtain ⟨h3, h4⟩ := (isSum_iff _ _ _).mp (exists_sum (sumPos x y) w) k
  obtain ⟨h5, h6⟩ := (isSum_iff _ _ _).mp (exists_sum y w) k
  obtain ⟨h7, h8⟩ := (isSum_iff _ _ _).mp (exists_sum x (sumPos y w)) k
  push_cast
  constructor <;> linarith

/-- **F — THE LINE IS A COMMUTATIVE GROUP UNDER ADDITION BY CARRY.** -/
noncomputable instance : Add Line := ⟨lineAdd⟩

noncomputable instance : Zero Line := ⟨lpt zeroPos⟩

noncomputable instance : Neg Line := ⟨lineNeg⟩

noncomputable instance lineAddCommGroup : AddCommGroup Line where
  add_assoc := lineAdd_assoc
  zero_add := lineZero_add
  add_zero := lineAdd_zero
  add_comm := lineAdd_comm
  neg_add_cancel := lineNeg_add_cancel
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- **F — on rung bedrocks the sum is the rung counts' sum.** -/
theorem bedrocks_add_as_the_count (n m : ℤ) :
    lineAdd (lpt (n, bedrockBits)) (lpt (m, bedrockBits)) = lpt (n + m, bedrockBits) := by
  apply lineAdd_lpt
  rw [isSum_iff]
  intro k
  simp only [C, cellIndex_bedrock]
  push_cast
  constructor <;> nlinarith

/-! ## §9 — capstone -/

/-- **F (capstone) — the line adds by the carry.**

(i) Every count is a stage, and `m` forced advances add `m` to the count; the composite at depth `k` is
`y`'s count of advances from `x`'s reading.
(ii) A sum — a position whose every reading is the composite or one forced advance beyond — exists, is
unique up to what no reading separates, and respects it; two positions within a bounded gap at every
depth are indistinct.
(iii) Adding descends to the line and makes it a commutative group, zero the bedrock of rung `0`,
negation the complement of every half; on rung bedrocks it is the rung counts' sum. -/
theorem the_line_adds_by_the_carry :
    (∀ (k : ℕ) (s : Stage k) (m : ℕ), count (next^[m] s) = count s + m) ∧
    (∀ (k : ℕ) (x y : ℤ × Bits), 0 ≤ C y k → composeAt k x y = next^[(C y k).toNat] (read k x)) ∧
    (∀ x y : ℤ × Bits, IsSum x y (sumPos x y)) ∧
    (∀ x y z z' : ℤ × Bits, IsSum x y z → IsSum x y z' → Indistinct z z') ∧
    (∀ x x' y y' z z' : ℤ × Bits, Indistinct x x' → Indistinct y y' → IsSum x y z →
      IsSum x' y' z' → Indistinct z z') ∧
    (∀ (x y : ℤ × Bits) (B : ℕ), (∀ k, C x k - C y k ≤ B ∧ C y k - C x k ≤ B) → Indistinct x y) ∧
    (∀ p q r : Line, lineAdd (lineAdd p q) r = lineAdd p (lineAdd q r)) ∧
    (∀ p q : Line, lineAdd p q = lineAdd q p) ∧
    (∀ p : Line, lineAdd p (lpt zeroPos) = p) ∧
    (∀ p : Line, lineAdd (lineNeg p) p = lpt zeroPos) ∧
    (∀ n m : ℤ, lineAdd (lpt (n, bedrockBits)) (lpt (m, bedrockBits)) = lpt (n + m, bedrockBits)) :=
  ⟨fun _ => count_iterate_next, composeAt_is_the_advances, exists_sum,
   fun _ _ _ _ => isSum_unique, fun _ _ _ _ _ _ => isSum_congr, indistinct_of_bounded,
   lineAdd_assoc, lineAdd_comm, lineAdd_zero, lineNeg_add_cancel, bedrocks_add_as_the_count⟩

/-! ## Axiom footprint -/

#print axioms count_iterate_next
#print axioms composeAt_is_the_advances
#print axioms indistinct_of_bounded
#print axioms Z_succ
#print axioms exists_sum
#print axioms isSum_congr
#print axioms lineAdd_assoc
#print axioms lineAddCommGroup
#print axioms bedrocks_add_as_the_count
#print axioms the_line_adds_by_the_carry

end RET.Convergence.TheLineAddsByTheCarry
