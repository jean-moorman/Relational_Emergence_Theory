/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheHalvingCellsCarryEqualWeight — a weight on each depth's cells that the carry step carries is the
  same on every cell; if each cell weighs its two halves and the rung weighs one, the depth-`n` cell
  weighs `1 / 2ⁿ`; the reading of a run of `m` consecutive depth-`n` cells is `m / 2ⁿ` rungs, the same
  run read one depth finer, and unchanged by a shift of one rung

## §1 — equal weight

`CellWeight W`: for each depth `n`, `W n : Stage n → ℝ` is carried by the carry step,
`W n (next x) = W n x` (`TheCarryAndTheGluingAreForced.next`). Then `W n x = W n y` for any two stages of
depth `n` (`the_cells_weigh_alike`, from `TheStagesBearNoDerivedDistinction.carried_is_constant`).

## §2 — the halving fixes the weight

If a depth-`n` cell weighs the sum of its two halves at depth `n + 1`, and a depth-`0` stage weighs one
rung, every depth-`n` cell weighs `1 / 2ⁿ` (`the_cell_weight_is_forced`).

## §3 — the length along depth

The reading of `m` consecutive depth-`n` cells is `m / 2ⁿ` rungs (`runReading`); it equals the reading of
the same run at depth `n + 1`, `2m / 2ⁿ⁺¹` (`the_run_reads_alike_one_depth_finer`); and a shift of one rung,
`2ⁿ` cells, leaves the cells' weights unchanged (`a_rung_shift_keeps_the_weight`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheStagesBearNoDerivedDistinction

namespace RET.Convergence.TheHalvingCellsCarryEqualWeight

open RET.Convergence.TheCarryAndTheGluingAreForced (Stage next)
open RET.Convergence.TheStagesBearNoDerivedDistinction (carried_is_constant)

/-! ## §1 — equal weight -/

/-- A **cell weight**: for each depth, a weight on its stages carried by the carry step. -/
def CellWeight (W : (n : ℕ) → Stage n → ℝ) : Prop := ∀ n (x : Stage n), W n (next x) = W n x

/-- **F — THE CELLS WEIGH ALIKE**: a carried weight is the same on every cell of a depth. -/
theorem the_cells_weigh_alike {W : (n : ℕ) → Stage n → ℝ} (hW : CellWeight W) (n : ℕ)
    (x y : Stage n) : W n x = W n y := by
  have := carried_is_constant (P := fun z => W n z = W n x) (fun z => by
    show W n z = W n x ↔ W n (next z) = W n x
    rw [hW n z]) x y
  exact (this.mp rfl).symm

/-! ## §2 — the halving fixes the weight -/

/-- The lower half of a depth-`n` cell, at depth `n + 1`. -/
def lowerHalf {n : ℕ} (x : Stage n) : Stage (n + 1) :=
  ⟨x.rung, 2 * x.cell, by have := x.lt; rw [pow_succ]; omega⟩

/-- The upper half of a depth-`n` cell, at depth `n + 1`. -/
def upperHalf {n : ℕ} (x : Stage n) : Stage (n + 1) :=
  ⟨x.rung, 2 * x.cell + 1, by have := x.lt; rw [pow_succ]; omega⟩

/-- The rung's bedrock at depth `0`. -/
def bedrock0 : Stage 0 := ⟨0, 0, by norm_num⟩

/-- **F — THE CELL WEIGHT IS FORCED**: carried, halving, and the rung weighing one, every depth-`n` cell
weighs `1 / 2ⁿ`. -/
theorem the_cell_weight_is_forced {W : (n : ℕ) → Stage n → ℝ} (hW : CellWeight W)
    (hhalf : ∀ n (x : Stage n), W n x = W (n + 1) (lowerHalf x) + W (n + 1) (upperHalf x))
    (hunit : W 0 bedrock0 = 1) : ∀ n (x : Stage n), W n x = 1 / 2 ^ n := by
  intro n
  induction n with
  | zero => intro x; rw [the_cells_weigh_alike hW 0 x bedrock0, hunit]; norm_num
  | succ n ih =>
      intro x
      have h := hhalf n bedrock0'
      rw [the_cells_weigh_alike hW (n + 1) (upperHalf bedrock0') (lowerHalf bedrock0'), ih] at h
      rw [the_cells_weigh_alike hW (n + 1) x (lowerHalf bedrock0'), pow_succ,
        show (1 : ℝ) / (2 ^ n * 2) = (1 / 2 ^ n) / 2 by ring]
      linarith
where
  bedrock0' {n : ℕ} : Stage n := ⟨0, 0, Nat.two_pow_pos n⟩

/-! ## §3 — the length along depth -/

/-- The **reading of a run** of `m` consecutive depth-`n` cells, in rungs. -/
noncomputable def runReading (n m : ℕ) : ℝ := m * (1 / 2 ^ n)

/-- **F — a run reads alike one depth finer**: `m` cells at depth `n` are `2m` cells at depth `n + 1`. -/
theorem the_run_reads_alike_one_depth_finer (n m : ℕ) :
    runReading (n + 1) (2 * m) = runReading n m := by
  unfold runReading; push_cast; rw [pow_succ]; field_simp

/-- **F — a rung is `2ⁿ` cells, reading one rung.** -/
theorem a_rung_reads_one (n : ℕ) : runReading n (2 ^ n) = 1 := by
  unfold runReading; push_cast; field_simp

/-- The shift of a stage by one rung. -/
def rungShift {n : ℕ} (x : Stage n) : Stage n := ⟨x.rung + 1, x.cell, x.lt⟩

/-- **F — a rung shift keeps the weight.** -/
theorem a_rung_shift_keeps_the_weight {W : (n : ℕ) → Stage n → ℝ} (hW : CellWeight W) (n : ℕ)
    (x : Stage n) : W n (rungShift x) = W n x :=
  the_cells_weigh_alike hW n _ _

/-! ## §4 — capstone -/

/-- **F (capstone) — the halving cells carry equal weight.** A carried weight is the same on every cell
of a depth; halving with the rung weighing one forces `1 / 2ⁿ`; a run of `m` cells reads `m / 2ⁿ` rungs,
alike one depth finer, a whole rung reading one; and a rung shift keeps the weight. -/
theorem the_halving_cells_carry_equal_weight :
    (∀ W : (n : ℕ) → Stage n → ℝ, CellWeight W → ∀ n (x y : Stage n), W n x = W n y) ∧
    (∀ W : (n : ℕ) → Stage n → ℝ, CellWeight W →
      (∀ n (x : Stage n), W n x = W (n + 1) (lowerHalf x) + W (n + 1) (upperHalf x)) →
      W 0 bedrock0 = 1 → ∀ n (x : Stage n), W n x = 1 / 2 ^ n) ∧
    (∀ n m : ℕ, runReading (n + 1) (2 * m) = runReading n m) ∧
    (∀ n : ℕ, runReading n (2 ^ n) = 1) :=
  ⟨fun _ hW n x y => the_cells_weigh_alike hW n x y,
   fun _ hW hh hu => the_cell_weight_is_forced hW hh hu,
   the_run_reads_alike_one_depth_finer, a_rung_reads_one⟩

#print axioms the_cells_weigh_alike
#print axioms the_cell_weight_is_forced
#print axioms the_halving_cells_carry_equal_weight

end RET.Convergence.TheHalvingCellsCarryEqualWeight
