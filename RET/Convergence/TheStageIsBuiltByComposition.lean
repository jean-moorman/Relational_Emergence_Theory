/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheStageIsBuiltByComposition — each size-truncated stage is built from the stages at the scales
  `y / a²`, through the indecomposable covers and their composites

## The stage as a cover set

The covers present at scale `y` are `coverSet y = {n ≥ 1 : n² < y}` (`mem_coverSet`), and the stage is
their readings, `stage s y = ∑_{n ∈ coverSet y} n^{−s}`; it is the size-truncated stage of
`TheFoldAveragesTheTruncations` (`sizeStage_eq_stage`).

## Composition moves a cover down the ruler

A cover `m` is present at scale `y / a²` exactly when the composite `a · m` is present at scale `y`
(`mem_coverSet_div_sq`): composing with `a` translates the cover by `log a²` on the ruler.

## The split by one cover

For any cover `a ≥ 1` — an indecomposable one in particular — the stage splits into the covers not
composed with `a` and the composites `a · m`, which are the stage at `y / a²` read through `a^{−s}`:

  > `stage s y = ∑_{n ∈ coverSet y, a ∤ n} n^{−s} + a^{−s} · stage s (y / a²)` (`stage_splits_at_a_cover`)

## The ruler recursion

Weight each cover by its length on the ruler, `log n = ∑_{d ∣ n} Λ(d)` — the sum of its indecomposable
channels' lengths, one per iterate (`ArithmeticFunction.vonMangoldt_sum`). Every cover `n` present at
`y` factors as `n = d · m` with `d` present at `y` and `m` present at `y / d²`, so:

  > `∑_{n ∈ coverSet y} log n · n^{−s} = ∑_{d ∈ coverSet y} Λ(d) · d^{−s} · stage s (y / d²)`
  > (`the_ruler_recursion`)

The length-weighted stage at `y` is built from the stages at `y / d²`, each entered through the
channel `d`'s reading and weighted by its length: the stage written through composition.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheFoldAveragesTheTruncations
import Mathlib

namespace RET.Convergence.TheStageIsBuiltByComposition

open Complex ArithmeticFunction
open RET.Convergence.TheFoldAveragesTheTruncations (sizeStage)

/-! ## §1 — the stage as a cover set -/

/-- The **covers present at scale `y`**: `n ≥ 1` with `n² < y`. -/
noncomputable def coverSet (y : ℝ) : Finset ℕ :=
  (Finset.range (Nat.ceil y + 1)).filter (fun n => 1 ≤ n ∧ (n : ℝ) ^ 2 < y)

theorem mem_coverSet {y : ℝ} {n : ℕ} : n ∈ coverSet y ↔ 1 ≤ n ∧ (n : ℝ) ^ 2 < y := by
  unfold coverSet
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h.1
    have hle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hc := Nat.le_ceil y
    have : (n : ℝ) < (Nat.ceil y : ℝ) + 1 := by linarith [h.2]
    exact_mod_cast this

/-- The **stage** at scale `y`: every present cover, read at `s`. -/
noncomputable def stage (s : ℂ) (y : ℝ) : ℂ := ∑ n ∈ coverSet y, (n : ℂ) ^ (-s)

/-- **F — the stage is the size-truncated stage.** -/
theorem sizeStage_eq_stage (s : ℂ) (y : ℝ) : sizeStage s y = stage s y := by
  unfold sizeStage stage
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun n => n + 1) (fun n => n - 1) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter] at hn
    rw [mem_coverSet]
    dsimp only
    exact ⟨by omega, by exact_mod_cast hn.2⟩
  · intro n hn
    rw [mem_coverSet] at hn
    rw [Finset.mem_filter, Finset.mem_range]
    dsimp only
    have hn1 : n - 1 + 1 = n := by omega
    refine ⟨?_, by rw [hn1]; exact hn.2⟩
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
    have hle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hc := Nat.le_ceil y
    have : (n : ℝ) < (Nat.ceil y : ℝ) + 1 := by linarith [hn.2]
    have : n < Nat.ceil y + 1 := by exact_mod_cast this
    omega
  · intro n _; simp
  · intro n hn
    rw [mem_coverSet] at hn
    simp only; omega
  · intro n _; rfl

/-! ## §2 — composition moves a cover down the ruler -/

/-- **F — `m` is present at `y / a²` exactly when `a · m` is present at `y`.** -/
theorem mem_coverSet_div_sq {y : ℝ} {a m : ℕ} (ha : 1 ≤ a) :
    m ∈ coverSet (y / (a : ℝ) ^ 2) ↔ a * m ∈ coverSet y := by
  rw [mem_coverSet, mem_coverSet]
  have ha0 : (0 : ℝ) < (a : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    positivity
  rw [lt_div_iff₀ ha0]
  push_cast
  constructor
  · rintro ⟨hm, h⟩
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), by nlinarith⟩
  · rintro ⟨hm, h⟩
    refine ⟨?_, by nlinarith⟩
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp at hm
    · exact h0

/-! ## §3 — the split by one cover -/

/-- **F — THE STAGE SPLITS AT A COVER.** The covers not composed with `a`, plus the composites `a · m`,
which are the stage at `y / a²` read through `a^{−s}`. -/
theorem stage_splits_at_a_cover (s : ℂ) (y : ℝ) {a : ℕ} (ha : 1 ≤ a) :
    stage s y = (∑ n ∈ (coverSet y).filter (fun n => ¬ a ∣ n), (n : ℂ) ^ (-s))
      + (a : ℂ) ^ (-s) * stage s (y / (a : ℝ) ^ 2) := by
  unfold stage
  rw [← Finset.sum_filter_add_sum_filter_not (coverSet y) (fun n => a ∣ n), add_comm]
  congr 1
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_nbij' (fun m => a * m) (fun n => n / a) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter]
    exact ⟨(mem_coverSet_div_sq ha).mp hm, Dvd.intro m rfl⟩
  · intro n hn
    rw [Finset.mem_filter] at hn
    rw [mem_coverSet_div_sq ha, Nat.mul_div_cancel' hn.2]
    exact hn.1
  · intro m _; simp only; exact Nat.mul_div_cancel_left m (by omega)
  · intro n hn
    rw [Finset.mem_filter] at hn
    simp only; exact Nat.mul_div_cancel' hn.2
  · intro m _
    push_cast
    rw [Complex.natCast_mul_natCast_cpow]

/-! ## §4 — the ruler recursion -/

/-- The **length-weighted stage**: every present cover, weighted by its length `log n` on the ruler. -/
noncomputable def lengthStage (s : ℂ) (y : ℝ) : ℂ :=
  ∑ n ∈ coverSet y, ((Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s)

/-- **F — THE RULER RECURSION.** The length-weighted stage at `y` is built from the stages at `y / d²`,
each entered through the channel `d`'s reading and weighted by its length `Λ(d)`. -/
theorem the_ruler_recursion (s : ℂ) (y : ℝ) :
    lengthStage s y = ∑ d ∈ coverSet y, ((Λ d : ℝ) : ℂ) * (d : ℂ) ^ (-s) * stage s (y / (d : ℝ) ^ 2) := by
  unfold lengthStage stage
  have hL : ∀ n ∈ coverSet y, ((Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s)
      = ∑ d ∈ n.divisors, ((Λ d : ℝ) : ℂ) * (n : ℂ) ^ (-s) := by
    intro n _
    rw [← Finset.sum_mul, ← vonMangoldt_sum]
    push_cast; rfl
  rw [Finset.sum_congr rfl hL]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1 / p.2⟩) (fun q _ => ⟨q.1 * q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, d⟩ hp
    rw [Finset.mem_sigma] at hp ⊢
    dsimp only at hp ⊢
    obtain ⟨hn, hd⟩ := hp
    rw [Nat.mem_divisors] at hd
    have hn' := mem_coverSet.mp hn
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (by omega)
    have hdn : d ≤ n := Nat.le_of_dvd (by omega) hd.1
    refine ⟨mem_coverSet.mpr ⟨hd0, ?_⟩, ?_⟩
    · have : (d : ℝ) ≤ n := by exact_mod_cast hdn
      have : (0 : ℝ) ≤ d := by positivity
      nlinarith [hn'.2]
    · rw [mem_coverSet_div_sq hd0, Nat.mul_div_cancel' hd.1]; exact hn
  · rintro ⟨d, m⟩ hq
    rw [Finset.mem_sigma] at hq ⊢
    dsimp only at hq ⊢
    obtain ⟨hd, hm⟩ := hq
    have hd1 := (mem_coverSet.mp hd).1
    have hdm := (mem_coverSet_div_sq hd1).mp hm
    refine ⟨hdm, ?_⟩
    rw [Nat.mem_divisors]
    exact ⟨Dvd.intro m rfl, by have := (mem_coverSet.mp hdm).1; omega⟩
  · rintro ⟨n, d⟩ hp
    rw [Finset.mem_sigma, Nat.mem_divisors] at hp
    dsimp only at hp ⊢
    rw [Nat.mul_div_cancel' hp.2.1]
  · rintro ⟨d, m⟩ hq
    rw [Finset.mem_sigma] at hq
    dsimp only at hq ⊢
    have hd1 := (mem_coverSet.mp hq.1).1
    rw [Nat.mul_div_cancel_left m (by omega : 0 < d)]
  · rintro ⟨n, d⟩ hp
    rw [Finset.mem_sigma, Nat.mem_divisors] at hp
    dsimp only at hp ⊢
    rw [mul_assoc, ← Complex.natCast_mul_natCast_cpow, ← Nat.cast_mul, Nat.mul_div_cancel' hp.2.1]

/-! ## §5 — capstone -/

/-- **F (capstone) — THE STAGE IS BUILT BY COMPOSITION.**

(i) The stage is the size-truncated stage, read over the covers present at `y`.
(ii) Composing with `a` moves a cover between the scales `y / a²` and `y`.
(iii) The stage splits at any cover `a` into the covers not composed with `a` and `a^{−s}` times the
stage at `y / a²`.
(iv) The length-weighted stage at `y` is the channels' lengths and readings applied to the stages at
`y / d²`. -/
theorem the_stage_is_built_by_composition (s : ℂ) (y : ℝ) :
    sizeStage s y = stage s y ∧
    (∀ {a m : ℕ}, 1 ≤ a → (m ∈ coverSet (y / (a : ℝ) ^ 2) ↔ a * m ∈ coverSet y)) ∧
    (∀ {a : ℕ}, 1 ≤ a → stage s y = (∑ n ∈ (coverSet y).filter (fun n => ¬ a ∣ n), (n : ℂ) ^ (-s))
      + (a : ℂ) ^ (-s) * stage s (y / (a : ℝ) ^ 2)) ∧
    lengthStage s y = ∑ d ∈ coverSet y, ((Λ d : ℝ) : ℂ) * (d : ℂ) ^ (-s) * stage s (y / (d : ℝ) ^ 2) :=
  ⟨sizeStage_eq_stage s y, fun ha => mem_coverSet_div_sq ha,
   fun ha => stage_splits_at_a_cover s y ha, the_ruler_recursion s y⟩

/-! ## Axiom footprint -/

#print axioms mem_coverSet
#print axioms sizeStage_eq_stage
#print axioms mem_coverSet_div_sq
#print axioms stage_splits_at_a_cover
#print axioms the_ruler_recursion
#print axioms the_stage_is_built_by_composition

end RET.Convergence.TheStageIsBuiltByComposition
