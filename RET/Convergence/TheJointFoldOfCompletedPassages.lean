/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheJointFoldOfCompletedPassages — a completed passage at weld height `ρ`, read on the fibre at height
  `t`, contributes the fold `(1 + δ²/(ρ − t)²)(1 + δ²/(ρ + t)²)`; finitely many completed passages fold
  jointly into a series in `δ²` whose depth-`n` weight is the `n`-th elementary symmetric function of
  their rates, which is nonnegative; and the Cauchy product of nonnegative weights is nonnegative

## §1 — one completed passage

For real `ρ ≠ 0` with `ρ ≠ ±t`, the passage's factor on the fibre satisfies
`‖1 − (t − δi)²/ρ²‖² = (1 − t²/ρ²)² · passageFold ρ t δ` (`the_passage_factor_is_its_fold`).

## §2 — the joint fold

For a finite set of passage heights, the product of their folds is
`Σₙ esymm n (rates) · δ^(2n)`, where the rates are `1/(ρ − t)²` and `1/(ρ + t)²` for each height
(`the_joint_fold_is_the_elementary_symmetric_series`). Every depth-`n` weight is nonnegative
(`the_joint_fold_weights_are_nonneg`).

## §3 — the Cauchy product

The Cauchy product of two sequences of nonnegative weights has nonnegative weights
(`the_cauchy_product_of_nonneg_weights_is_nonneg`).

0-sorry, standard trio, no `native_decide`.
-/

import Mathlib

namespace RET.Convergence.TheJointFoldOfCompletedPassages

open Complex

/-! ## §1 — one completed passage -/

/-- The fold a completed passage at weld height `ρ` contributes on the fibre at height `t`. -/
noncomputable def passageFold (ρ t δ : ℝ) : ℝ := (1 + δ ^ 2 / (ρ - t) ^ 2) * (1 + δ ^ 2 / (ρ + t) ^ 2)

/-- The passage's factor on the fibre, split into its real and imaginary parts. -/
theorem passage_factor_eq (ρ t δ : ℝ) (hρ : ρ ≠ 0) :
    1 - ((t : ℂ) - (δ : ℂ) * I) ^ 2 / ((ρ : ℂ) ^ 2) =
      (((ρ ^ 2 - t ^ 2 + δ ^ 2) / ρ ^ 2 : ℝ) : ℂ) + (((2 * t * δ) / ρ ^ 2 : ℝ) : ℂ) * I := by
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
  push_cast
  field_simp
  linear_combination (-(δ : ℂ) ^ 2) * I_sq

/-- **F — the passage's factor is its fold**: `‖1 − (t − δi)²/ρ²‖² = (1 − t²/ρ²)² · passageFold ρ t δ`
for `ρ ≠ 0`, `ρ ≠ ±t`. -/
theorem the_passage_factor_is_its_fold (ρ t δ : ℝ) (hρ : ρ ≠ 0) (h1 : ρ ≠ t) (h2 : ρ ≠ -t) :
    ‖1 - ((t : ℂ) - (δ : ℂ) * I) ^ 2 / ((ρ : ℂ) ^ 2)‖ ^ 2 = (1 - t ^ 2 / ρ ^ 2) ^ 2 * passageFold ρ t δ := by
  have hm : ρ - t ≠ 0 := sub_ne_zero.mpr h1
  have hp : ρ + t ≠ 0 := by intro h; apply h2; linarith
  rw [passage_factor_eq ρ t δ hρ, Complex.sq_norm, normSq_add_mul_I]
  unfold passageFold
  field_simp
  ring

/-! ## §2 — the joint fold -/

/-- The rates of a finite set of passage heights on the fibre at height `t`. -/
noncomputable def foldRates (s : Finset ℝ) (t : ℝ) : Multiset ℝ :=
  s.val.bind (fun ρ => {1 / (ρ - t) ^ 2, 1 / (ρ + t) ^ 2})

/-- The depth-`0` elementary symmetric function is `1`. -/
theorem esymm_zero (m : Multiset ℝ) : m.esymm 0 = 1 := by
  simp [Multiset.esymm, Multiset.powersetCard_zero_left]

/-- Past the multiset's size, the elementary symmetric function is `0`. -/
theorem esymm_card_succ (m : Multiset ℝ) : m.esymm (Multiset.card m + 1) = 0 := by
  simp [Multiset.esymm]

/-- Adjoining `a`: `e_{n+1}(a :: m) = e_{n+1}(m) + a · e_n(m)`. -/
theorem esymm_cons_succ (a : ℝ) (m : Multiset ℝ) (n : ℕ) :
    (a ::ₘ m).esymm (n + 1) = m.esymm (n + 1) + a * m.esymm n := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]

/-- **The product of `1 + r x` over a multiset is the elementary symmetric series.** -/
theorem prod_one_add_mul_eq_sum_esymm (m : Multiset ℝ) (x : ℝ) :
    (m.map (fun r => 1 + r * x)).prod =
      ∑ n ∈ Finset.range (Multiset.card m + 1), m.esymm n * x ^ n := by
  induction m using Multiset.induction_on with
  | empty => simp [esymm_zero]
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.card_cons,
      Finset.sum_range_succ' (fun n => (a ::ₘ m).esymm n * x ^ n)]
    simp only [esymm_cons_succ, esymm_zero, pow_zero, mul_one]
    have e1 : ∑ i ∈ Finset.range (Multiset.card m + 1), (m.esymm (i + 1) + a * m.esymm i) * x ^ (i + 1)
        = (∑ i ∈ Finset.range (Multiset.card m + 1), m.esymm (i + 1) * x ^ (i + 1)) +
          a * x * ∑ i ∈ Finset.range (Multiset.card m + 1), m.esymm i * x ^ i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have e2 : (∑ i ∈ Finset.range (Multiset.card m + 1), m.esymm (i + 1) * x ^ (i + 1)) + 1 =
        ∑ i ∈ Finset.range (Multiset.card m + 1), m.esymm i * x ^ i := by
      have := Finset.sum_range_succ' (fun i => m.esymm i * x ^ i) (Multiset.card m + 1)
      rw [Finset.sum_range_succ, esymm_card_succ, zero_mul, add_zero, esymm_zero, pow_zero,
        mul_one] at this
      exact this.symm
    rw [e1]
    linear_combination (-1 : ℝ) * e2

/-- **F — the joint fold is the elementary symmetric series**:
`∏ ρ ∈ s, passageFold ρ t δ = Σₙ esymm (foldRates s t) n · δ^(2n)`. -/
theorem the_joint_fold_is_the_elementary_symmetric_series (s : Finset ℝ) (t δ : ℝ) :
    ∏ ρ ∈ s, passageFold ρ t δ =
      ∑ n ∈ Finset.range (Multiset.card (foldRates s t) + 1), (foldRates s t).esymm n * δ ^ (2 * n) := by
  have h1 : ∀ ρ, passageFold ρ t δ =
      (({1 / (ρ - t) ^ 2, 1 / (ρ + t) ^ 2} : Multiset ℝ).map (fun r => 1 + r * δ ^ 2)).prod := by
    intro ρ
    simp only [passageFold, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]
    ring
  simp_rw [pow_mul]
  rw [← prod_one_add_mul_eq_sum_esymm, foldRates, Multiset.map_bind, Multiset.prod_bind,
    Finset.prod_eq_multiset_prod]
  congr 1
  exact Multiset.map_congr rfl fun ρ _ => h1 ρ

/-- **F — every joint fold weight is nonnegative.** -/
theorem the_joint_fold_weights_are_nonneg (s : Finset ℝ) (t : ℝ) (n : ℕ) :
    0 ≤ (foldRates s t).esymm n := by
  have hm : ∀ r ∈ foldRates s t, 0 ≤ r := by
    intro r hr
    simp only [foldRates, Multiset.mem_bind, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hr
    obtain ⟨ρ, _, rfl | rfl⟩ := hr <;> positivity
  refine Multiset.sum_nonneg fun x hx => ?_
  obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hx
  exact Multiset.prod_nonneg fun r hr =>
    hm r (Multiset.mem_of_le (Multiset.mem_powersetCard.mp hu).1 hr)

/-! ## §3 — the Cauchy product -/

/-- **F — the Cauchy product of nonnegative weights is nonnegative.** -/
theorem the_cauchy_product_of_nonneg_weights_is_nonneg (a b : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hb : ∀ n, 0 ≤ b n) (n : ℕ) :
    0 ≤ ∑ k ∈ Finset.range (n + 1), a k * b (n - k) :=
  Finset.sum_nonneg fun k _ => mul_nonneg (ha k) (hb (n - k))

/-- **F — THE JOINT FOLD OF COMPLETED PASSAGES**: the conjunction of the results above. -/
theorem the_joint_fold_of_completed_passages :
    (∀ ρ t δ : ℝ, ρ ≠ 0 → ρ ≠ t → ρ ≠ -t →
      ‖1 - ((t : ℂ) - (δ : ℂ) * I) ^ 2 / ((ρ : ℂ) ^ 2)‖ ^ 2 =
        (1 - t ^ 2 / ρ ^ 2) ^ 2 * passageFold ρ t δ) ∧
    (∀ (s : Finset ℝ) (t δ : ℝ), ∏ ρ ∈ s, passageFold ρ t δ =
      ∑ n ∈ Finset.range (Multiset.card (foldRates s t) + 1),
        (foldRates s t).esymm n * δ ^ (2 * n)) ∧
    (∀ (s : Finset ℝ) (t : ℝ) (n : ℕ), 0 ≤ (foldRates s t).esymm n) ∧
    (∀ a b : ℕ → ℝ, (∀ n, 0 ≤ a n) → (∀ n, 0 ≤ b n) →
      ∀ n, 0 ≤ ∑ k ∈ Finset.range (n + 1), a k * b (n - k)) :=
  ⟨the_passage_factor_is_its_fold, the_joint_fold_is_the_elementary_symmetric_series,
    the_joint_fold_weights_are_nonneg, the_cauchy_product_of_nonneg_weights_is_nonneg⟩

/-! ## Axiom footprint -/

#print axioms the_passage_factor_is_its_fold
#print axioms the_joint_fold_is_the_elementary_symmetric_series
#print axioms the_joint_fold_weights_are_nonneg
#print axioms the_cauchy_product_of_nonneg_weights_is_nonneg
#print axioms the_joint_fold_of_completed_passages

end RET.Convergence.TheJointFoldOfCompletedPassages
