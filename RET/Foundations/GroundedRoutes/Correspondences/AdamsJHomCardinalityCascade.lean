/-
Copyright (c) 2026 RET program. GPL-3.0.

# AdamsJHomCardinalityCascade

The denominators of `B_{2k} / (4k)` at `k = 1, …, 7`:

  `24, 240, 504, 480, 264, 65520, 24`.

`ImJStemIndex.cardinality i` is defined as the denominator of `B_{2k} / (4k)` at the index
`k = i.index`, and `ImJStemIndex.stem i` as `4k − 1`. Each value is a theorem: `k = 1, …, 5` are
`RET.Convergence.ImJBernoulli.ImJ_card_k_one` … `ImJ_card_k_five`, and `k = 6, 7` follow from
`B₁₂ = −691/2730` and `B₁₄ = 7/6`, solved here from the Bernoulli recurrence `sum_bernoulli` in the
already-known smaller values (`bernoulli_twelve`, `bernoulli_fourteen`). Every step is kernel-checked
(`norm_num`, `linarith`); there is no `native_decide`.

At `k = 1, 2` the stems are those of `ν` and `σ` in `HopfTowerWithAmbient`
(`k1_matches_nu_stratum`, `k2_matches_sigma_stratum`).

The module's name refers to Adams' identification of these denominators with the orders of the image
of `J` in `π_{4k−1}^s`; no statement here makes that identification.
-/

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.DeriveFintype
import Mathlib.NumberTheory.Bernoulli
import RET.Convergence.ImJBernoulli
import RET.Foundations.GroundedRoutes.Correspondences.HopfTowerWithAmbient

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.AdamsJHomCardinalityCascade

open RET.Foundations.GroundedRoutes.Correspondences.HopfTowerWithAmbient

/-! ## `B₁₂` and `B₁₄` from the recurrence

Each value is solved from `sum_bernoulli (2k + 1)` (`∑_{j < n} (n.choose j) · B_j = 0` for `n ≠ 1`), a
finite linear relation in the smaller values, which `RET.Convergence.ImJBernoulli` supplies up to
`B₁₀`. -/

/-- `B₁₂ = −691/2730`. -/
theorem bernoulli_twelve : bernoulli 12 = -691 / 2730 := by
  have h := sum_bernoulli 13
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    bernoulli_zero, bernoulli_one,
    RET.Convergence.ImJBernoulli.bernoulli_two, RET.Convergence.ImJBernoulli.bernoulli_four,
    RET.Convergence.ImJBernoulli.bernoulli_six, RET.Convergence.ImJBernoulli.bernoulli_eight,
    RET.Convergence.ImJBernoulli.bernoulli_ten,
    bernoulli_eq_zero_of_odd (show Odd 3 by decide) (by norm_num),
    bernoulli_eq_zero_of_odd (show Odd 5 by decide) (by norm_num),
    bernoulli_eq_zero_of_odd (show Odd 7 by decide) (by norm_num),
    bernoulli_eq_zero_of_odd (show Odd 9 by decide) (by norm_num),
    bernoulli_eq_zero_of_odd (show Odd 11 by decide) (by norm_num)] at h
  norm_num [Nat.choose] at h; linarith

/-- `B₁₄ = 7/6`. -/
theorem bernoulli_fourteen : bernoulli 14 = 7 / 6 := by
  have h := sum_bernoulli 15
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    bernoulli_zero, bernoulli_one,
    RET.Convergence.ImJBernoulli.bernoulli_two, RET.Convergence.ImJBernoulli.bernoulli_four,
    RET.Convergence.ImJBernoulli.bernoulli_six, RET.Convergence.ImJBernoulli.bernoulli_eight,
    RET.Convergence.ImJBernoulli.bernoulli_ten, bernoulli_twelve,
    bernoulli_eq_zero_of_odd (show Odd 3 by decide) (by norm_num),
    bernoulli_eq_zero_of_odd (show Odd 5 by decide) (by norm_num),
    bernoulli_eq_zero_of_odd (show Odd 7 by decide) (by norm_num),
    bernoulli_eq_zero_of_odd (show Odd 9 by decide) (by norm_num),
    bernoulli_eq_zero_of_odd (show Odd 11 by decide) (by norm_num),
    bernoulli_eq_zero_of_odd (show Odd 13 by decide) (by norm_num)] at h
  norm_num [Nat.choose] at h; linarith

/-! ## The table -/

/-- The indices `k = 1, …, 7`. -/
inductive ImJStemIndex : Type where
  | k1 | k2 | k3 | k4 | k5 | k6 | k7
  deriving DecidableEq, Repr, Fintype

/-- The index `k` as a natural number. -/
def ImJStemIndex.index : ImJStemIndex → ℕ
  | .k1 => 1 | .k2 => 2 | .k3 => 3 | .k4 => 4 | .k5 => 5 | .k6 => 6 | .k7 => 7

/-- The denominator of `B_{2k} / (4k)` at the index `k`. -/
def ImJStemIndex.cardinality (i : ImJStemIndex) : ℕ :=
  (bernoulli (2 * i.index) / ((4 * i.index : ℕ) : ℚ)).den

/-- The stem `4k − 1` at the index `k`. -/
def ImJStemIndex.stem (i : ImJStemIndex) : ℕ := 4 * i.index - 1

/-- `denom(B₂ / 4) = 24`. -/
theorem ImJStemIndex.cardinality_k1 : ImJStemIndex.k1.cardinality = 24 :=
  RET.Convergence.ImJBernoulli.ImJ_card_k_one

/-- `denom(B₄ / 8) = 240`. -/
theorem ImJStemIndex.cardinality_k2 : ImJStemIndex.k2.cardinality = 240 :=
  RET.Convergence.ImJBernoulli.ImJ_card_k_two

/-- `denom(B₆ / 12) = 504`. -/
theorem ImJStemIndex.cardinality_k3 : ImJStemIndex.k3.cardinality = 504 :=
  RET.Convergence.ImJBernoulli.ImJ_card_k_three

/-- `denom(B₈ / 16) = 480`. -/
theorem ImJStemIndex.cardinality_k4 : ImJStemIndex.k4.cardinality = 480 :=
  RET.Convergence.ImJBernoulli.ImJ_card_k_four

/-- `denom(B₁₀ / 20) = 264`. -/
theorem ImJStemIndex.cardinality_k5 : ImJStemIndex.k5.cardinality = 264 :=
  RET.Convergence.ImJBernoulli.ImJ_card_k_five

/-- `denom(B₁₂ / 24) = denom(−691/65520) = 65520`. -/
theorem ImJStemIndex.cardinality_k6 : ImJStemIndex.k6.cardinality = 65520 := by
  show (bernoulli 12 / ((24 : ℕ) : ℚ)).den = 65520
  rw [bernoulli_twelve]; norm_num

/-- `denom(B₁₄ / 28) = denom(1/24) = 24`. -/
theorem ImJStemIndex.cardinality_k7 : ImJStemIndex.k7.cardinality = 24 := by
  show (bernoulli 14 / ((28 : ℕ) : ℚ)).den = 24
  rw [bernoulli_fourteen]; norm_num

/-- All seven denominators. -/
theorem cardinality_table :
    ImJStemIndex.k1.cardinality = 24 ∧
    ImJStemIndex.k2.cardinality = 240 ∧
    ImJStemIndex.k3.cardinality = 504 ∧
    ImJStemIndex.k4.cardinality = 480 ∧
    ImJStemIndex.k5.cardinality = 264 ∧
    ImJStemIndex.k6.cardinality = 65520 ∧
    ImJStemIndex.k7.cardinality = 24 :=
  ⟨ImJStemIndex.cardinality_k1, ImJStemIndex.cardinality_k2, ImJStemIndex.cardinality_k3,
   ImJStemIndex.cardinality_k4, ImJStemIndex.cardinality_k5, ImJStemIndex.cardinality_k6,
   ImJStemIndex.cardinality_k7⟩

/-- At `k = 1` the denominator is `24` and the stem is `ν`'s. -/
theorem k1_matches_nu_stratum :
    ImJStemIndex.k1.cardinality = 24 ∧
    ImJStemIndex.k1.stem = HopfTowerElement.nu.stem :=
  ⟨ImJStemIndex.cardinality_k1, by decide⟩

/-- At `k = 2` the denominator is `240` and the stem is `σ`'s. -/
theorem k2_matches_sigma_stratum :
    ImJStemIndex.k2.cardinality = 240 ∧
    ImJStemIndex.k2.stem = HopfTowerElement.sigma.stem :=
  ⟨ImJStemIndex.cardinality_k2, by decide⟩

theorem cardinality_cascade_total :
    Fintype.card ImJStemIndex = 7 := by decide

theorem adams_jhom_cascade_joint_specification :
    Fintype.card ImJStemIndex = 7 ∧
    ImJStemIndex.k1.cardinality = 24 ∧
    ImJStemIndex.k2.cardinality = 240 ∧
    ImJStemIndex.k3.cardinality = 504 :=
  ⟨cardinality_cascade_total, ImJStemIndex.cardinality_k1, ImJStemIndex.cardinality_k2,
   ImJStemIndex.cardinality_k3⟩

end RET.Foundations.GroundedRoutes.Correspondences.AdamsJHomCardinalityCascade
