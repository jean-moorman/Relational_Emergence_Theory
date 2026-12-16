/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.HopfStemFromDoublingDepth:
  the tower's stems `1, 3, 7` and dimensions `2, 4, 8` as functions of the doubling depth —
  `stem(k) = 2^k − 1`, `dim(k) = 2^k` — at the three depths the cap on the doubling leaves

The Cayley–Dickson doubling at depth `k` has dimension `doublingDim k = 2^k`, and the stem is
`hopfStem k = 2^k − 1 = doublingDim k − 1` (`hopfStem_eq_dim_sub_one`). At depths `1, 2, 3` these are
`2, 4, 8` and `1, 3, 7` (`doublingDims_2_4_8`, `hopfStems_1_3_7`). Depths are code-depths: the seed is
`0`, and the three doublings are `1, 2, 3`.

**The depths stop at three because the break is what the next doubling loses**
(`cascade_capped_at_depth_three`, from `CayleyDicksonZeroDivisorCap`): sedenion left alternativity
would make every octonion associator vanish, and the depth-3 associator is nonzero, so the sedenions
are not left alternative; and they have a zero divisor whose product vanishes because that associator
cancels.

The source, target and fiber dimensions `2^{k+1} − 1`, `2^k`, `2^k − 1` are generated from the same
depth (§5), with the stem equal to source minus target at every depth.
-/

import RET.Convergence.CayleyDicksonZeroDivisorCap

set_option linter.unusedVariables false

namespace RET.Convergence.HopfStemFromDoublingDepth


/-! ## §1 — The generated quantities (functions of the doubling depth `k`) -/

/-- The **Cayley–Dickson dimension at depth `k`**: `2^k` (the iterated `ℤ/2` doubling). -/
def doublingDim (k : ℕ) : ℕ := 2 ^ k

/-- The **stem at depth `k`**: `2^k − 1`, one less than the doubling dimension. -/
def hopfStem (k : ℕ) : ℕ := 2 ^ k - 1

/-- **REAL — the stem is one less than the doubling dimension**: `stem(k) = dim(k) − 1`. -/
theorem hopfStem_eq_dim_sub_one (k : ℕ) : hopfStem k = doublingDim k - 1 := rfl

/-! ## §2 — The generated values are `{2,4,8}` and `{1,3,7}` -/

/-- **REAL — the doubling dimensions at depths 1,2,3 are `2, 4, 8`** (`ℂ, ℍ, 𝕆`). -/
theorem doublingDims_2_4_8 :
    doublingDim 1 = 2 ∧ doublingDim 2 = 4 ∧ doublingDim 3 = 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **REAL — the Hopf-tower stems at depths 1,2,3 are `1, 3, 7`** — generated as `2^k − 1`, not
posited. -/
theorem hopfStems_1_3_7 :
    hopfStem 1 = 1 ∧ hopfStem 2 = 3 ∧ hopfStem 3 = 7 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ## §4 — The tower has exactly three rungs: the break is what the next doubling loses -/

/-- **REAL — the tower caps at depth 3** (re-export of `CayleyDicksonZeroDivisorCap`). The octonions
are left alternative and have no zero divisors; the next doubling is not left alternative, because
sedenion left alternativity would make every octonion associator vanish and the depth-3 associator is
nonzero; and it has a zero divisor. -/
theorem cascade_capped_at_depth_three :
    (∀ x y : RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.OO,
      x * y = 0 → x = 0 ∨ y = 0) ∧
    (¬ ∀ x y : CayleyDicksonZeroDivisorCap.SS, (x * x) * y = x * (x * y)) ∧
    ∃ x y : CayleyDicksonZeroDivisorCap.SS, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0 :=
  ⟨CayleyDicksonZeroDivisorCap.octonion_has_no_zero_divisor,
   CayleyDicksonZeroDivisorCap.sedenions_lose_the_floor.2,
   CayleyDicksonZeroDivisorCap.sedenion_not_division_algebra⟩

/-! ## §5 — the fibration dimensions, generated from the same depth

The Hopf construction on a dimension-`n` division-algebra multiplication gives
`S^{2n−1} → S^n` with fiber `S^{n−1}`. At depth `k` (where `n = 2^k`) that is

  > `S^{2^{k+1}−1} → S^{2^k}`,  fiber `S^{2^k−1}`

so `η : S³ → S²`, `ν : S⁷ → S⁴`, `σ : S¹⁵ → S⁸`, with fibers `S¹`, `S³`, `S⁷`.

**Why these are theorems and not a docstring table (2026-08-21).** These three
maps were carried as prose in several modules, and in
`RET.Foundations.GroundedRoutes.P4.RoleTrinaryMatrix` they were carried
*wrongly* — every fibration shifted one rung down, so each class was labelled
with its predecessor's map. Docstrings are not kernel-checked, so nothing
caught it. Generated from the doubling depth here, the dimensions are checked,
and the shift that produced the error is exactly the failure
`hopfStem_eq_source_sub_target` rules out. -/

/-- The **source-sphere dimension** of the Hopf map at depth `k`: `2^{k+1} − 1`
(`S³, S⁷, S¹⁵` at `k = 1, 2, 3`). -/
def hopfSource (k : ℕ) : ℕ := 2 ^ (k + 1) - 1

/-- The **target-sphere dimension** at depth `k`: `2^k` (`S², S⁴, S⁸`). -/
def hopfTarget (k : ℕ) : ℕ := 2 ^ k

/-- The **fiber-sphere dimension** at depth `k`: `2^k − 1` (`S¹, S³, S⁷`). -/
def hopfFiber (k : ℕ) : ℕ := 2 ^ k - 1

/-- **REAL — the target sphere's dimension IS the doubling dimension.** -/
theorem hopfTarget_eq_doublingDim (k : ℕ) : hopfTarget k = doublingDim k := rfl

/-- **REAL — the fiber's dimension IS the stem degree.** Both are `2^k − 1`:
the Hopf class's stem and its fiber sphere are one number, not two. -/
theorem hopfFiber_eq_hopfStem (k : ℕ) : hopfFiber k = hopfStem k := rfl

/-- **REAL — the stem is the source minus the target**, at every depth. This is
the relation an off-by-one-rung shift violates: labelling depth `k` with depth
`k−1`'s map would give `source − target = 2^{k−1} − 1 ≠ hopfStem k`. -/
theorem hopfStem_eq_source_sub_target (k : ℕ) :
    hopfStem k = hopfSource k - hopfTarget k := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  unfold hopfStem hopfSource hopfTarget
  omega

/-- **REAL — the three fibrations, computed**: `η : S³ → S²`, `ν : S⁷ → S⁴`,
`σ : S¹⁵ → S⁸`, with fibers `S¹`, `S³`, `S⁷`. Generated from the doubling
depth, not tabulated. -/
theorem hopf_fibration_dims :
    (hopfSource 1 = 3 ∧ hopfTarget 1 = 2 ∧ hopfFiber 1 = 1) ∧
    (hopfSource 2 = 7 ∧ hopfTarget 2 = 4 ∧ hopfFiber 2 = 3) ∧
    (hopfSource 3 = 15 ∧ hopfTarget 3 = 8 ∧ hopfFiber 3 = 7) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> decide

/-- **REAL — the fibrations are pairwise distinct at every coordinate**, so no
two rungs can be confused: the source, target and fiber dimensions each
strictly increase along the cascade. An off-by-one-rung labelling of the three
maps is therefore detectable, which is what the shipped prose error was. -/
theorem hopf_fibrations_distinct :
    hopfSource 1 < hopfSource 2 ∧ hopfSource 2 < hopfSource 3 ∧
    hopfTarget 1 < hopfTarget 2 ∧ hopfTarget 2 < hopfTarget 3 ∧
    hopfFiber 1 < hopfFiber 2 ∧ hopfFiber 2 < hopfFiber 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **REAL (capstone) — the stems are generated from the doubling depth, capped at three rungs.**
`stem(k) = 2^k − 1` gives `{1,3,7}` at code-depths `1, 2, 3` (dims `{2,4,8}`); the next doubling is
not left alternative and has a zero divisor, the code-depth-3 associator being nonzero. -/
theorem hopf_stems_generated_from_doubling :
    (hopfStem 1 = 1 ∧ hopfStem 2 = 3 ∧ hopfStem 3 = 7) ∧
    (doublingDim 1 = 2 ∧ doublingDim 2 = 4 ∧ doublingDim 3 = 8) ∧
    ((¬ ∀ x y : CayleyDicksonZeroDivisorCap.SS, (x * x) * y = x * (x * y)) ∧
      ∃ x y : CayleyDicksonZeroDivisorCap.SS, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) :=
  ⟨hopfStems_1_3_7, doublingDims_2_4_8, cascade_capped_at_depth_three.2⟩

#print axioms hopfStems_1_3_7
#print axioms cascade_capped_at_depth_three
#print axioms hopf_stems_generated_from_doubling
#print axioms hopfStem_eq_source_sub_target
#print axioms hopf_fibration_dims
#print axioms hopf_fibrations_distinct

end RET.Convergence.HopfStemFromDoublingDepth
