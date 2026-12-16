/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheGaussianLevelsCoxeterElementTurnsByTwoPlusRootThree — over-extending the unit roots of a level's
  integral form by a hyperbolic plane: with one unit root (the level `ℤ`) the product of the three root
  reflections satisfies `(x + 1)(x² − 3x + 1)`, has determinant `−1` and spectral radius `(3 + √5)/2`;
  with the two unit roots `1, i` of `CD ℤ` the product of the five root reflections satisfies
  `(x − 1)(x + 1)(x² − 4x + 1)`, has determinant `−1` and spectral radius `2 + √3`; and the product of
  the three reflections of one unit root, its affine partner and the over-extending root inside the
  second group has spectral radius `(3 + √5)/2 < 2 + √3`

## §1 — reflections

For a vector `r` and a covector `u` with `u ⬝ᵥ r = 2`, `refl r u := 1 − r uᵀ` has determinant `−1`
(`det_refl`, from `Matrix.det_one_add_replicateCol_mul_replicateRow`). With `u = G r` for a Gram matrix
`G` and `rᵀ G r = 2` it is the reflection `v ↦ v − (rᵀ G v) r` in the root `r`.

## §2 — the one-root lattice

`gram1 = diag(2) ⊕ [[0,−1],[−1,0]]` on `ℤ³`. Roots `α = e₀`, `β = e₂ − e₀` (affine), `γ = e₁ − e₂`
(over-extending), of norm `2`, with `(α,β) = −2`, `(β,γ) = −1`, `(α,γ) = 0` (`gram1_roots`). Each
reflection preserves `gram1` and squares to `1` (`refl1_preserve`). Their product `w1` satisfies
`w1³ − 2 w1² − 2 w1 + 1 = 0` (`w1_poly`), has determinant `−1` (`w1_det`), has the eigenvector
`((√5−1)/2, (3−√5)/2, 1)` at `(3 + √5)/2` (`w1_eigen`), and every complex eigenvalue of `w1` has norm at
most `(3 + √5)/2` (`w1_spectral_bound`).

## §3 — the Gaussian lattice

`gram2 = diag(2,2) ⊕ [[0,−1],[−1,0]]` on `ℤ⁴`: the two unit roots `1, i` of `CD ℤ`
(`TheComplexLevelsUnitsAreTheFourGaussianUnits`) at norm `2`, plus the hyperbolic plane. Roots
`α₁ = e₀`, `α₂ = e₁`, `β₁ = e₃ − e₀`, `β₂ = e₃ − e₁`, `γ = e₂ − e₃`, of norm `2`, with `(αᵢ,βᵢ) = −2`,
`(βᵢ,γ) = −1` and all other pairings `0` (`gram2_roots`). Each reflection preserves `gram2` and squares to
`1` (`refl2_preserve`). The product `w2` satisfies `w2⁴ − 4 w2³ + 4 w2 − 1 = 0` (`w2_poly`), has
determinant `−1` (`w2_det`), has the eigenvector `(√3−1, √3−1, 4−2√3, 2)` at `2 + √3` (`w2_eigen`), and
every complex eigenvalue lies in `{1, −1, 2 + √3, 2 − √3}` and has norm at most `2 + √3`
(`w2_eigenvalues`, `w2_spectral_bound`).

## §4 — a shorter element

`u2 := s_{α₁} s_{β₁} s_γ` satisfies `u2⁴ − 3 u2³ + 3 u2 − 1 = 0` (`u2_poly`), has the eigenvector
`((√5−1)/2, 0, (3−√5)/2, 1)` at `(3 + √5)/2` (`u2_eigen`), every complex eigenvalue has norm at most
`(3 + √5)/2` (`u2_spectral_bound`), and `(3 + √5)/2 < 2 + √3` (`goldenSq_lt_two_add_sqrt_three`).

0-sorry, standard trio, no `native_decide`.
-/

import Mathlib

namespace RET.Convergence.TheGaussianLevelsCoxeterElementTurnsByTwoPlusRootThree

open Matrix

/-! ## §1 — reflections -/

/-- The map `1 − r uᵀ`. -/
def refl {n : ℕ} (r u : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  1 - replicateCol (Fin 1) r * replicateRow (Fin 1) u

/-- **F — with `u ⬝ᵥ r = 2`, `1 − r uᵀ` has determinant `−1`.** -/
theorem det_refl {n : ℕ} (r u : Fin n → ℤ) (h : u ⬝ᵥ r = 2) : (refl r u).det = -1 := by
  have hneg : refl r u = 1 + replicateCol (Fin 1) (-r) * replicateRow (Fin 1) u := by
    unfold refl
    have : replicateCol (Fin 1) (-r) = -replicateCol (Fin 1) r := by
      ext i j; simp [replicateCol]
    rw [this, Matrix.neg_mul, sub_eq_add_neg]
  rw [hneg]
  have key := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) (-r) u
  rw [dotProduct_neg, h] at key
  exact key.trans (by norm_num)

/-! ### eigenvalue helpers -/

theorem pow_mulVec_of_eigen {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (μ : ℂ)
    (h : W *ᵥ v = μ • v) : ∀ k : ℕ, (W ^ k) *ᵥ v = μ ^ k • v
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, pow_mulVec_of_eigen W v μ h k,
        smul_smul, pow_succ, mul_comm]

/-- The complex roots of `μ² − t μ + 1` for real `t ≥ 2`. -/
theorem quad_roots (t : ℝ) (ht : 2 ≤ t) (μ : ℂ) (h : μ ^ 2 - (t : ℂ) * μ + 1 = 0) :
    μ = (((t + Real.sqrt (t ^ 2 - 4)) / 2 : ℝ) : ℂ) ∨ μ = (((t - Real.sqrt (t ^ 2 - 4)) / 2 : ℝ) : ℂ) := by
  have hd : 0 ≤ t ^ 2 - 4 := by nlinarith
  have hs : ((Real.sqrt (t ^ 2 - 4) : ℝ) : ℂ) ^ 2 = (t : ℂ) ^ 2 - 4 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hd]; push_cast; ring
  have hsq : (2 * μ - t) ^ 2 = ((Real.sqrt (t ^ 2 - 4) : ℝ) : ℂ) ^ 2 := by
    rw [hs]; linear_combination 4 * h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
  · left; push_cast; linear_combination h1 / 2
  · right; push_cast; linear_combination h1 / 2

theorem quad_root_norm_le (t : ℝ) (ht : 2 ≤ t) (μ : ℂ) (h : μ ^ 2 - (t : ℂ) * μ + 1 = 0) :
    ‖μ‖ ≤ (t + Real.sqrt (t ^ 2 - 4)) / 2 := by
  have hd : 0 ≤ t ^ 2 - 4 := by nlinarith
  have hs0 := Real.sqrt_nonneg (t ^ 2 - 4)
  have hst : Real.sqrt (t ^ 2 - 4) ≤ t := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  rcases quad_roots t ht μ h with rfl | rfl
  · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith

/-- The map of an integer matrix to `ℂ`. -/
def toC {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℂ :=
  (Int.castRingHom ℂ).mapMatrix W

theorem toC_pow {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) : toC (W ^ k) = toC W ^ k := by
  unfold toC; rw [map_pow]

theorem toC_one {n : ℕ} : toC (1 : Matrix (Fin n) (Fin n) ℤ) = 1 := by unfold toC; rw [map_one]

theorem toC_zsmul {n : ℕ} (a : ℤ) (W : Matrix (Fin n) (Fin n) ℤ) : toC (a • W) = (a : ℂ) • toC W := by
  unfold toC; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul,
    eq_intCast]

theorem toC_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) : toC (A - B) = toC A - toC B := by
  unfold toC; rw [map_sub]

theorem toC_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) : toC (A + B) = toC A + toC B := by
  unfold toC; rw [map_add]

theorem toC_zero {n : ℕ} : toC (0 : Matrix (Fin n) (Fin n) ℤ) = 0 := by unfold toC; rw [map_zero]

/-! ## §2 — the one-root lattice -/

def gram1 : Matrix (Fin 3) (Fin 3) ℤ := !![2, 0, 0; 0, 0, -1; 0, -1, 0]

def a1 : Fin 3 → ℤ := ![1, 0, 0]
def b1 : Fin 3 → ℤ := ![-1, 0, 1]
def c1 : Fin 3 → ℤ := ![0, 1, -1]

/-- **F — the three roots have norm `2`; `α, β` pair to `−2`, `β, γ` to `−1`, `α, γ` to `0`.** -/
theorem gram1_roots :
    a1 ⬝ᵥ (gram1 *ᵥ a1) = 2 ∧ b1 ⬝ᵥ (gram1 *ᵥ b1) = 2 ∧ c1 ⬝ᵥ (gram1 *ᵥ c1) = 2 ∧
    a1 ⬝ᵥ (gram1 *ᵥ b1) = -2 ∧ b1 ⬝ᵥ (gram1 *ᵥ c1) = -1 ∧ a1 ⬝ᵥ (gram1 *ᵥ c1) = 0 := by
  decide +kernel

def sA1 : Matrix (Fin 3) (Fin 3) ℤ := refl a1 (gram1 *ᵥ a1)
def sB1 : Matrix (Fin 3) (Fin 3) ℤ := refl b1 (gram1 *ᵥ b1)
def sC1 : Matrix (Fin 3) (Fin 3) ℤ := refl c1 (gram1 *ᵥ c1)

/-- **F — each reflection preserves `gram1` and is an involution.** -/
theorem refl1_preserve :
    sA1ᵀ * gram1 * sA1 = gram1 ∧ sB1ᵀ * gram1 * sB1 = gram1 ∧ sC1ᵀ * gram1 * sC1 = gram1 ∧
    sA1 * sA1 = 1 ∧ sB1 * sB1 = 1 ∧ sC1 * sC1 = 1 := by
  decide +kernel

/-- The product of the three reflections. -/
def w1 : Matrix (Fin 3) (Fin 3) ℤ := sA1 * sB1 * sC1

theorem w1_eq : w1 = !![1, 0, 1; 0, 0, 1; 2, 1, 1] := by decide +kernel

/-- **F — `w1³ − 2 w1² − 2 w1 + 1 = 0`**, i.e. `(x + 1)(x² − 3x + 1)` annihilates `w1`. -/
theorem w1_poly : w1 ^ 3 - (2 : ℤ) • w1 ^ 2 - (2 : ℤ) • w1 + 1 = 0 := by decide +kernel

/-- **F — `det w1 = −1`.** -/
theorem w1_det : w1.det = -1 := by
  unfold w1 sA1 sB1 sC1
  rw [det_mul, det_mul, det_refl _ _ (by decide +kernel), det_refl _ _ (by decide +kernel),
    det_refl _ _ (by decide +kernel)]
  norm_num

/-- `(3 + √5)/2`. -/
noncomputable def goldenSq : ℝ := (3 + Real.sqrt 5) / 2

theorem goldenSq_eq : goldenSq = (3 + Real.sqrt (3 ^ 2 - 4)) / 2 := by
  unfold goldenSq; norm_num

/-- **F — `w1` has the eigenvector `((√5−1)/2, (3−√5)/2, 1)` at `(3 + √5)/2`.** -/
theorem w1_eigen :
    (w1.map (Int.cast : ℤ → ℝ)) *ᵥ ![(Real.sqrt 5 - 1) / 2, (3 - Real.sqrt 5) / 2, 1] =
      goldenSq • ![(Real.sqrt 5 - 1) / 2, (3 - Real.sqrt 5) / 2, 1] := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [w1_eq]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, goldenSq] <;> ring_nf <;>
    simp only [h5] <;> ring_nf

/-- **F — every complex eigenvalue of `w1` has norm at most `(3 + √5)/2`.** -/
theorem w1_spectral_bound (μ : ℂ) (v : Fin 3 → ℂ) (hv : v ≠ 0) (h : toC w1 *ᵥ v = μ • v) :
    ‖μ‖ ≤ goldenSq := by
  have hp := congrArg toC w1_poly
  rw [toC_add, toC_sub, toC_sub, toC_zsmul, toC_zsmul, toC_pow, toC_pow, toC_one, toC_zero] at hp
  push_cast at hp
  have hv' : (μ ^ 3 - (2 : ℂ) * μ ^ 2 - 2 * μ + 1) • v = 0 := by
    have k := congrArg (fun M => M *ᵥ v) hp
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.zero_mulVec, pow_mulVec_of_eigen _ v μ h 3, pow_mulVec_of_eigen _ v μ h 2, h] at k
    rw [← k]; module
  have hs : μ ^ 3 - (2 : ℂ) * μ ^ 2 - 2 * μ + 1 = 0 := by
    rcases smul_eq_zero.mp hv' with h0 | h0
    · exact h0
    · exact absurd h0 hv
  have hfac : (μ + 1) * (μ ^ 2 - ((3 : ℝ) : ℂ) * μ + 1) = 0 := by
    push_cast; linear_combination hs
  rcases mul_eq_zero.mp hfac with h1 | h1
  · have : μ = -1 := by linear_combination h1
    rw [this, norm_neg, norm_one]
    unfold goldenSq
    have := Real.sqrt_nonneg 5
    linarith [Real.one_lt_sqrt_two]
  · rw [goldenSq_eq]; exact quad_root_norm_le 3 (by norm_num) μ h1

/-! ## §3 — the Gaussian lattice -/

def gram2 : Matrix (Fin 4) (Fin 4) ℤ := !![2, 0, 0, 0; 0, 2, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0]

def a21 : Fin 4 → ℤ := ![1, 0, 0, 0]
def a22 : Fin 4 → ℤ := ![0, 1, 0, 0]
def b21 : Fin 4 → ℤ := ![-1, 0, 0, 1]
def b22 : Fin 4 → ℤ := ![0, -1, 0, 1]
def c2 : Fin 4 → ℤ := ![0, 0, 1, -1]

/-- **F — the five roots have norm `2`; each unit root pairs to `−2` with its affine partner, each
affine root pairs to `−1` with `γ`, and every other pairing is `0`.** -/
theorem gram2_roots :
    a21 ⬝ᵥ (gram2 *ᵥ a21) = 2 ∧ a22 ⬝ᵥ (gram2 *ᵥ a22) = 2 ∧ b21 ⬝ᵥ (gram2 *ᵥ b21) = 2 ∧
    b22 ⬝ᵥ (gram2 *ᵥ b22) = 2 ∧ c2 ⬝ᵥ (gram2 *ᵥ c2) = 2 ∧
    a21 ⬝ᵥ (gram2 *ᵥ b21) = -2 ∧ a22 ⬝ᵥ (gram2 *ᵥ b22) = -2 ∧
    b21 ⬝ᵥ (gram2 *ᵥ c2) = -1 ∧ b22 ⬝ᵥ (gram2 *ᵥ c2) = -1 ∧
    a21 ⬝ᵥ (gram2 *ᵥ a22) = 0 ∧ a21 ⬝ᵥ (gram2 *ᵥ b22) = 0 ∧ a21 ⬝ᵥ (gram2 *ᵥ c2) = 0 ∧
    a22 ⬝ᵥ (gram2 *ᵥ b21) = 0 ∧ a22 ⬝ᵥ (gram2 *ᵥ c2) = 0 ∧ b21 ⬝ᵥ (gram2 *ᵥ b22) = 0 := by
  decide +kernel

def sA21 : Matrix (Fin 4) (Fin 4) ℤ := refl a21 (gram2 *ᵥ a21)
def sA22 : Matrix (Fin 4) (Fin 4) ℤ := refl a22 (gram2 *ᵥ a22)
def sB21 : Matrix (Fin 4) (Fin 4) ℤ := refl b21 (gram2 *ᵥ b21)
def sB22 : Matrix (Fin 4) (Fin 4) ℤ := refl b22 (gram2 *ᵥ b22)
def sC2 : Matrix (Fin 4) (Fin 4) ℤ := refl c2 (gram2 *ᵥ c2)

/-- **F — each reflection preserves `gram2` and is an involution.** -/
theorem refl2_preserve :
    sA21ᵀ * gram2 * sA21 = gram2 ∧ sA22ᵀ * gram2 * sA22 = gram2 ∧ sB21ᵀ * gram2 * sB21 = gram2 ∧
    sB22ᵀ * gram2 * sB22 = gram2 ∧ sC2ᵀ * gram2 * sC2 = gram2 ∧
    sA21 * sA21 = 1 ∧ sA22 * sA22 = 1 ∧ sB21 * sB21 = 1 ∧ sB22 * sB22 = 1 ∧ sC2 * sC2 = 1 := by
  decide +kernel

/-- The product of the five reflections. -/
def w2 : Matrix (Fin 4) (Fin 4) ℤ := sA21 * sA22 * sB21 * sB22 * sC2

theorem w2_eq : w2 = !![1, 0, 0, 1; 0, 1, 0, 1; 0, 0, 0, 1; 2, 2, 1, 2] := by decide +kernel

/-- **F — `w2⁴ − 4 w2³ + 4 w2 − 1 = 0`**, i.e. `(x − 1)(x + 1)(x² − 4x + 1)` annihilates `w2`. -/
theorem w2_poly : w2 ^ 4 - (4 : ℤ) • w2 ^ 3 + (4 : ℤ) • w2 - 1 = 0 := by decide +kernel

/-- **F — `det w2 = −1`.** -/
theorem w2_det : w2.det = -1 := by
  unfold w2 sA21 sA22 sB21 sB22 sC2
  rw [det_mul, det_mul, det_mul, det_mul, det_refl _ _ (by decide +kernel),
    det_refl _ _ (by decide +kernel), det_refl _ _ (by decide +kernel),
    det_refl _ _ (by decide +kernel), det_refl _ _ (by decide +kernel)]
  norm_num

/-- **F — `w2` has the eigenvector `(√3−1, √3−1, 4−2√3, 2)` at `2 + √3`.** -/
theorem w2_eigen :
    (w2.map (Int.cast : ℤ → ℝ)) *ᵥ ![Real.sqrt 3 - 1, Real.sqrt 3 - 1, 4 - 2 * Real.sqrt 3, 2] =
      (2 + Real.sqrt 3) • ![Real.sqrt 3 - 1, Real.sqrt 3 - 1, 4 - 2 * Real.sqrt 3, 2] := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [w2_eq]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring_nf <;>
    simp only [h3] <;> ring_nf

theorem two_add_sqrt_three_eq : (4 + Real.sqrt (4 ^ 2 - 4)) / 2 = 2 + Real.sqrt 3 := by
  have h : Real.sqrt (4 ^ 2 - 4) = 2 * Real.sqrt 3 := by
    rw [show (4 : ℝ) ^ 2 - 4 = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h]; ring

theorem two_sub_sqrt_three_eq : (4 - Real.sqrt (4 ^ 2 - 4)) / 2 = 2 - Real.sqrt 3 := by
  have h : Real.sqrt (4 ^ 2 - 4) = 2 * Real.sqrt 3 := by
    rw [show (4 : ℝ) ^ 2 - 4 = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h]; ring

theorem w2_char {μ : ℂ} {v : Fin 4 → ℂ} (hv : v ≠ 0) (h : toC w2 *ᵥ v = μ • v) :
    (μ - 1) * (μ + 1) * (μ ^ 2 - ((4 : ℝ) : ℂ) * μ + 1) = 0 := by
  have hp := congrArg toC w2_poly
  rw [toC_sub, toC_add, toC_sub, toC_zsmul, toC_zsmul, toC_pow, toC_pow, toC_one, toC_zero] at hp
  push_cast at hp
  have hv' : (μ ^ 4 - (4 : ℂ) * μ ^ 3 + 4 * μ - 1) • v = 0 := by
    have k := congrArg (fun M => M *ᵥ v) hp
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.zero_mulVec, pow_mulVec_of_eigen _ v μ h 4, pow_mulVec_of_eigen _ v μ h 3, h] at k
    rw [← k]; module
  have hs : μ ^ 4 - (4 : ℂ) * μ ^ 3 + 4 * μ - 1 = 0 := by
    rcases smul_eq_zero.mp hv' with h0 | h0
    · exact h0
    · exact absurd h0 hv
  push_cast; linear_combination hs

/-- **F — every complex eigenvalue of `w2` is one of `1, −1, 2 + √3, 2 − √3`.** -/
theorem w2_eigenvalues (μ : ℂ) (v : Fin 4 → ℂ) (hv : v ≠ 0) (h : toC w2 *ᵥ v = μ • v) :
    μ = 1 ∨ μ = -1 ∨ μ = ((2 + Real.sqrt 3 : ℝ) : ℂ) ∨ μ = ((2 - Real.sqrt 3 : ℝ) : ℂ) := by
  rcases mul_eq_zero.mp (w2_char hv h) with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · left; linear_combination h1
    · right; left; linear_combination h2
  · right; right
    rcases quad_roots 4 (by norm_num) μ h3 with h4 | h4
    · left; rw [h4, two_add_sqrt_three_eq]
    · right; rw [h4, two_sub_sqrt_three_eq]

/-- **F — every complex eigenvalue of `w2` has norm at most `2 + √3`.** -/
theorem w2_spectral_bound (μ : ℂ) (v : Fin 4 → ℂ) (hv : v ≠ 0) (h : toC w2 *ᵥ v = μ • v) :
    ‖μ‖ ≤ 2 + Real.sqrt 3 := by
  have hs := Real.sqrt_nonneg 3
  rcases mul_eq_zero.mp (w2_char hv h) with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · have : μ = 1 := by linear_combination h1
      rw [this, norm_one]; linarith
    · have : μ = -1 := by linear_combination h2
      rw [this, norm_neg, norm_one]; linarith
  · rw [← two_add_sqrt_three_eq]; exact quad_root_norm_le 4 (by norm_num) μ h3

/-! ## §4 — a shorter element -/

/-- The product of the reflections in `α₁`, `β₁`, `γ`. -/
def u2 : Matrix (Fin 4) (Fin 4) ℤ := sA21 * sB21 * sC2

theorem u2_eq : u2 = !![1, 0, 0, 1; 0, 1, 0, 0; 0, 0, 0, 1; 2, 0, 1, 1] := by decide +kernel

/-- **F — `u2⁴ − 3 u2³ + 3 u2 − 1 = 0`**, i.e. `(x − 1)(x + 1)(x² − 3x + 1)` annihilates `u2`. -/
theorem u2_poly : u2 ^ 4 - (3 : ℤ) • u2 ^ 3 + (3 : ℤ) • u2 - 1 = 0 := by decide +kernel

/-- **F — `u2` has the eigenvector `((√5−1)/2, 0, (3−√5)/2, 1)` at `(3 + √5)/2`.** -/
theorem u2_eigen :
    (u2.map (Int.cast : ℤ → ℝ)) *ᵥ ![(Real.sqrt 5 - 1) / 2, 0, (3 - Real.sqrt 5) / 2, 1] =
      goldenSq • ![(Real.sqrt 5 - 1) / 2, 0, (3 - Real.sqrt 5) / 2, 1] := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [u2_eq]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, goldenSq] <;> ring_nf <;>
    simp only [h5] <;> ring_nf

/-- **F — every complex eigenvalue of `u2` has norm at most `(3 + √5)/2`.** -/
theorem u2_spectral_bound (μ : ℂ) (v : Fin 4 → ℂ) (hv : v ≠ 0) (h : toC u2 *ᵥ v = μ • v) :
    ‖μ‖ ≤ goldenSq := by
  have hp := congrArg toC u2_poly
  rw [toC_sub, toC_add, toC_sub, toC_zsmul, toC_zsmul, toC_pow, toC_pow, toC_one, toC_zero] at hp
  push_cast at hp
  have hv' : (μ ^ 4 - (3 : ℂ) * μ ^ 3 + 3 * μ - 1) • v = 0 := by
    have k := congrArg (fun M => M *ᵥ v) hp
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.zero_mulVec, pow_mulVec_of_eigen _ v μ h 4, pow_mulVec_of_eigen _ v μ h 3, h] at k
    rw [← k]; module
  have hs : μ ^ 4 - (3 : ℂ) * μ ^ 3 + 3 * μ - 1 = 0 := by
    rcases smul_eq_zero.mp hv' with h0 | h0
    · exact h0
    · exact absurd h0 hv
  have hfac : (μ - 1) * (μ + 1) * (μ ^ 2 - ((3 : ℝ) : ℂ) * μ + 1) = 0 := by
    push_cast; linear_combination hs
  have hg : 1 ≤ goldenSq := by unfold goldenSq; have := Real.sqrt_nonneg 5; linarith
  rcases mul_eq_zero.mp hfac with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · have : μ = 1 := by linear_combination h1
      rw [this, norm_one]; exact hg
    · have : μ = -1 := by linear_combination h2
      rw [this, norm_neg, norm_one]; exact hg
  · rw [goldenSq_eq]; exact quad_root_norm_le 3 (by norm_num) μ h3

/-- **F — `(3 + √5)/2 < 2 + √3`.** -/
theorem goldenSq_lt_two_add_sqrt_three : goldenSq < 2 + Real.sqrt 3 := by
  unfold goldenSq
  have h5 : Real.sqrt 5 < 2.2361 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3 : 1.732 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-! ## §5 — capstone -/

/-- **F (capstone) — the Gaussian level's Coxeter element turns by `2 + √3`.**
(i) One unit root over-extended: the three reflections preserve the form, their product is annihilated
by `(x + 1)(x² − 3x + 1)`, has determinant `−1`, has an eigenvector at `(3 + √5)/2`, and every complex
eigenvalue has norm at most `(3 + √5)/2`.
(ii) The two Gaussian unit roots over-extended: the five reflections preserve the form, their product is
annihilated by `(x − 1)(x + 1)(x² − 4x + 1)`, has determinant `−1`, has an eigenvector at `2 + √3`, and
every complex eigenvalue lies in `{1, −1, 2 + √3, 2 − √3}`.
(iii) The product of the reflections in `α₁, β₁, γ` has an eigenvector at `(3 + √5)/2`, every complex
eigenvalue of norm at most `(3 + √5)/2`, and `(3 + √5)/2 < 2 + √3`. -/
theorem the_gaussian_levels_coxeter_element_turns_by_two_plus_root_three :
    (w1 ^ 3 - (2 : ℤ) • w1 ^ 2 - (2 : ℤ) • w1 + 1 = 0 ∧ w1.det = -1 ∧
      (w1.map (Int.cast : ℤ → ℝ)) *ᵥ ![(Real.sqrt 5 - 1) / 2, (3 - Real.sqrt 5) / 2, 1] =
        goldenSq • ![(Real.sqrt 5 - 1) / 2, (3 - Real.sqrt 5) / 2, 1] ∧
      ∀ (μ : ℂ) (v : Fin 3 → ℂ), v ≠ 0 → toC w1 *ᵥ v = μ • v → ‖μ‖ ≤ goldenSq) ∧
    (w2 ^ 4 - (4 : ℤ) • w2 ^ 3 + (4 : ℤ) • w2 - 1 = 0 ∧ w2.det = -1 ∧
      (w2.map (Int.cast : ℤ → ℝ)) *ᵥ ![Real.sqrt 3 - 1, Real.sqrt 3 - 1, 4 - 2 * Real.sqrt 3, 2] =
        (2 + Real.sqrt 3) • ![Real.sqrt 3 - 1, Real.sqrt 3 - 1, 4 - 2 * Real.sqrt 3, 2] ∧
      ∀ (μ : ℂ) (v : Fin 4 → ℂ), v ≠ 0 → toC w2 *ᵥ v = μ • v →
        (μ = 1 ∨ μ = -1 ∨ μ = ((2 + Real.sqrt 3 : ℝ) : ℂ) ∨ μ = ((2 - Real.sqrt 3 : ℝ) : ℂ)) ∧
        ‖μ‖ ≤ 2 + Real.sqrt 3) ∧
    ((u2.map (Int.cast : ℤ → ℝ)) *ᵥ ![(Real.sqrt 5 - 1) / 2, 0, (3 - Real.sqrt 5) / 2, 1] =
        goldenSq • ![(Real.sqrt 5 - 1) / 2, 0, (3 - Real.sqrt 5) / 2, 1] ∧
      (∀ (μ : ℂ) (v : Fin 4 → ℂ), v ≠ 0 → toC u2 *ᵥ v = μ • v → ‖μ‖ ≤ goldenSq) ∧
      goldenSq < 2 + Real.sqrt 3) :=
  ⟨⟨w1_poly, w1_det, w1_eigen, w1_spectral_bound⟩,
   ⟨w2_poly, w2_det, w2_eigen,
    fun μ v hv h => ⟨w2_eigenvalues μ v hv h, w2_spectral_bound μ v hv h⟩⟩,
   ⟨u2_eigen, u2_spectral_bound, goldenSq_lt_two_add_sqrt_three⟩⟩

#print axioms det_refl
#print axioms gram1_roots
#print axioms refl1_preserve
#print axioms w1_poly
#print axioms w1_det
#print axioms w1_eigen
#print axioms w1_spectral_bound
#print axioms gram2_roots
#print axioms refl2_preserve
#print axioms w2_poly
#print axioms w2_det
#print axioms w2_eigen
#print axioms w2_eigenvalues
#print axioms w2_spectral_bound
#print axioms u2_poly
#print axioms u2_eigen
#print axioms u2_spectral_bound
#print axioms goldenSq_lt_two_add_sqrt_three
#print axioms the_gaussian_levels_coxeter_element_turns_by_two_plus_root_three

end RET.Convergence.TheGaussianLevelsCoxeterElementTurnsByTwoPlusRootThree
