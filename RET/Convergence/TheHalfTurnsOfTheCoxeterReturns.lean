/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheHalfTurnsOfTheCoxeterReturns — `det (w + 1)` is `0` for the base element `w1`, the Gaussian element
  `w2` and the Hurwitz element `wD`, and `1` for the Eisenstein element `wE` and the `T(2,3,7)` element
  `coxE10`; over any integral domain of characteristic zero the `−1` eigenvectors of `w1` and `w2` are
  exactly the multiples of one integer vector (`(1, 2, −2)` of form value `10`, `(1, 1, 2, −2)` of form
  value `12`), those of `wD` are exactly the combinations of the two independent integer vectors `−1 + i`,
  `−1 + j` of `ℤ⁴ ⊕ U`, with Gram matrix `[[4,2],[2,4]]`, twice the `A₂` Cartan matrix in the basis
  `−1 + i`, `1 − j`, and positive definite; and `wE`, `coxE10` have no `−1` eigenvector

## §1 — kernel certificates

`castR R A` is an integer matrix read in a ring `R`. If `(w + 1) V = 0`, `C V = 1` and
`N (1 − V C) = M (w + 1)` for integer matrices and `N ≠ 0`, then over every integral domain `R` of
characteristic zero `w x = −x` holds exactly when `x = V y` for some `y`, and `y ↦ V y` is injective
(`eigen_neg_one_iff`, `injective_of_left_inverse`): the `−1` eigenspace has dimension the number of
columns of `V`. If `M (w + 1) = 1` the only `−1` eigenvector over any commutative ring is `0`
(`eigen_neg_one_trivial`).

## §2 — the determinants

`det (w1 + 1) = det (w2 + 1) = det (wD + 1) = 0` (each from an integer vector killed by `w + 1`);
`det (wE + 1) = 1` (cofactor expansion); `det (coxE10 + 1) = 1`: after cycling the ten indices by two,
`coxE10 + 1` is the product of a lower and an upper triangular integer matrix with unit diagonals
(`coxE10_lu`). In the Cartan coordinates of the diagrams: `det (coxA1 + 1) = det (coxD4 + 1) = 0` and
`det (coxA2 + 1) = 1`, the last from `wE · B = B · coxA2`.

## §3 — the `−1` eigenspaces

`w1`: the line of `(1, 2, −2)` (`w1_half_turn_line`), form value `10`. `w2`: the line of `(1, 1, 2, −2)`
(`w2_half_turn_line`), form value `12`. `wD`: the plane of `(0, −1, 1, 0, 0, 0)` and `(0, −1, 0, 1, 0, 0)`
(`wD_half_turn_plane`), which in the basis `ω², 1, i, j` of the Hurwitz order are `−1 + i` and `−1 + j`
(`plane_is_hurwitz`). `wE`, `coxE10`: `0` only (`wE_no_half_turn`, `coxE10_no_half_turn`).

## §4 — the form on the plane

The Gram matrix of the two plane vectors under `gramD` is `[[4,2],[2,4]]`, and in the basis `−1 + i`,
`1 − j` it is `2 · gramA2` (`plane_gram`); the same two vectors, read as root coordinates, are killed by
`coxD4 + 1` and have the same Gram matrix under `D4pp` (`plane_in_root_coordinates`); the form on the
plane is positive definite over `ℝ` (`plane_positive`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheCoxeterReturnIsThePassage

set_option linter.unusedVariables false

namespace RET.Convergence.TheHalfTurnsOfTheCoxeterReturns

open Matrix
open RET.Neuro.BinaryTetrahedralUnits (HQ)
open RET.Convergence.TheGaussianLevelsCoxeterElementTurnsByTwoPlusRootThree (w1 gram1 w2 gram2)
open RET.Convergence.TheAspectsSliceIsTheEisensteinLattice
  (wE rootBasis rootBasis_det wE_conj_coxA2 gramA2)
open RET.Convergence.TheHurwitzUnitsAreTheAffineDFourRoots (wD gramD comb)
open RET.Convergence.TheOverExtensionPolynomialsAreTheirDiagramsCoxeterPolynomials
  (coxA1 coxA2 coxD4 coxE10)
open RET.Convergence.GPlusPlusCascadeDoubling (A1pp D4pp)
open RET.Convergence.TheCoxeterReturnIsThePassage (quad_pullback)

/-! ## §1 — kernel certificates -/

/-- An integer matrix read in a ring `R`. -/
def castR (R : Type*) [Ring R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin m) (Fin n) R :=
  A.map (Int.cast : ℤ → R)

theorem castR_mul (R : Type*) [Ring R] {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (B : Matrix (Fin n) (Fin p) ℤ) : castR R (A * B) = castR R A * castR R B := by
  have h := Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom R)
  simpa [castR] using h

theorem castR_add (R : Type*) [Ring R] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) :
    castR R (A + B) = castR R A + castR R B := by
  ext i j; simp [castR]

theorem castR_sub (R : Type*) [Ring R] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) :
    castR R (A - B) = castR R A - castR R B := by
  ext i j; simp [castR]

theorem castR_one (R : Type*) [Ring R] {n : ℕ} : castR R (1 : Matrix (Fin n) (Fin n) ℤ) = 1 := by
  ext i j; simp [castR, Matrix.one_apply]

theorem castR_zero (R : Type*) [Ring R] {m n : ℕ} :
    castR R (0 : Matrix (Fin m) (Fin n) ℤ) = 0 := by
  ext i j; simp [castR]

theorem castR_smul (R : Type*) [Ring R] {m n : ℕ} (N : ℤ) (A : Matrix (Fin m) (Fin n) ℤ) :
    castR R (N • A) = (N : R) • castR R A := by
  ext i j; simp [castR]

theorem castR_transpose (R : Type*) [Ring R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    castR R Aᵀ = (castR R A)ᵀ := rfl

/-- **F — a certificate `(w + 1) V = 0`, `N (1 − V C) = M (w + 1)`, `N ≠ 0` makes the `−1` eigenvectors
of `w`, over an integral domain of characteristic zero, exactly the vectors `V y`.** -/
theorem eigen_neg_one_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {n k : ℕ}
    (w : Matrix (Fin n) (Fin n) ℤ) (V : Matrix (Fin n) (Fin k) ℤ) (C : Matrix (Fin k) (Fin n) ℤ)
    (M : Matrix (Fin n) (Fin n) ℤ) (N : ℤ) (hN : N ≠ 0)
    (hWV : (w + 1) * V = 0) (hcert : N • (1 - V * C) = M * (w + 1)) (x : Fin n → R) :
    castR R w *ᵥ x = -x ↔ ∃ y : Fin k → R, x = castR R V *ᵥ y := by
  constructor
  · intro h
    have hx : castR R (w + 1) *ᵥ x = 0 := by
      rw [castR_add, castR_one, add_mulVec, one_mulVec, h, neg_add_cancel]
    have e := congrArg (fun A => castR R A *ᵥ x) hcert
    simp only at e
    rw [castR_mul, ← mulVec_mulVec, hx, mulVec_zero, castR_smul, smul_mulVec, castR_sub, castR_one,
      sub_mulVec, one_mulVec, castR_mul, ← mulVec_mulVec] at e
    refine ⟨castR R C *ᵥ x, ?_⟩
    rcases smul_eq_zero.mp e with h0 | h0
    · exact absurd h0 (Int.cast_ne_zero.mpr hN)
    · exact sub_eq_zero.mp h0
  · rintro ⟨y, rfl⟩
    have e := congrArg (fun A => castR R A *ᵥ y) hWV
    simp only [castR_mul, castR_add, castR_one, castR_zero, zero_mulVec] at e
    rw [← mulVec_mulVec, add_mulVec, one_mulVec] at e
    exact eq_neg_of_add_eq_zero_left e

/-- **F — with `C V = 1`, the map `y ↦ V y` is injective.** -/
theorem injective_of_left_inverse {R : Type*} [CommRing R] {n k : ℕ}
    (V : Matrix (Fin n) (Fin k) ℤ) (C : Matrix (Fin k) (Fin n) ℤ) (h : C * V = 1) :
    Function.Injective (fun y : Fin k → R => castR R V *ᵥ y) := by
  intro y z hyz
  have e := congrArg (fun v => castR R C *ᵥ v) hyz
  simp only [mulVec_mulVec, ← castR_mul, h, castR_one, one_mulVec] at e
  exact e

/-- **F — with `M (w + 1) = 1`, the only `−1` eigenvector over any commutative ring is `0`.** -/
theorem eigen_neg_one_trivial {R : Type*} [CommRing R] {n : ℕ}
    (w M : Matrix (Fin n) (Fin n) ℤ) (h : M * (w + 1) = 1) (x : Fin n → R) :
    castR R w *ᵥ x = -x ↔ x = 0 := by
  constructor
  · intro hx
    have e := congrArg (fun A => castR R A *ᵥ x) h
    simp only [castR_mul, castR_add, castR_one, one_mulVec] at e
    rw [← mulVec_mulVec, add_mulVec, one_mulVec, hx, neg_add_cancel, mulVec_zero] at e
    exact e.symm
  · rintro rfl; simp

/-! ## §2 — the determinants -/

/-- **F — `det (w1 + 1) = 0`.** -/
theorem w1_add_one_det : (w1 + 1).det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mp ⟨![1, 2, -2], by decide, by decide +kernel⟩

/-- **F — `det (w2 + 1) = 0`.** -/
theorem w2_add_one_det : (w2 + 1).det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mp ⟨![1, 1, 2, -2], by decide, by decide +kernel⟩

/-- **F — `det (wD + 1) = 0`.** -/
theorem wD_add_one_det : (wD + 1).det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mp ⟨![0, -1, 1, 0, 0, 0], by decide, by decide +kernel⟩

/-- **F — `det (wE + 1) = 1`.** -/
theorem wE_add_one_det : (wE + 1).det = 1 := by
  rw [RET.Convergence.TheAspectsSliceIsTheEisensteinLattice.wE_eq, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix]
  decide

/-- Cycling the ten indices by two. -/
def shiftTwo : Fin 10 ≃ Fin 10 := Equiv.addRight 2

def lowE10 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 1, 0, 0; 0, -1, 0, 0, 0, 0, 0, -1, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 1]

def upE10 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![1, -1, 0, 0, 0, 0, 0, 0, 1, 0; 0, 1, 0, 0, 0, 0, 0, 0, -1, 0; 0, 0, 1, 0, 0, 0, 0, -1, 1, 0;
     0, 0, 0, 1, 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 1, 0, 0, -1, 1, 0; 0, 0, 0, 0, 0, 1, 0, 0, -1, 0;
     0, 0, 0, 0, 0, 0, 1, -1, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1, -1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1, -1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- **F — after cycling the indices by two, `coxE10 + 1` is lower times upper triangular.** -/
theorem coxE10_lu : lowE10 * upE10 = (coxE10 + 1).submatrix shiftTwo shiftTwo := by
  decide +kernel

theorem lowE10_lower : lowE10.BlockTriangular OrderDual.toDual := by
  intro i j h; revert i j; decide +kernel

theorem upE10_upper : upE10.BlockTriangular id := by
  intro i j h; revert i j; decide +kernel

/-- **F — `det (coxE10 + 1) = 1`.** -/
theorem coxE10_add_one_det : (coxE10 + 1).det = 1 := by
  rw [← det_submatrix_equiv_self shiftTwo, ← coxE10_lu, det_mul,
    det_of_lowerTriangular _ lowE10_lower, det_of_upperTriangular upE10_upper]
  simp [Fin.prod_univ_succ, lowE10, upE10]

/-- **F — in Cartan coordinates: `det (coxA1 + 1) = 0`, `det (coxA2 + 1) = 1`,
`det (coxD4 + 1) = 0`.** -/
theorem cartan_add_one_dets :
    (coxA1 + 1).det = 0 ∧ (coxA2 + 1).det = 1 ∧ (coxD4 + 1).det = 0 := by
  refine ⟨Matrix.exists_mulVec_eq_zero_iff.mp ⟨![1, 0, 2], by decide, by decide +kernel⟩, ?_,
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨![0, -1, 1, 0, 0, 0], by decide, by decide +kernel⟩⟩
  have hc : (wE + 1) * rootBasis = rootBasis * (coxA2 + 1) := by
    rw [add_mul, mul_add, one_mul, mul_one, wE_conj_coxA2]
  have hd := congrArg Matrix.det hc
  rw [det_mul, det_mul, wE_add_one_det, rootBasis_det] at hd
  linarith

/-! ## §3 — the `−1` eigenspaces -/

/-- The line of `(1, 2, −2)`. -/
def lineB : Matrix (Fin 3) (Fin 1) ℤ := !![1; 2; -2]
def coordB : Matrix (Fin 1) (Fin 3) ℤ := !![1, 0, 0]
def certB : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 0; -1, 1, 0; 1, 0, 0]

/-- **F — the `−1` eigenvectors of `w1` are exactly the multiples of `(1, 2, −2)`.** -/
theorem w1_half_turn_line (R : Type*) [CommRing R] [IsDomain R] [CharZero R] :
    (∀ x : Fin 3 → R, castR R w1 *ᵥ x = -x ↔ ∃ y : Fin 1 → R, x = castR R lineB *ᵥ y) ∧
    Function.Injective (fun y : Fin 1 → R => castR R lineB *ᵥ y) :=
  ⟨eigen_neg_one_iff w1 lineB coordB certB 1 one_ne_zero (by decide +kernel) (by decide +kernel),
   injective_of_left_inverse lineB coordB (by decide)⟩

/-- The line of `(1, 1, 2, −2)`. -/
def lineG : Matrix (Fin 4) (Fin 1) ℤ := !![1; 1; 2; -2]
def coordG : Matrix (Fin 1) (Fin 4) ℤ := !![1, 0, 0, 0]
def certG : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 0; -1, 1, 0, 0; -2, 0, 2, 0; 2, 0, 0, 0]

/-- **F — the `−1` eigenvectors of `w2` are exactly the multiples of `(1, 1, 2, −2)`.** -/
theorem w2_half_turn_line (R : Type*) [CommRing R] [IsDomain R] [CharZero R] :
    (∀ x : Fin 4 → R, castR R w2 *ᵥ x = -x ↔ ∃ y : Fin 1 → R, x = castR R lineG *ᵥ y) ∧
    Function.Injective (fun y : Fin 1 → R => castR R lineG *ᵥ y) :=
  ⟨eigen_neg_one_iff w2 lineG coordG certG 2 two_ne_zero (by decide +kernel) (by decide +kernel),
   injective_of_left_inverse lineG coordG (by decide)⟩

/-- The plane of `(0, −1, 1, 0, 0, 0)` and `(0, −1, 0, 1, 0, 0)`. -/
def planeD : Matrix (Fin 6) (Fin 2) ℤ := !![0, 0; -1, -1; 1, 0; 0, 1; 0, 0; 0, 0]
def coordD : Matrix (Fin 2) (Fin 6) ℤ := !![0, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 0]
def certD : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 1, 0, 0, -1, 1; -1, 3, 0, 0, -2, 2; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 1, 0; 0, -1, 0, 0, 0, 0]

/-- **F — the `−1` eigenvectors of `wD` are exactly the combinations of `(0, −1, 1, 0, 0, 0)` and
`(0, −1, 0, 1, 0, 0)`, and these two are independent.** -/
theorem wD_half_turn_plane (R : Type*) [CommRing R] [IsDomain R] [CharZero R] :
    (∀ x : Fin 6 → R, castR R wD *ᵥ x = -x ↔ ∃ y : Fin 2 → R, x = castR R planeD *ᵥ y) ∧
    Function.Injective (fun y : Fin 2 → R => castR R planeD *ᵥ y) :=
  ⟨eigen_neg_one_iff wD planeD coordD certD 1 one_ne_zero (by decide +kernel) (by decide +kernel),
   injective_of_left_inverse planeD coordD (by decide)⟩

/-- **F — in the basis `ω², 1, i, j` the two plane vectors are `−1 + i` and `−1 + j`.** -/
theorem plane_is_hurwitz :
    comb ![0, -1, 1, 0] = (⟨-2, 2, 0, 0⟩ : HQ) ∧ comb ![0, -1, 0, 1] = (⟨-2, 0, 2, 0⟩ : HQ) := by
  decide

def invE : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 0; -1, 1, -1, 1; -1, 2, 1, 0; 1, -2, 0, 0]

/-- **F — `wE` has no `−1` eigenvector over any commutative ring.** -/
theorem wE_no_half_turn (R : Type*) [CommRing R] (x : Fin 4 → R) :
    castR R wE *ᵥ x = -x ↔ x = 0 :=
  eigen_neg_one_trivial wE invE (by decide +kernel) x

def invE10 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![0, 1, 0, 0, 0, 0, 0, 0, 0, 0; -1, 1, 1, -1, 1, -1, 1, -1, 1, -1; 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 1, -1, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, -1, 1, -1, 1; 0, 1, 0, 0, -1, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, -1, 1; 0, 1, 0, 0, -1, 1, -1, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
     0, 1, 0, 0, -1, 1, -1, 1, -1, 1]

/-- **F — `coxE10` has no `−1` eigenvector over any commutative ring.** -/
theorem coxE10_no_half_turn (R : Type*) [CommRing R] (x : Fin 10 → R) :
    castR R coxE10 *ᵥ x = -x ↔ x = 0 :=
  eigen_neg_one_trivial coxE10 invE10 (by decide +kernel) x

/-! ## §4 — the forms on the lines and on the plane -/

/-- **F — the base line has form value `10` and the Gaussian line `12`.** -/
theorem line_forms :
    lineBᵀ * gram1 * lineB = !![10] ∧ lineGᵀ * gram2 * lineG = !![12] := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-- The plane in the basis `−1 + i`, `1 − j`. -/
def planeD' : Matrix (Fin 6) (Fin 2) ℤ := !![0, 0; -1, 1; 1, 0; 0, -1; 0, 0; 0, 0]

/-- **F — the Gram matrix of the plane under `gramD` is `[[4,2],[2,4]]`, and in the basis `−1 + i`,
`1 − j` it is `2 · gramA2`.** -/
theorem plane_gram :
    planeDᵀ * gramD * planeD = !![4, 2; 2, 4] ∧ planeD'ᵀ * gramD * planeD' = (2 : ℤ) • gramA2 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-- **F — read as root coordinates, the same two vectors are killed by `coxD4 + 1` and have Gram
matrix `[[4,2],[2,4]]` under `D4pp`.** -/
theorem plane_in_root_coordinates :
    (coxD4 + 1) * planeD = 0 ∧ planeDᵀ * D4pp * planeD = !![4, 2; 2, 4] := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-- **F — the form on the plane is positive definite over `ℝ`.** -/
theorem plane_positive (y : Fin 2 → ℝ) (hy : y ≠ 0) :
    0 < (castR ℝ planeD *ᵥ y) ⬝ᵥ (castR ℝ gramD *ᵥ (castR ℝ planeD *ᵥ y)) := by
  rw [quad_pullback, ← castR_transpose, ← castR_mul, ← castR_mul, plane_gram.1]
  have key : y ⬝ᵥ (castR ℝ !![4, 2; 2, 4] *ᵥ y) =
      2 * (y 0 + y 1) ^ 2 + 2 * y 0 ^ 2 + 2 * y 1 ^ 2 := by
    simp [castR, dotProduct, mulVec, Fin.sum_univ_two]; ring
  rw [key]
  by_contra h
  apply hy
  have h0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0 + y 1), sq_nonneg (y 0), sq_nonneg (y 1)]
  have h1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0 + y 1), sq_nonneg (y 0), sq_nonneg (y 1)]
  funext i; fin_cases i <;> simp [h0, h1]

/-! ## §5 — capstone -/

/-- **F (capstone) — the half-turns of the Coxeter returns.**
(i) `det (w + 1)` is `0` for `w1`, `w2`, `wD` and `1` for `wE`, `coxE10`; in Cartan coordinates `0` for
`coxA1`, `coxD4` and `1` for `coxA2`.
(ii) Over any integral domain of characteristic zero, the `−1` eigenvectors of `w1` are the multiples
of `(1, 2, −2)` and those of `w2` the multiples of `(1, 1, 2, −2)`; those of `wD` are the combinations of
two independent integer vectors, `−1 + i` and `−1 + j` in the basis `ω², 1, i, j`; `wE` and `coxE10`
have none but `0`.
(iii) The lines have form values `10` and `12`; the plane has Gram matrix `[[4,2],[2,4]]`, twice
`gramA2` in the basis `−1 + i`, `1 − j`, the same in root coordinates under `D4pp`, and is positive
definite. -/
theorem the_half_turns_of_the_coxeter_returns :
    ((w1 + 1).det = 0 ∧ (w2 + 1).det = 0 ∧ (wD + 1).det = 0 ∧ (wE + 1).det = 1 ∧
      (coxE10 + 1).det = 1) ∧
    ((coxA1 + 1).det = 0 ∧ (coxA2 + 1).det = 1 ∧ (coxD4 + 1).det = 0) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R],
      (∀ x : Fin 3 → R, castR R w1 *ᵥ x = -x ↔ ∃ y : Fin 1 → R, x = castR R lineB *ᵥ y) ∧
      (∀ x : Fin 4 → R, castR R w2 *ᵥ x = -x ↔ ∃ y : Fin 1 → R, x = castR R lineG *ᵥ y) ∧
      (∀ x : Fin 6 → R, castR R wD *ᵥ x = -x ↔ ∃ y : Fin 2 → R, x = castR R planeD *ᵥ y) ∧
      Function.Injective (fun y : Fin 2 → R => castR R planeD *ᵥ y) ∧
      (∀ x : Fin 4 → R, castR R wE *ᵥ x = -x ↔ x = 0) ∧
      (∀ x : Fin 10 → R, castR R coxE10 *ᵥ x = -x ↔ x = 0)) ∧
    (comb ![0, -1, 1, 0] = (⟨-2, 2, 0, 0⟩ : HQ) ∧ comb ![0, -1, 0, 1] = (⟨-2, 0, 2, 0⟩ : HQ)) ∧
    (lineBᵀ * gram1 * lineB = !![10] ∧ lineGᵀ * gram2 * lineG = !![12]) ∧
    (planeDᵀ * gramD * planeD = !![4, 2; 2, 4] ∧ planeD'ᵀ * gramD * planeD' = (2 : ℤ) • gramA2) ∧
    (∀ y : Fin 2 → ℝ, y ≠ 0 →
      0 < (castR ℝ planeD *ᵥ y) ⬝ᵥ (castR ℝ gramD *ᵥ (castR ℝ planeD *ᵥ y))) :=
  ⟨⟨w1_add_one_det, w2_add_one_det, wD_add_one_det, wE_add_one_det, coxE10_add_one_det⟩,
   cartan_add_one_dets,
   fun R _ _ _ => ⟨(w1_half_turn_line R).1, (w2_half_turn_line R).1, (wD_half_turn_plane R).1,
     (wD_half_turn_plane R).2, wE_no_half_turn R, coxE10_no_half_turn R⟩,
   plane_is_hurwitz, line_forms, plane_gram, plane_positive⟩

#print axioms castR_mul
#print axioms eigen_neg_one_iff
#print axioms injective_of_left_inverse
#print axioms eigen_neg_one_trivial
#print axioms w1_add_one_det
#print axioms w2_add_one_det
#print axioms wD_add_one_det
#print axioms wE_add_one_det
#print axioms coxE10_lu
#print axioms lowE10_lower
#print axioms upE10_upper
#print axioms coxE10_add_one_det
#print axioms cartan_add_one_dets
#print axioms w1_half_turn_line
#print axioms w2_half_turn_line
#print axioms wD_half_turn_plane
#print axioms plane_is_hurwitz
#print axioms wE_no_half_turn
#print axioms coxE10_no_half_turn
#print axioms line_forms
#print axioms plane_gram
#print axioms plane_in_root_coordinates
#print axioms plane_positive
#print axioms the_half_turns_of_the_coxeter_returns

end RET.Convergence.TheHalfTurnsOfTheCoxeterReturns
