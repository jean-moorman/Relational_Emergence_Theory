/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheOverExtensionPolynomialsAreTheirDiagramsCoxeterPolynomials — for each shipped over-extended Cartan
  matrix (`A1⁺⁺`, `A2⁺⁺`, `D4⁺⁺` of `GPlusPlusCascadeDoubling`, and `E10`) the product of its simple
  reflections is annihilated by the shipped polynomial (`(x + 1)(x² − 3x + 1)`, `PA2`, `PD4`, Lehmer's
  `L`) and has determinant `(−1)^rank`; `PD4 = (x + 1)² (x⁴ − x³ − x² − x + 1)`, so the `D4⁺⁺` radius is a
  root of a quartic; and over-extending the unit roots of `ℤ⁴` and `ℤ⁸` (the integral forms `CD (CD ℤ)`
  and `CD (CD (CD ℤ))`) gives products annihilated by `(x − 1)(x + 1)(x² − 6x + 1)` and
  `(x − 1)(x + 1)(x² − 10x + 1)`, each of determinant `−1`

## §1 — simple reflections of a Cartan matrix

`cartanRefl A i := refl (Pi.single i 1) (A i)` acts on simple-root coordinates by
`αⱼ ↦ αⱼ − A i j · αᵢ`; with `A i i = 2` its determinant is `−1` (`det_cartanRefl`, from
`TheGaussianLevelsCoxeterElementTurnsByTwoPlusRootThree.det_refl`).

## §2 — the four shipped diagrams

`coxA1 = s₀ s₁ s₂` for `A1pp` is annihilated by `x³ − 2x² − 2x + 1` and has determinant `−1`;
`coxA2 = s₀ s₁ s₂ s₃` for `A2pp` by `PA2` (determinant `1`); `coxD4 = s₀ ⋯ s₅` for `D4pp` by `PD4`
(determinant `1`); `coxE10 = s₀ ⋯ s₉` for the `T(2,3,7)` matrix `cartanE10` by `L` (determinant `1`).

## §3 — the `D4⁺⁺` polynomial factors

`PD4 x = (x + 1)² · QD4 x` with `QD4 x = x⁴ − x³ − x² − x + 1` (`PD4_factor`), and `QD4 ρ_ν = 0`
(`rhoNu_root_of_quartic`).

## §4 — the doubled integral forms

On `ℤⁿ ⊕ U` with the `n` unit roots, their `n` affine partners and one over-extending root (the
construction of `TheGaussianLevelsCoxeterElementTurnsByTwoPlusRootThree` at `n = 4, 8`), the products
`towerW4`, `towerW8` of the `2n + 1` reflections satisfy `(w − 1)(w + 1)(w² − (n+2) w + 1) = 0` and have
determinant `−1` (`tower_four`, `tower_eight`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheGaussianLevelsCoxeterElementTurnsByTwoPlusRootThree
import RET.Convergence.GPlusPlusCascadeDoubling

namespace RET.Convergence.TheOverExtensionPolynomialsAreTheirDiagramsCoxeterPolynomials

open Matrix
open RET.Convergence.TheGaussianLevelsCoxeterElementTurnsByTwoPlusRootThree (refl det_refl)
open RET.Convergence.GPlusPlusCascadeDoubling (A1pp A2pp D4pp)
open RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade (PD4 rhoNu rhoNu_exists rhoNu_mem)

/-! ## §1 — simple reflections of a Cartan matrix -/

/-- The simple reflection `i` of a Cartan matrix, on simple-root coordinates. -/
def cartanRefl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  refl (Pi.single i 1) (A i)

/-- **F — a simple reflection has determinant `−1`.** -/
theorem det_cartanRefl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) (h : A i i = 2) :
    (cartanRefl A i).det = -1 := by
  unfold cartanRefl
  apply det_refl
  rw [dotProduct_single, mul_one, h]

/-! ## §2 — the four shipped diagrams -/

def coxA1 : Matrix (Fin 3) (Fin 3) ℤ := cartanRefl A1pp 0 * cartanRefl A1pp 1 * cartanRefl A1pp 2

/-- **F — the `A1⁺⁺` product is annihilated by `x³ − 2x² − 2x + 1 = (x + 1)(x² − 3x + 1)`.** -/
theorem coxA1_poly : coxA1 ^ 3 - (2 : ℤ) • coxA1 ^ 2 - (2 : ℤ) • coxA1 + 1 = 0 := by decide +kernel

theorem coxA1_det : coxA1.det = -1 := by
  unfold coxA1
  rw [det_mul, det_mul, det_cartanRefl _ _ (by decide), det_cartanRefl _ _ (by decide),
    det_cartanRefl _ _ (by decide)]
  norm_num

def coxA2 : Matrix (Fin 4) (Fin 4) ℤ :=
  cartanRefl A2pp 0 * cartanRefl A2pp 1 * cartanRefl A2pp 2 * cartanRefl A2pp 3

/-- **F — the `A2⁺⁺` product is annihilated by `PA2 = x⁴ − x³ − 3x² − x + 1`.** -/
theorem coxA2_poly : coxA2 ^ 4 - coxA2 ^ 3 - (3 : ℤ) • coxA2 ^ 2 - coxA2 + 1 = 0 := by decide +kernel

theorem coxA2_det : coxA2.det = 1 := by
  unfold coxA2
  rw [det_mul, det_mul, det_mul, det_cartanRefl _ _ (by decide), det_cartanRefl _ _ (by decide),
    det_cartanRefl _ _ (by decide), det_cartanRefl _ _ (by decide)]
  norm_num

def coxD4 : Matrix (Fin 6) (Fin 6) ℤ :=
  cartanRefl D4pp 0 * cartanRefl D4pp 1 * cartanRefl D4pp 2 * cartanRefl D4pp 3 *
    cartanRefl D4pp 4 * cartanRefl D4pp 5

/-- **F — the `D4⁺⁺` product is annihilated by `PD4 = x⁶ + x⁵ − 2x⁴ − 4x³ − 2x² + x + 1`.** -/
theorem coxD4_poly :
    coxD4 ^ 6 + coxD4 ^ 5 - (2 : ℤ) • coxD4 ^ 4 - (4 : ℤ) • coxD4 ^ 3 - (2 : ℤ) • coxD4 ^ 2 + coxD4 + 1
      = 0 := by
  decide +kernel

theorem coxD4_det : coxD4.det = 1 := by
  unfold coxD4
  rw [det_mul, det_mul, det_mul, det_mul, det_mul, det_cartanRefl _ _ (by decide),
    det_cartanRefl _ _ (by decide), det_cartanRefl _ _ (by decide), det_cartanRefl _ _ (by decide),
    det_cartanRefl _ _ (by decide), det_cartanRefl _ _ (by decide)]
  norm_num

/-- The `T(2,3,7)` Cartan matrix: centre `0`, arms `{1}`, `{2,3}`, `{4,…,9}`. -/
def cartanE10 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![2, -1, -1, 0, -1, 0, 0, 0, 0, 0; -1, 2, 0, 0, 0, 0, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0, 0, 0;
     0, 0, -1, 2, 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 2, -1, 0, 0, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0, 0, 0;
     0, 0, 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, 0, 0, -1, 2, -1, 0; 0, 0, 0, 0, 0, 0, 0, -1, 2, -1;
     0, 0, 0, 0, 0, 0, 0, 0, -1, 2]

theorem cartanE10_symm : cartanE10.IsSymm := by decide +kernel

def coxE10 : Matrix (Fin 10) (Fin 10) ℤ :=
  cartanRefl cartanE10 0 * cartanRefl cartanE10 1 * cartanRefl cartanE10 2 * cartanRefl cartanE10 3 *
    cartanRefl cartanE10 4 * cartanRefl cartanE10 5 * cartanRefl cartanE10 6 *
    cartanRefl cartanE10 7 * cartanRefl cartanE10 8 * cartanRefl cartanE10 9

/-- **F — the `E10` product is annihilated by Lehmer's `L`.** -/
theorem coxE10_poly :
    coxE10 ^ 10 + coxE10 ^ 9 - coxE10 ^ 7 - coxE10 ^ 6 - coxE10 ^ 5 - coxE10 ^ 4 - coxE10 ^ 3 +
      coxE10 + 1 = 0 := by
  decide +kernel

theorem coxE10_det : coxE10.det = 1 := by
  unfold coxE10
  simp only [det_mul]
  rw [det_cartanRefl _ 0 (by decide), det_cartanRefl _ 1 (by decide), det_cartanRefl _ 2 (by decide),
    det_cartanRefl _ 3 (by decide), det_cartanRefl _ 4 (by decide), det_cartanRefl _ 5 (by decide),
    det_cartanRefl _ 6 (by decide), det_cartanRefl _ 7 (by decide), det_cartanRefl _ 8 (by decide),
    det_cartanRefl _ 9 (by decide)]
  norm_num

/-! ## §3 — the `D4⁺⁺` polynomial factors -/

/-- The quartic factor of `PD4`. -/
noncomputable def QD4 (x : ℝ) : ℝ := x ^ 4 - x ^ 3 - x ^ 2 - x + 1

/-- **F — `PD4 = (x + 1)² · QD4`.** -/
theorem PD4_factor (x : ℝ) : PD4 x = (x + 1) ^ 2 * QD4 x := by
  unfold PD4 QD4; ring

/-- **F — `ρ_ν` is a root of the quartic `QD4`.** -/
theorem rhoNu_root_of_quartic : QD4 rhoNu = 0 := by
  have h := rhoNu_exists.choose_spec.2
  have hm := rhoNu_mem
  change PD4 rhoNu = 0 at h
  rw [PD4_factor] at h
  rcases mul_eq_zero.mp h with h1 | h1
  · have : rhoNu + 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
    linarith [hm.1]
  · exact h1

/-! ## §4 — the doubled integral forms -/

def gram4 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![2, 0, 0, 0, 0, 0; 0, 2, 0, 0, 0, 0; 0, 0, 2, 0, 0, 0; 0, 0, 0, 2, 0, 0; 0, 0, 0, 0, 0, -1;
     0, 0, 0, 0, -1, 0]

/-- The `i`-th unit root, its affine partner, and the over-extending root of `ℤ⁴ ⊕ U`. -/
def unit4 (i : Fin 4) : Fin 6 → ℤ := Pi.single (Fin.castLE (by norm_num) i) 1
def affine4 (i : Fin 4) : Fin 6 → ℤ := Pi.single 5 1 - unit4 i
def over4 : Fin 6 → ℤ := Pi.single 4 1 - Pi.single 5 1

def towerW4 : Matrix (Fin 6) (Fin 6) ℤ :=
  refl (unit4 0) (gram4 *ᵥ unit4 0) * refl (unit4 1) (gram4 *ᵥ unit4 1) *
  refl (unit4 2) (gram4 *ᵥ unit4 2) * refl (unit4 3) (gram4 *ᵥ unit4 3) *
  refl (affine4 0) (gram4 *ᵥ affine4 0) * refl (affine4 1) (gram4 *ᵥ affine4 1) *
  refl (affine4 2) (gram4 *ᵥ affine4 2) * refl (affine4 3) (gram4 *ᵥ affine4 3) *
  refl over4 (gram4 *ᵥ over4)

/-- **F — the nine roots have norm `2`, and the product of their reflections is annihilated by
`(x − 1)(x + 1)(x² − 6x + 1)`, with determinant `−1`.** -/
theorem tower_four :
    (∀ i, unit4 i ⬝ᵥ (gram4 *ᵥ unit4 i) = 2 ∧ affine4 i ⬝ᵥ (gram4 *ᵥ affine4 i) = 2 ∧
      unit4 i ⬝ᵥ (gram4 *ᵥ affine4 i) = -2 ∧ affine4 i ⬝ᵥ (gram4 *ᵥ over4) = -1) ∧
    over4 ⬝ᵥ (gram4 *ᵥ over4) = 2 ∧
    (towerW4 - 1) * (towerW4 + 1) * (towerW4 ^ 2 - (6 : ℤ) • towerW4 + 1) = 0 ∧
    towerW4.det = -1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have hu : ∀ i, (gram4 *ᵥ unit4 i) ⬝ᵥ unit4 i = 2 := by decide +kernel
  have ha : ∀ i, (gram4 *ᵥ affine4 i) ⬝ᵥ affine4 i = 2 := by decide +kernel
  have ho : (gram4 *ᵥ over4) ⬝ᵥ over4 = 2 := by decide +kernel
  unfold towerW4
  simp only [det_mul, det_refl _ _ (hu _), det_refl _ _ (ha _), det_refl _ _ ho]
  norm_num

def gram8 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![2, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 2, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 2, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 2, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 2, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 2, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 2, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, -1;
     0, 0, 0, 0, 0, 0, 0, 0, -1, 0]

def unit8 (i : Fin 8) : Fin 10 → ℤ := Pi.single (Fin.castLE (by norm_num) i) 1
def affine8 (i : Fin 8) : Fin 10 → ℤ := Pi.single 9 1 - unit8 i
def over8 : Fin 10 → ℤ := Pi.single 8 1 - Pi.single 9 1

def towerW8 : Matrix (Fin 10) (Fin 10) ℤ :=
  refl (unit8 0) (gram8 *ᵥ unit8 0) * refl (unit8 1) (gram8 *ᵥ unit8 1) *
  refl (unit8 2) (gram8 *ᵥ unit8 2) * refl (unit8 3) (gram8 *ᵥ unit8 3) *
  refl (unit8 4) (gram8 *ᵥ unit8 4) * refl (unit8 5) (gram8 *ᵥ unit8 5) *
  refl (unit8 6) (gram8 *ᵥ unit8 6) * refl (unit8 7) (gram8 *ᵥ unit8 7) *
  refl (affine8 0) (gram8 *ᵥ affine8 0) * refl (affine8 1) (gram8 *ᵥ affine8 1) *
  refl (affine8 2) (gram8 *ᵥ affine8 2) * refl (affine8 3) (gram8 *ᵥ affine8 3) *
  refl (affine8 4) (gram8 *ᵥ affine8 4) * refl (affine8 5) (gram8 *ᵥ affine8 5) *
  refl (affine8 6) (gram8 *ᵥ affine8 6) * refl (affine8 7) (gram8 *ᵥ affine8 7) *
  refl over8 (gram8 *ᵥ over8)

/-- **F — the seventeen roots have norm `2`, and the product of their reflections is annihilated by
`(x − 1)(x + 1)(x² − 10x + 1)`, with determinant `−1`.** -/
theorem tower_eight :
    (∀ i, unit8 i ⬝ᵥ (gram8 *ᵥ unit8 i) = 2 ∧ affine8 i ⬝ᵥ (gram8 *ᵥ affine8 i) = 2 ∧
      unit8 i ⬝ᵥ (gram8 *ᵥ affine8 i) = -2 ∧ affine8 i ⬝ᵥ (gram8 *ᵥ over8) = -1) ∧
    over8 ⬝ᵥ (gram8 *ᵥ over8) = 2 ∧
    (towerW8 - 1) * (towerW8 + 1) * (towerW8 ^ 2 - (10 : ℤ) • towerW8 + 1) = 0 ∧
    towerW8.det = -1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have hu : ∀ i, (gram8 *ᵥ unit8 i) ⬝ᵥ unit8 i = 2 := by decide +kernel
  have ha : ∀ i, (gram8 *ᵥ affine8 i) ⬝ᵥ affine8 i = 2 := by decide +kernel
  have ho : (gram8 *ᵥ over8) ⬝ᵥ over8 = 2 := by decide +kernel
  unfold towerW8
  simp only [det_mul, det_refl _ _ (hu _), det_refl _ _ (ha _), det_refl _ _ ho]
  norm_num

/-! ## §5 — capstone -/

/-- **F (capstone) — the over-extension polynomials are their diagrams' Coxeter polynomials.**
The products of the simple reflections of `A1pp, A2pp, D4pp, cartanE10` are annihilated by
`(x + 1)(x² − 3x + 1)`, `PA2`, `PD4`, `L`, with determinants `−1, 1, 1, 1`; `PD4 = (x + 1)² QD4` and
`QD4 ρ_ν = 0`; the doubled integral forms `ℤ⁴`, `ℤ⁸` give products annihilated by
`(x − 1)(x + 1)(x² − 6x + 1)` and `(x − 1)(x + 1)(x² − 10x + 1)`, each of determinant `−1`. -/
theorem the_over_extension_polynomials_are_their_diagrams_coxeter_polynomials :
    (coxA1 ^ 3 - (2 : ℤ) • coxA1 ^ 2 - (2 : ℤ) • coxA1 + 1 = 0 ∧ coxA1.det = -1) ∧
    (coxA2 ^ 4 - coxA2 ^ 3 - (3 : ℤ) • coxA2 ^ 2 - coxA2 + 1 = 0 ∧ coxA2.det = 1) ∧
    (coxD4 ^ 6 + coxD4 ^ 5 - (2 : ℤ) • coxD4 ^ 4 - (4 : ℤ) • coxD4 ^ 3 - (2 : ℤ) • coxD4 ^ 2 + coxD4 + 1
      = 0 ∧ coxD4.det = 1) ∧
    (coxE10 ^ 10 + coxE10 ^ 9 - coxE10 ^ 7 - coxE10 ^ 6 - coxE10 ^ 5 - coxE10 ^ 4 - coxE10 ^ 3 +
      coxE10 + 1 = 0 ∧ coxE10.det = 1) ∧
    (∀ x : ℝ, PD4 x = (x + 1) ^ 2 * QD4 x) ∧ QD4 rhoNu = 0 ∧
    ((towerW4 - 1) * (towerW4 + 1) * (towerW4 ^ 2 - (6 : ℤ) • towerW4 + 1) = 0 ∧ towerW4.det = -1) ∧
    ((towerW8 - 1) * (towerW8 + 1) * (towerW8 ^ 2 - (10 : ℤ) • towerW8 + 1) = 0 ∧ towerW8.det = -1) :=
  ⟨⟨coxA1_poly, coxA1_det⟩, ⟨coxA2_poly, coxA2_det⟩, ⟨coxD4_poly, coxD4_det⟩,
   ⟨coxE10_poly, coxE10_det⟩, PD4_factor, rhoNu_root_of_quartic,
   ⟨tower_four.2.2.1, tower_four.2.2.2⟩, ⟨tower_eight.2.2.1, tower_eight.2.2.2⟩⟩

#print axioms det_cartanRefl
#print axioms coxA1_poly
#print axioms coxA1_det
#print axioms coxA2_poly
#print axioms coxA2_det
#print axioms coxD4_poly
#print axioms coxD4_det
#print axioms cartanE10_symm
#print axioms coxE10_poly
#print axioms coxE10_det
#print axioms PD4_factor
#print axioms rhoNu_root_of_quartic
#print axioms tower_four
#print axioms tower_eight
#print axioms the_over_extension_polynomials_are_their_diagrams_coxeter_polynomials

end RET.Convergence.TheOverExtensionPolynomialsAreTheirDiagramsCoxeterPolynomials
