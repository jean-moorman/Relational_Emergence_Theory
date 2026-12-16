/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheHurwitzUnitsAreTheAffineDFourRoots — under the halved doubled dot product the units `ω²`, `1`, `i`,
  `j` pair by the `D₄` Cartan matrix and every one of the 24 Hurwitz units is an integer combination of
  them; adjoining `k` gives five units pairing by the affine `D̂₄` matrix with `2ω² + 1 + i + j + k = 0`;
  over-extending by a hyperbolic plane gives six roots whose Gram matrix is `D4pp`, a `ℤ`-basis, with
  reflection product integrally conjugate to `coxD4` and annihilated by `PD4`; while the eight Lipschitz
  units pair only by `0, ±2`, no Lipschitz unit carries `i ↦ j ↦ k ↦ i` by conjugation, and a unit
  that does has non-zero aspect

## §1 — the pairing

`pair x y := (x·y)/2` on doubled coordinates. Every two units have even dot product
(`units_dot_even`), so `pair` is exact on them, and every unit pairs with itself to `2`
(`units_pair_self`).

## §2 — the `D₄` and affine `D̂₄` roots among the units

`dRoot = (ω², 1, i, j)` pair by the `D₄` Cartan matrix (`dRoot_gram`); every unit `x` equals
`n₀ ω² + n₁ + n₂ i + n₃ j` with `n₀ = −d`, `n₁ = (a − d)/2`, `n₂ = (b − d)/2`, `n₃ = (c − d)/2` in doubled
coordinates (`units_in_the_span`). The five units `ω², 1, i, j, k` pair by the affine `D̂₄` matrix
(`affine_gram`) and `2ω² + 1 + i + j + k = 0` (`null_relation`).

## §3 — the over-extension

On `ℤ⁴ ⊕ U` with the `D₄` form in the basis `ω², 1, i, j` (`gramD`), the roots `ω², 1, i, j`,
`k + δ` (`k = −(2ω² + 1 + i + j)`) and `e₋ − δ` have Gram matrix `D4pp` (`gram_of_roots_is_D4pp`), form
a `ℤ`-basis (`rootBasisD_det`), and their reflection product `wD` satisfies `wD · B = B · coxD4`
(`wD_conj_coxD4`), is annihilated by `PD4` (`wD_poly`) and has determinant `1`.

## §4 — the Lipschitz units

Two Lipschitz units pair to `0` or `±2` (`lipschitz_pairs`); no Lipschitz unit carries the three
positions cyclically by conjugation, `ω²` does, and every unit that does has non-zero aspect
(`the_position_cycle_is_carried_outside_the_lipschitz_units`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheAspectsSliceIsTheEisensteinLattice
import RET.Neuro.TheCoverMapIsConjugation

set_option linter.unusedVariables false

namespace RET.Convergence.TheHurwitzUnitsAreTheAffineDFourRoots

open Matrix
open RET.Neuro.BinaryTetrahedralUnits
open RET.Neuro.ArborCarriesOnlyTheAspect (aspect)
open RET.Neuro.TheCoverMapIsConjugation (conjAct)
open RET.Convergence.TheGaussianLevelsCoxeterElementTurnsByTwoPlusRootThree (refl det_refl)
open RET.Convergence.TheOverExtensionPolynomialsAreTheirDiagramsCoxeterPolynomials (coxD4)
open RET.Convergence.GPlusPlusCascadeDoubling (D4pp)

/-! ## §1 — the pairing -/

/-- The doubled dot product. -/
def dot (x y : HQ) : ℤ := x.a * y.a + x.b * y.b + x.c * y.c + x.d * y.d

/-- The pairing: half the doubled dot product. -/
def pair (x y : HQ) : ℤ := dot x y / 2

/-- **F — every two units have even dot product.** -/
theorem units_dot_even : ∀ x ∈ units, ∀ y ∈ units, dot x y % 2 = 0 := by decide

/-- **F — every unit pairs with itself to `2`.** -/
theorem units_pair_self : ∀ x ∈ units, pair x x = 2 := by decide

/-! ## §2 — the `D₄` and affine `D̂₄` roots among the units -/

/-- `ω²`, `1`, `i`, `j`. -/
def dRoot : Fin 4 → HQ := ![⟨-1, -1, -1, -1⟩, ⟨2, 0, 0, 0⟩, ⟨0, 2, 0, 0⟩, ⟨0, 0, 2, 0⟩]

/-- The `D₄` Cartan matrix (centre first). -/
def cartanD4 : Matrix (Fin 4) (Fin 4) ℤ := !![2, -1, -1, -1; -1, 2, 0, 0; -1, 0, 2, 0; -1, 0, 0, 2]

/-- **F — `ω², 1, i, j` are units pairing by the `D₄` Cartan matrix, and `ω² = omega · omega`.** -/
theorem dRoot_gram :
    (∀ n, dRoot n ∈ units) ∧ Matrix.of (fun m n => pair (dRoot m) (dRoot n)) = cartanD4 ∧
    dRoot 0 = mul RET.Convergence.TheHurwitzUnitsSplitOverTheAspect.omega
      RET.Convergence.TheHurwitzUnitsSplitOverTheAspect.omega := by
  decide

/-- The integer combination `n₀ ω² + n₁ + n₂ i + n₃ j`, in doubled coordinates. -/
def comb (n : Fin 4 → ℤ) : HQ :=
  ⟨-n 0 + 2 * n 1, -n 0 + 2 * n 2, -n 0 + 2 * n 3, -n 0⟩

/-- **F — every unit is an integer combination of `ω², 1, i, j`.** -/
theorem units_in_the_span :
    ∀ x ∈ units, x = comb ![-x.d, (x.a - x.d) / 2, (x.b - x.d) / 2, (x.c - x.d) / 2] := by decide

/-- `ω², 1, i, j, k`. -/
def affRoot : Fin 5 → HQ :=
  ![⟨-1, -1, -1, -1⟩, ⟨2, 0, 0, 0⟩, ⟨0, 2, 0, 0⟩, ⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 2⟩]

/-- **F — the five units pair by the affine `D̂₄` Cartan matrix.** -/
theorem affine_gram :
    Matrix.of (fun m n => pair (affRoot m) (affRoot n)) =
      !![2, -1, -1, -1, -1; -1, 2, 0, 0, 0; -1, 0, 2, 0, 0; -1, 0, 0, 2, 0; -1, 0, 0, 0, 2] := by
  decide

/-- **F — `2ω² + 1 + i + j + k = 0`.** -/
theorem null_relation :
    2 * (affRoot 0).a + (affRoot 1).a + (affRoot 2).a + (affRoot 3).a + (affRoot 4).a = 0 ∧
    2 * (affRoot 0).b + (affRoot 1).b + (affRoot 2).b + (affRoot 3).b + (affRoot 4).b = 0 ∧
    2 * (affRoot 0).c + (affRoot 1).c + (affRoot 2).c + (affRoot 3).c + (affRoot 4).c = 0 ∧
    2 * (affRoot 0).d + (affRoot 1).d + (affRoot 2).d + (affRoot 3).d + (affRoot 4).d = 0 := by
  decide

/-! ## §3 — the over-extension -/

/-- `ℤ⁴ ⊕ U`: the `D₄` form in the basis `ω², 1, i, j` and the hyperbolic plane on `e₋, δ`. -/
def gramD : Matrix (Fin 6) (Fin 6) ℤ :=
  !![2, -1, -1, -1, 0, 0; -1, 2, 0, 0, 0, 0; -1, 0, 2, 0, 0, 0; -1, 0, 0, 2, 0, 0;
     0, 0, 0, 0, 0, -1; 0, 0, 0, 0, -1, 0]

/-- **F — `gramD` restricted to the first four coordinates is the pairing of `ω², 1, i, j`.** -/
theorem gramD_block : ∀ m n : Fin 4, gramD (Fin.castLE (by norm_num) m) (Fin.castLE (by norm_num) n) =
    pair (dRoot m) (dRoot n) := by decide

/-- The roots `ω², 1, i, j, k + δ, e₋ − δ`, with `k = −(2ω² + 1 + i + j)`. -/
def rootD : Fin 6 → Fin 6 → ℤ :=
  ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0],
    ![-2, -1, -1, -1, 0, 1], ![0, 0, 0, 0, 1, -1]]

/-- **F — the combination `−(2ω² + 1 + i + j)` is `k`.** -/
theorem k_is_minus_theta : comb ![-2, -1, -1, -1] = kU := by decide

/-- **F — THE GRAM MATRIX OF THE SIX ROOTS IS `D4pp`.** -/
theorem gram_of_roots_is_D4pp :
    Matrix.of (fun m n => rootD m ⬝ᵥ (gramD *ᵥ rootD n)) = D4pp := by decide

/-- The matrix whose columns are the six roots. -/
def rootBasisD : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun i j => rootD j i

/-- **F — the six roots are a `ℤ`-basis.** -/
theorem rootBasisD_det : rootBasisD.det = -1 := by
  rw [Matrix.det_succ_column_zero]
  simp [rootBasisD, rootD, Fin.sum_univ_succ, Matrix.det_succ_column_zero, Matrix.submatrix]

def sD (i : Fin 6) : Matrix (Fin 6) (Fin 6) ℤ := refl (rootD i) (gramD *ᵥ rootD i)

/-- **F — each reflection preserves `gramD` and is an involution.** -/
theorem reflD_preserve : ∀ i, (sD i)ᵀ * gramD * sD i = gramD ∧ sD i * sD i = 1 := by
  decide +kernel

/-- The product of the six reflections. -/
def wD : Matrix (Fin 6) (Fin 6) ℤ := sD 0 * sD 1 * sD 2 * sD 3 * sD 4 * sD 5

/-- **F — `wD · B = B · coxD4`.** -/
theorem wD_conj_coxD4 : wD * rootBasisD = rootBasisD * coxD4 := by decide +kernel

/-- **F — `wD` is annihilated by `PD4 = x⁶ + x⁵ − 2x⁴ − 4x³ − 2x² + x + 1`.** -/
theorem wD_poly :
    wD ^ 6 + wD ^ 5 - (2 : ℤ) • wD ^ 4 - (4 : ℤ) • wD ^ 3 - (2 : ℤ) • wD ^ 2 + wD + 1 = 0 := by
  decide +kernel

/-- **F — `det wD = 1`.** -/
theorem wD_det : wD.det = 1 := by
  have h : ∀ i, (gramD *ᵥ rootD i) ⬝ᵥ rootD i = 2 := by decide +kernel
  unfold wD sD
  simp only [det_mul, det_refl _ _ (h _)]
  norm_num

/-! ## §4 — the Lipschitz units -/

/-- **F — two Lipschitz units pair to `0` or `±2`.** -/
theorem lipschitz_pairs :
    ∀ x ∈ lipschitz, ∀ y ∈ lipschitz, pair x y = 0 ∨ pair x y = 2 ∨ pair x y = -2 := by decide

/-- The conjugation carrying `i ↦ j ↦ k ↦ i`. -/
def CyclesThePositions (q : HQ) : Prop := conjAct q iU = jU ∧ conjAct q jU = kU ∧ conjAct q kU = iU

instance (q : HQ) : Decidable (CyclesThePositions q) := by unfold CyclesThePositions; infer_instance

/-- **F — no Lipschitz unit cycles the positions, `ω²` does, and every unit that does has non-zero
aspect.** -/
theorem the_position_cycle_is_carried_outside_the_lipschitz_units :
    (∀ q ∈ lipschitz, ¬ CyclesThePositions q) ∧ CyclesThePositions (dRoot 0) ∧
    (∀ q ∈ units, CyclesThePositions q → aspect q ≠ 0) := by
  decide

/-! ## §5 — capstone -/

/-- **F (capstone) — the Hurwitz units are the affine `D₄` roots.**
(i) Under half the doubled dot product, `ω², 1, i, j` pair by the `D₄` Cartan matrix and every unit is
an integer combination of them; with `k` the five pair by the affine `D̂₄` matrix and
`2ω² + 1 + i + j + k = 0`.
(ii) The over-extending roots on `ℤ⁴ ⊕ U` have Gram matrix `D4pp`, form a `ℤ`-basis, and their
reflection product is `coxD4` in that basis, annihilated by `PD4`, of determinant `1`.
(iii) Lipschitz units pair only to `0, ±2`; none cycles the positions; `ω²` does; every unit that does
has non-zero aspect. -/
theorem the_hurwitz_units_are_the_affine_d_four_roots :
    Matrix.of (fun m n => pair (dRoot m) (dRoot n)) = cartanD4 ∧
    (∀ x ∈ units, x = comb ![-x.d, (x.a - x.d) / 2, (x.b - x.d) / 2, (x.c - x.d) / 2]) ∧
    Matrix.of (fun m n => pair (affRoot m) (affRoot n)) =
      !![2, -1, -1, -1, -1; -1, 2, 0, 0, 0; -1, 0, 2, 0, 0; -1, 0, 0, 2, 0; -1, 0, 0, 0, 2] ∧
    Matrix.of (fun m n => rootD m ⬝ᵥ (gramD *ᵥ rootD n)) = D4pp ∧
    rootBasisD.det = -1 ∧
    wD * rootBasisD = rootBasisD * coxD4 ∧
    wD ^ 6 + wD ^ 5 - (2 : ℤ) • wD ^ 4 - (4 : ℤ) • wD ^ 3 - (2 : ℤ) • wD ^ 2 + wD + 1 = 0 ∧
    wD.det = 1 ∧
    (∀ x ∈ lipschitz, ∀ y ∈ lipschitz, pair x y = 0 ∨ pair x y = 2 ∨ pair x y = -2) ∧
    (∀ q ∈ lipschitz, ¬ CyclesThePositions q) ∧ CyclesThePositions (dRoot 0) ∧
    (∀ q ∈ units, CyclesThePositions q → aspect q ≠ 0) :=
  ⟨dRoot_gram.2.1, units_in_the_span, affine_gram, gram_of_roots_is_D4pp, rootBasisD_det,
   wD_conj_coxD4, wD_poly, wD_det, lipschitz_pairs,
   the_position_cycle_is_carried_outside_the_lipschitz_units.1,
   the_position_cycle_is_carried_outside_the_lipschitz_units.2.1,
   the_position_cycle_is_carried_outside_the_lipschitz_units.2.2⟩

#print axioms units_dot_even
#print axioms units_pair_self
#print axioms dRoot_gram
#print axioms units_in_the_span
#print axioms affine_gram
#print axioms null_relation
#print axioms gramD_block
#print axioms k_is_minus_theta
#print axioms gram_of_roots_is_D4pp
#print axioms rootBasisD_det
#print axioms reflD_preserve
#print axioms wD_conj_coxD4
#print axioms wD_poly
#print axioms wD_det
#print axioms lipschitz_pairs
#print axioms the_position_cycle_is_carried_outside_the_lipschitz_units
#print axioms the_hurwitz_units_are_the_affine_d_four_roots

end RET.Convergence.TheHurwitzUnitsAreTheAffineDFourRoots
