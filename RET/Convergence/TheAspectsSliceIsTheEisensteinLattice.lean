/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheAspectsSliceIsTheEisensteinLattice — inside the 24 Hurwitz units the units commuting with the
  aspect's section `ω` are the six `±1, ±ω, ±ω²`, and those commuting with `i` are the four `±1, ±i`;
  every commutative readout of the units is trivial on the four, while the aspect itself is a
  commutative readout taking all three values on the six; the elements `a + b·ω` multiply as the
  Eisenstein integers, their doubled dot product is twice the `A₂` Cartan form, and such an element is
  a unit exactly when it is one of the six; the three powers of `ω` pair as the affine `Â₂` triangle
  and sum to zero; over-extending that slice by a hyperbolic plane gives roots whose Gram matrix is
  `A2pp`, whose reflection product is integrally conjugate to `coxA2`, has an eigenvector at `ρ_η`, and
  has every complex eigenvalue of norm at most `ρ_η`; and `ρ_η + ρ_η⁻¹ = (1 + √21)/2`

## §1 — the two slices of the units

`commutes_with_omega_iff`: a unit commutes with `omega = ⟨−1,1,1,1⟩` (doubled coordinates) exactly when
it is one of the six `eisensteinUnits`. `commutes_with_i_iff`: a unit commutes with `iU` exactly when it
is one of the four `gaussianUnitsHQ`. The six are closed and commutative, and are the powers of
`⟨1,1,1,1⟩`, which has order `6` (`eisenstein_slice_cyclic`). Each of them is a power of `omega`, or
`−1` times one (`eisenstein_is_centre_times_section`).

## §2 — what a commutative readout sees of each slice

The four Gaussian units are Lipschitz, so every composition-respecting map into a commutative group
sends all four to the unit (`readout_blind_on_the_gaussian_slice`, from
`CommutativeReadoutKeepsOnlyTheAspect.readout_kills_lipschitz`). The aspect, read into
`Multiplicative (ZMod 3)`, is such a map (`aspectReadout_respects`); on the six it vanishes exactly at
`±1` and takes each of the values `0, 1, 2` (`aspect_on_the_eisenstein_slice`), and it is not the unit
at `omega` (`aspectReadout_omega_ne_one`).

## §3 — the slice as a ring

`E a b := ⟨2a − b, b, b, b⟩` is `a + b·ω`. `E 1 0 = one`, `E 0 1 = omega`, and
`mul (E a b) (E c d) = E (ac − bd) (ad + bc − bd)` (`E_mul`), the product of `ℤ[ω]` with `ω² = −1 − ω`.
The doubled dot product is twice the `A₂` Cartan form in the basis `1, ω` (`dot_is_twice_cartan`), the
norm is `4(a² − ab + b²)` (`normC_E`), and `E a b` is a unit exactly when it lies in the six
(`E_mem_units_iff`). Among all integer 4-vectors, the unhalved product commutes with `omega` exactly
when the last three coordinates agree (`rawMul_comm_omega_iff`), and with `iU` exactly when the last
two vanish (`rawMul_comm_i_iff`); a vector with equal last three coordinates and the parity of the
Hurwitz units is some `E a b` (`centralizer_is_E`).

## §4 — the affine triangle and the over-extension

In `(1, ω)` coordinates the three powers of `ω` are `(1,0), (0,1), (−1,−1)`: they pair by the affine
`Â₂` Cartan matrix and sum to zero (`powers_are_the_affine_triangle`). On `ℤ[ω] ⊕ U`
(`gramE = A₂ ⊕ [[0,−1],[−1,0]]`) the roots `1`, `ω`, `ω² + δ`, `e₋ − δ` have Gram matrix `A2pp`
(`gram_of_roots_is_A2pp`) and form a `ℤ`-basis (`rootBasis_det`). Their reflections preserve `gramE`
and are involutions (`reflE_preserve`); the product `wE` satisfies `wE · B = B · coxA2`
(`wE_conj_coxA2`), is annihilated by `x⁴ − x³ − 3x² − x + 1` (`wE_poly`) and has determinant `1`.

## §5 — the radius

`wE` has the eigenvector `(ρ_η + 1, 1, ρ_η³ − ρ_η² − 2ρ_η − 1, ρ_η² − 1)` at `ρ_η` (`wE_eigen`).
`PA2 x = (x² − t x + 1)(x² − t' x + 1)` with `t = (1 + √21)/2`, `t' = (1 − √21)/2` (`PA2_factor`);
`ρ_η + ρ_η⁻¹ = t` (`rhoEta_add_inv`), `ρ_η = (t + √(t² − 4))/2` (`rhoEta_closed_form`), and every
complex eigenvalue of `wE` has norm at most `ρ_η` (`wE_spectral_bound`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.CommutativeReadoutKeepsOnlyTheAspect
import RET.Convergence.TheHurwitzUnitsAreTheNormFourVectors
import RET.Convergence.TheOverExtensionPolynomialsAreTheirDiagramsCoxeterPolynomials

set_option linter.unusedVariables false

namespace RET.Convergence.TheAspectsSliceIsTheEisensteinLattice

open Matrix
open RET.Neuro.BinaryTetrahedralUnits
open RET.Neuro.TwoTGateWidths (order)
open RET.Neuro.ArborCarriesOnlyTheAspect (aspect aspect_hom)
open RET.Convergence.TheHurwitzUnitsSplitOverTheAspect (omega omegaPow)
open RET.Convergence.TheHurwitzUnitsAreTheNormFourVectors (units_are_the_norm_four_vectors rawMul)
open RET.Convergence.TheEvenPartIsAQuaternionAlgebra (normC)
open RET.Convergence.TheGaussianLevelsCoxeterElementTurnsByTwoPlusRootThree
  (refl det_refl toC quad_root_norm_le pow_mulVec_of_eigen toC_pow toC_one toC_zero toC_sub
   toC_add toC_zsmul)
open RET.Convergence.TheOverExtensionPolynomialsAreTheirDiagramsCoxeterPolynomials (coxA2)
open RET.Convergence.GPlusPlusCascadeDoubling (A2pp)
open RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade
  (PA2 rhoEta rhoEta_exists rhoEta_mem)

/-! ## §1 — the two slices of the units -/

/-- The six units `±1, ±ω, ±ω²`, in doubled coordinates. -/
def eisensteinUnits : List HQ :=
  [⟨2, 0, 0, 0⟩, ⟨-2, 0, 0, 0⟩, ⟨-1, 1, 1, 1⟩, ⟨-1, -1, -1, -1⟩, ⟨1, -1, -1, -1⟩, ⟨1, 1, 1, 1⟩]

/-- The four units `±1, ±i`, in doubled coordinates. -/
def gaussianUnitsHQ : List HQ := [⟨2, 0, 0, 0⟩, ⟨-2, 0, 0, 0⟩, ⟨0, 2, 0, 0⟩, ⟨0, -2, 0, 0⟩]

/-- **F — a unit commutes with `omega` exactly when it is one of the six.** -/
theorem commutes_with_omega_iff :
    ∀ x ∈ units, (mul x omega = mul omega x ↔ x ∈ eisensteinUnits) := by decide

/-- **F — a unit commutes with `i` exactly when it is one of the four.** -/
theorem commutes_with_i_iff :
    ∀ x ∈ units, (mul x iU = mul iU x ↔ x ∈ gaussianUnitsHQ) := by decide

/-- The unit `(1 + i + j + k)/2`. -/
def eta6 : HQ := ⟨1, 1, 1, 1⟩

/-- **F — the six are units, closed, commutative, and are the six powers of `eta6`, of order `6`.** -/
theorem eisenstein_slice_cyclic :
    (∀ x ∈ eisensteinUnits, x ∈ units) ∧
    (∀ x ∈ eisensteinUnits, ∀ y ∈ eisensteinUnits, mul x y ∈ eisensteinUnits) ∧
    (∀ x ∈ eisensteinUnits, ∀ y ∈ eisensteinUnits, mul x y = mul y x) ∧
    order eta6 = 6 ∧
    (∀ n : Fin 6, (mul eta6)^[n] one ∈ eisensteinUnits) ∧
    (∀ x ∈ eisensteinUnits, ∃ n : Fin 6, (mul eta6)^[n] one = x) := by
  decide

/-- **F — each of the six is a power of `omega` or `−1` times one.** -/
theorem eisenstein_is_centre_times_section :
    (∀ n : Fin 3, omegaPow n ∈ eisensteinUnits) ∧
    (∀ x ∈ eisensteinUnits, ∃ n : Fin 3, x = omegaPow n ∨ x = mul negOne (omegaPow n)) := by
  decide

/-! ## §2 — what a commutative readout sees of each slice -/

/-- **F — the four Gaussian units are Lipschitz.** -/
theorem gaussian_slice_is_lipschitz : ∀ x ∈ gaussianUnitsHQ, x ∈ lipschitz := by decide

/-- **F — EVERY COMMUTATIVE READOUT IS BLIND ON THE GAUSSIAN SLICE.** -/
theorem readout_blind_on_the_gaussian_slice {M : Type*} [CommGroup M] (φ : HQ → M)
    (hφ : ∀ x ∈ units, ∀ y ∈ units, φ (mul x y) = φ x * φ y) :
    ∀ x ∈ gaussianUnitsHQ, φ x = 1 := fun x hx =>
  RET.Convergence.CommutativeReadoutKeepsOnlyTheAspect.readout_kills_lipschitz φ hφ x
    (gaussian_slice_is_lipschitz x hx)

/-- The aspect read into the cyclic group of order three. -/
def aspectReadout (x : HQ) : Multiplicative (ZMod 3) := Multiplicative.ofAdd ((aspect x : ℤ) : ZMod 3)

/-- **F — the aspect is a commutative readout.** -/
theorem aspectReadout_respects :
    ∀ x ∈ units, ∀ y ∈ units, aspectReadout (mul x y) = aspectReadout x * aspectReadout y := by
  intro x hx y hy
  unfold aspectReadout
  rw [aspect_hom x hx y hy, ← ofAdd_add]
  have h := ZMod.intCast_mod (aspect x + aspect y) 3
  simp only [Nat.cast_ofNat] at h
  rw [h]
  push_cast
  rfl

/-- **F — on the six, the aspect vanishes exactly at `±1` and takes every value `0, 1, 2`.** -/
theorem aspect_on_the_eisenstein_slice :
    (∀ x ∈ eisensteinUnits, (aspect x = 0 ↔ (x = one ∨ x = negOne))) ∧
    (∀ r ∈ ([0, 1, 2] : List ℤ), ∃ x ∈ eisensteinUnits, aspect x = r) := by
  decide

/-- **F — the aspect readout is not the unit at `omega`.** -/
theorem aspectReadout_omega_ne_one : aspectReadout omega ≠ 1 := by
  have h : aspect omega = 2 := by decide
  unfold aspectReadout
  rw [h]
  decide

/-! ## §3 — the slice as a ring -/

/-- `a + b·ω`, in doubled coordinates. -/
def E (a b : ℤ) : HQ := ⟨2 * a - b, b, b, b⟩

theorem E_one : E 1 0 = one := by decide
theorem E_omega : E 0 1 = omega := by decide

theorem half_of_double {X Y : ℤ} (h : X = 2 * Y) : X / 2 = Y := by rw [h]; omega

/-- **F — `(a + bω)(c + dω) = (ac − bd) + (ad + bc − bd)ω`.** -/
theorem E_mul (a b c d : ℤ) :
    mul (E a b) (E c d) = E (a * c - b * d) (a * d + b * c - b * d) := by
  simp only [mul, E, HQ.mk.injEq]
  refine ⟨half_of_double (by ring), half_of_double (by ring), half_of_double (by ring),
    half_of_double (by ring)⟩

/-- The `A₂` Cartan matrix. -/
def gramA2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]

/-- **F — the doubled dot product on the slice is twice the `A₂` Cartan form in the basis `1, ω`.** -/
theorem dot_is_twice_cartan (a b c d : ℤ) :
    ![2 * a - b, b, b, b] ⬝ᵥ ![2 * c - d, d, d, d] = 2 * (![a, b] ⬝ᵥ (gramA2 *ᵥ ![c, d])) := by
  simp [dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, gramA2, mulVec]
  ring

/-- **F — the norm of `a + bω` is `4(a² − ab + b²)` in doubled coordinates.** -/
theorem normC_E (a b : ℤ) : normC ![2 * a - b, b, b, b] = 4 * (a ^ 2 - a * b + b ^ 2) := by
  simp [normC]
  ring

/-- **F — `a + bω` is a unit exactly when it is one of the six.** -/
theorem E_mem_units_iff (a b : ℤ) : E a b ∈ units ↔ E a b ∈ eisensteinUnits := by
  constructor
  · intro h
    have h4 := (units_are_the_norm_four_vectors (2 * a - b) b b b).mpr h
    rw [normC_E] at h4
    have hq : a ^ 2 - a * b + b ^ 2 = 1 := by linarith
    have hb : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * a - b)]
    have ha : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * b - a)]
    have hb1 : -1 ≤ b ∧ b ≤ 1 :=
      ⟨by nlinarith [sq_nonneg (b + 1)], by nlinarith [sq_nonneg (b - 1)]⟩
    have ha1 : -1 ≤ a ∧ a ≤ 1 :=
      ⟨by nlinarith [sq_nonneg (a + 1)], by nlinarith [sq_nonneg (a - 1)]⟩
    obtain ⟨ha1, ha2⟩ := ha1
    obtain ⟨hb1, hb2⟩ := hb1
    interval_cases a <;> interval_cases b <;> simp_all <;> decide
  · intro h
    exact eisenstein_slice_cyclic.1 _ h

/-- **F — among all integer 4-vectors, the unhalved product commutes with `omega` exactly when the
last three coordinates agree.** -/
theorem rawMul_comm_omega_iff (x : HQ) :
    (∀ i, rawMul x omega i = rawMul omega x i) ↔ (x.b = x.c ∧ x.c = x.d) := by
  constructor
  · intro h
    have h1 := h 1
    have h2 := h 2
    simp [rawMul, omega] at h1 h2
    omega
  · rintro ⟨h1, h2⟩ i
    fin_cases i <;> simp [rawMul, omega] <;> omega

/-- **F — and with `iU` exactly when the last two coordinates vanish.** -/
theorem rawMul_comm_i_iff (x : HQ) :
    (∀ i, rawMul x iU i = rawMul iU x i) ↔ (x.c = 0 ∧ x.d = 0) := by
  constructor
  · intro h
    have h2 := h 2
    have h3 := h 3
    simp [rawMul, iU] at h2 h3
    omega
  · rintro ⟨h1, h2⟩ i
    fin_cases i <;> simp [rawMul, iU, h1, h2] <;> ring

/-- **F — a vector with equal last three coordinates and the Hurwitz parity is some `a + bω`.** -/
theorem centralizer_is_E (x : HQ) (h1 : x.b = x.c) (h2 : x.c = x.d) (hp : (x.a - x.b) % 2 = 0) :
    ∃ a b : ℤ, x = E a b := by
  refine ⟨(x.a + x.b) / 2, x.b, ?_⟩
  obtain ⟨xa, xb, xc, xd⟩ := x
  simp only at h1 h2 hp
  simp only [E, HQ.mk.injEq]
  exact ⟨by omega, trivial, by omega, by omega⟩

/-! ## §4 — the affine triangle and the over-extension -/

/-- The three powers of `ω` in `(1, ω)` coordinates. -/
def powCoords : Fin 3 → Fin 2 → ℤ := ![![1, 0], ![0, 1], ![-1, -1]]

/-- **F — the three powers of `ω` are the `E`-images of `omegaPow`, pair by the affine `Â₂` Cartan
matrix, and sum to zero.** -/
theorem powers_are_the_affine_triangle :
    (E 1 0 = omegaPow 0 ∧ E 0 1 = omegaPow 1 ∧ E (-1) (-1) = omegaPow 2) ∧
    Matrix.of (fun i j => powCoords i ⬝ᵥ (gramA2 *ᵥ powCoords j)) =
      !![2, -1, -1; -1, 2, -1; -1, -1, 2] ∧
    (∀ k, powCoords 0 k + powCoords 1 k + powCoords 2 k = 0) := by
  decide

/-- `ℤ[ω] ⊕ U`: the `A₂` form on `1, ω` and the hyperbolic plane on `e₋, δ`. -/
def gramE : Matrix (Fin 4) (Fin 4) ℤ := !![2, -1, 0, 0; -1, 2, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0]

/-- The roots `1`, `ω`, `ω² + δ`, `e₋ − δ`. -/
def rootE : Fin 4 → Fin 4 → ℤ := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![-1, -1, 0, 1], ![0, 0, 1, -1]]

/-- **F — THE GRAM MATRIX OF THE FOUR ROOTS IS `A2pp`.** -/
theorem gram_of_roots_is_A2pp :
    Matrix.of (fun i j => rootE i ⬝ᵥ (gramE *ᵥ rootE j)) = A2pp := by decide

/-- The matrix whose columns are the four roots. -/
def rootBasis : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => rootE j i

/-- **F — the four roots are a `ℤ`-basis of `ℤ[ω] ⊕ U`.** -/
theorem rootBasis_det : rootBasis.det = -1 := by
  rw [Matrix.det_succ_row_zero]
  simp [rootBasis, rootE, Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix]

def sE (i : Fin 4) : Matrix (Fin 4) (Fin 4) ℤ := refl (rootE i) (gramE *ᵥ rootE i)

/-- **F — each reflection preserves `gramE` and is an involution.** -/
theorem reflE_preserve : ∀ i, (sE i)ᵀ * gramE * sE i = gramE ∧ sE i * sE i = 1 := by
  decide +kernel

/-- The product of the four reflections. -/
def wE : Matrix (Fin 4) (Fin 4) ℤ := sE 0 * sE 1 * sE 2 * sE 3

theorem wE_eq : wE = !![1, 0, 0, 1; 1, -1, 0, 0; 0, 0, 0, 1; 1, 1, 1, 1] := by decide +kernel

/-- **F — `wE · B = B · coxA2`**: in the root basis the reflection product is `coxA2`. -/
theorem wE_conj_coxA2 : wE * rootBasis = rootBasis * coxA2 := by decide +kernel

/-- **F — `wE` is annihilated by `x⁴ − x³ − 3x² − x + 1`.** -/
theorem wE_poly : wE ^ 4 - wE ^ 3 - (3 : ℤ) • wE ^ 2 - wE + 1 = 0 := by decide +kernel

/-- **F — `det wE = 1`.** -/
theorem wE_det : wE.det = 1 := by
  have h : ∀ i, (gramE *ᵥ rootE i) ⬝ᵥ rootE i = 2 := by decide +kernel
  unfold wE sE
  rw [det_mul, det_mul, det_mul, det_refl _ _ (h 0), det_refl _ _ (h 1), det_refl _ _ (h 2),
    det_refl _ _ (h 3)]
  norm_num

/-! ## §5 — the radius -/

theorem rhoEta_root : PA2 rhoEta = 0 := rhoEta_exists.choose_spec.2

/-- **F — `wE` has an eigenvector at `ρ_η`.** -/
theorem wE_eigen :
    (wE.map (Int.cast : ℤ → ℝ)) *ᵥ
        ![rhoEta + 1, 1, rhoEta ^ 3 - rhoEta ^ 2 - 2 * rhoEta - 1, rhoEta ^ 2 - 1] =
      rhoEta • ![rhoEta + 1, 1, rhoEta ^ 3 - rhoEta ^ 2 - 2 * rhoEta - 1, rhoEta ^ 2 - 1] := by
  have h := rhoEta_root
  unfold PA2 at h
  rw [wE_eq]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  all_goals first | ring1 | linear_combination -h

/-- `t = (1 + √21)/2`. -/
noncomputable def tPlus : ℝ := (1 + Real.sqrt 21) / 2
/-- `t' = (1 − √21)/2`. -/
noncomputable def tMinus : ℝ := (1 - Real.sqrt 21) / 2

theorem sqrt21_sq : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)

theorem sqrt21_bounds : 4 < Real.sqrt 21 ∧ Real.sqrt 21 < 5 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- **F — `PA2 x = (x² − t x + 1)(x² − t' x + 1)`.** -/
theorem PA2_factor (x : ℝ) : PA2 x = (x ^ 2 - tPlus * x + 1) * (x ^ 2 - tMinus * x + 1) := by
  unfold PA2 tPlus tMinus
  have h := sqrt21_sq
  linear_combination (x ^ 2 / 4) * h

/-- **F — `ρ_η² − t ρ_η + 1 = 0`, i.e. `ρ_η + ρ_η⁻¹ = (1 + √21)/2`.** -/
theorem rhoEta_quadratic : rhoEta ^ 2 - tPlus * rhoEta + 1 = 0 := by
  have h := rhoEta_root
  rw [PA2_factor] at h
  have hm := rhoEta_mem
  have hs := sqrt21_bounds
  have hpos : 0 < rhoEta ^ 2 - tMinus * rhoEta + 1 := by
    unfold tMinus
    nlinarith [hm.1]
  rcases mul_eq_zero.mp h with h1 | h1
  · exact h1
  · linarith

theorem rhoEta_add_inv : rhoEta + rhoEta⁻¹ = (1 + Real.sqrt 21) / 2 := by
  have hq := rhoEta_quadratic
  have hpos : 0 < rhoEta := by linarith [rhoEta_mem.1]
  field_simp
  unfold tPlus at hq
  linarith

/-- **F — `ρ_η = (t + √(t² − 4))/2`.** -/
theorem rhoEta_closed_form : rhoEta = (tPlus + Real.sqrt (tPlus ^ 2 - 4)) / 2 := by
  have hq := rhoEta_quadratic
  have hm := rhoEta_mem
  have hs := sqrt21_bounds
  have ht3 : tPlus < 3 := by unfold tPlus; linarith
  have hd : 0 ≤ 2 * rhoEta - tPlus := by linarith [hm.1]
  have hsq : tPlus ^ 2 - 4 = (2 * rhoEta - tPlus) ^ 2 := by linear_combination (-4) * hq
  rw [hsq, Real.sqrt_sq hd]
  ring

theorem two_le_tPlus : 2 ≤ tPlus := by
  have hs := sqrt21_bounds; unfold tPlus; linarith

/-- **F — a complex root of `x² − t x + 1` with `t² < 4` has norm `1`.** -/
theorem unit_circle_root (t : ℝ) (ht : t ^ 2 < 4) (μ : ℂ) (h : μ ^ 2 - (t : ℂ) * μ + 1 = 0) :
    ‖μ‖ = 1 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [pow_two] at hre him
  have hy : μ.im * (2 * μ.re - t) = 0 := by linarith
  have hx : 2 * μ.re = t := by
    rcases mul_eq_zero.mp hy with h0 | h0
    · rw [h0] at hre
      nlinarith [sq_nonneg (2 * μ.re - t)]
    · linarith
  have hn : ‖μ‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rw [← hx] at hre
    linarith
  have h0 : 0 ≤ ‖μ‖ := norm_nonneg μ
  nlinarith

/-- **F — every complex eigenvalue of `wE` has norm at most `ρ_η`.** -/
theorem wE_spectral_bound (μ : ℂ) (v : Fin 4 → ℂ) (hv : v ≠ 0) (h : toC wE *ᵥ v = μ • v) :
    ‖μ‖ ≤ rhoEta := by
  have hp := congrArg toC wE_poly
  rw [toC_add, toC_sub, toC_sub, toC_sub, toC_zsmul, toC_pow, toC_pow, toC_pow, toC_one,
    toC_zero] at hp
  push_cast at hp
  have hv' : (μ ^ 4 - μ ^ 3 - (3 : ℂ) * μ ^ 2 - μ + 1) • v = 0 := by
    have k := congrArg (fun M => M *ᵥ v) hp
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.zero_mulVec, pow_mulVec_of_eigen _ v μ h 4, pow_mulVec_of_eigen _ v μ h 3,
      pow_mulVec_of_eigen _ v μ h 2, h] at k
    rw [← k]; module
  have hs : μ ^ 4 - μ ^ 3 - (3 : ℂ) * μ ^ 2 - μ + 1 = 0 := by
    rcases smul_eq_zero.mp hv' with h0 | h0
    · exact h0
    · exact absurd h0 hv
  have h21 : ((Real.sqrt 21 : ℝ) : ℂ) ^ 2 = 21 := by
    rw [← Complex.ofReal_pow, sqrt21_sq]; push_cast; ring
  have hfac : (μ ^ 2 - (tPlus : ℂ) * μ + 1) * (μ ^ 2 - (tMinus : ℂ) * μ + 1) = 0 := by
    unfold tPlus tMinus
    push_cast
    linear_combination hs + (-(μ ^ 2) / 4) * h21
  have hm := rhoEta_mem
  rcases mul_eq_zero.mp hfac with h1 | h1
  · rw [rhoEta_closed_form]; exact quad_root_norm_le tPlus two_le_tPlus μ h1
  · have hs := sqrt21_bounds
    have ht : tMinus ^ 2 < 4 := by unfold tMinus; nlinarith
    rw [unit_circle_root tMinus ht μ h1]
    linarith [hm.1]

/-! ## §6 — capstone -/

/-- **F (capstone) — the aspect's slice is the Eisenstein lattice.**
(i) The units commuting with `omega` are the six `±1, ±ω, ±ω²`, the powers of an order-six unit; those
commuting with `i` are the four `±1, ±i`.
(ii) Every commutative readout is the unit on the four; the aspect is a commutative readout, vanishing on
the six exactly at `±1` and taking every value `0, 1, 2` there.
(iii) `a + bω` multiplies as `ℤ[ω]`, its doubled dot product is twice the `A₂` Cartan form, and it is a
unit exactly when it is one of the six.
(iv) The three powers of `ω` pair by the affine `Â₂` matrix and sum to zero; the over-extending roots of
`ℤ[ω] ⊕ U` have Gram matrix `A2pp`, form a `ℤ`-basis, and their reflection product is `coxA2` in that
basis, annihilated by `x⁴ − x³ − 3x² − x + 1`, of determinant `1`.
(v) It has an eigenvector at `ρ_η`, every complex eigenvalue has norm at most `ρ_η`, and
`ρ_η + ρ_η⁻¹ = (1 + √21)/2`. -/
theorem the_aspects_slice_is_the_eisenstein_lattice :
    (∀ x ∈ units, (mul x omega = mul omega x ↔ x ∈ eisensteinUnits)) ∧
    (∀ x ∈ units, (mul x iU = mul iU x ↔ x ∈ gaussianUnitsHQ)) ∧
    order eta6 = 6 ∧
    (∀ {M : Type} [CommGroup M] (φ : HQ → M),
      (∀ x ∈ units, ∀ y ∈ units, φ (mul x y) = φ x * φ y) → ∀ x ∈ gaussianUnitsHQ, φ x = 1) ∧
    (∀ x ∈ units, ∀ y ∈ units, aspectReadout (mul x y) = aspectReadout x * aspectReadout y) ∧
    aspectReadout omega ≠ 1 ∧
    (∀ r ∈ ([0, 1, 2] : List ℤ), ∃ x ∈ eisensteinUnits, aspect x = r) ∧
    (∀ a b c d : ℤ, mul (E a b) (E c d) = E (a * c - b * d) (a * d + b * c - b * d)) ∧
    (∀ a b c d : ℤ,
      ![2 * a - b, b, b, b] ⬝ᵥ ![2 * c - d, d, d, d] = 2 * (![a, b] ⬝ᵥ (gramA2 *ᵥ ![c, d]))) ∧
    (∀ a b : ℤ, E a b ∈ units ↔ E a b ∈ eisensteinUnits) ∧
    Matrix.of (fun i j => powCoords i ⬝ᵥ (gramA2 *ᵥ powCoords j)) =
      !![2, -1, -1; -1, 2, -1; -1, -1, 2] ∧
    Matrix.of (fun i j => rootE i ⬝ᵥ (gramE *ᵥ rootE j)) = A2pp ∧
    rootBasis.det = -1 ∧
    wE * rootBasis = rootBasis * coxA2 ∧
    wE ^ 4 - wE ^ 3 - (3 : ℤ) • wE ^ 2 - wE + 1 = 0 ∧ wE.det = 1 ∧
    (wE.map (Int.cast : ℤ → ℝ)) *ᵥ
        ![rhoEta + 1, 1, rhoEta ^ 3 - rhoEta ^ 2 - 2 * rhoEta - 1, rhoEta ^ 2 - 1] =
      rhoEta • ![rhoEta + 1, 1, rhoEta ^ 3 - rhoEta ^ 2 - 2 * rhoEta - 1, rhoEta ^ 2 - 1] ∧
    (∀ (μ : ℂ) (v : Fin 4 → ℂ), v ≠ 0 → toC wE *ᵥ v = μ • v → ‖μ‖ ≤ rhoEta) ∧
    rhoEta + rhoEta⁻¹ = (1 + Real.sqrt 21) / 2 :=
  ⟨commutes_with_omega_iff, commutes_with_i_iff, eisenstein_slice_cyclic.2.2.2.1,
   fun φ hφ => readout_blind_on_the_gaussian_slice φ hφ, aspectReadout_respects,
   aspectReadout_omega_ne_one, aspect_on_the_eisenstein_slice.2, E_mul, dot_is_twice_cartan,
   E_mem_units_iff, powers_are_the_affine_triangle.2.1, gram_of_roots_is_A2pp, rootBasis_det,
   wE_conj_coxA2, wE_poly, wE_det, wE_eigen, wE_spectral_bound, rhoEta_add_inv⟩

#print axioms commutes_with_omega_iff
#print axioms commutes_with_i_iff
#print axioms eisenstein_slice_cyclic
#print axioms eisenstein_is_centre_times_section
#print axioms gaussian_slice_is_lipschitz
#print axioms readout_blind_on_the_gaussian_slice
#print axioms aspectReadout_respects
#print axioms aspect_on_the_eisenstein_slice
#print axioms aspectReadout_omega_ne_one
#print axioms E_mul
#print axioms dot_is_twice_cartan
#print axioms normC_E
#print axioms E_mem_units_iff
#print axioms rawMul_comm_omega_iff
#print axioms rawMul_comm_i_iff
#print axioms centralizer_is_E
#print axioms powers_are_the_affine_triangle
#print axioms gram_of_roots_is_A2pp
#print axioms rootBasis_det
#print axioms reflE_preserve
#print axioms wE_eq
#print axioms wE_conj_coxA2
#print axioms wE_poly
#print axioms wE_det
#print axioms wE_eigen
#print axioms PA2_factor
#print axioms rhoEta_quadratic
#print axioms rhoEta_add_inv
#print axioms rhoEta_closed_form
#print axioms unit_circle_root
#print axioms wE_spectral_bound
#print axioms the_aspects_slice_is_the_eisenstein_lattice

end RET.Convergence.TheAspectsSliceIsTheEisensteinLattice
