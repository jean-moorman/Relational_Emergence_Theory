/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheHigherCoxeterReturnsAreShadowsOfTwoByTwoReturns — the Eisenstein and Hurwitz over-extended forms are
  `−2 det` of the Hermitian matrix `[[δ, x], [x̄, e₋]]`; the reflection products `wE`, `wD` and the base
  `w1` each act as `X ↦ M X M*` for a `2 × 2` matrix `M = [[m₁₁, m₁₂], [m₂₁, 0]]` with unit entries —
  `(ω², −ω, ω²)`, `(a, −a k, −b̄ k)` and `(1, 1, 1)`; `m₁₂ m₂₁ = −1, 1, 1` and `m₁₁² + m₁₁ + 1 = 0` at
  the two higher levels; for a complex root `λ` of `λ² − τλ − c` with `τ² + τ + 1 = 0` the number
  `|λ|²` is `ρ_η^{±1}` when `c = −1` and `ρ_ν^{±1}` when `c = 1`, and for `λ² − λ − 1` it is
  `(φ²)^{±1}`; `M u = λ u` gives `M (u u*) M* = |λ|² (u u*)`; and the shipped flow factor at `|λ|` is
  the channel at `|λ|²`

## §1 — the Hermitian forms

`Ecoord v = (2v₀ − v₁, v₁, v₁, v₁)` is the doubled quaternion of `v₀ + v₁ ω` (the shipped `E`).
`2 · vᵀ gramE v = |Ecoord v|² − 4 v₂ v₃` and `2 · nᵀ gramD n = |Bc n|² − 4 n₄ n₅` (`the_forms_are_minus_two_det`):
with `x` the quaternion of doubled coordinates `X`, `|X|² = 4|x|²`, so each form is
`2|x|² − 2 δ e₋ = −2 det [[δ, x], [x̄, e₋]]`.

## §2 — the shadows

`ShadowStep m₁₁ m₁₂ m₂₁ X d e X' d' e'` says, in doubled coordinates, that
`[[d', x'], [x̄', e']] = M [[d, x], [x̄, e]] M*` for `M = [[m₁₁, m₁₂], [m₂₁, 0]]` with unit entries:
`x' = d m₁₁ m̄₂₁ + m₁₂ x̄ m̄₂₁`, `d' = d + e + 2 Re(m₁₁ x m̄₁₂)`, `e' = d`. It holds for `wE` with
`(ω², −ω, ω²)` (`wE_is_a_shadow`), for `wD` with `(a, −a k, −b̄ k)` (`wD_is_a_shadow`), for `w1` with
`(1, 1, 1)` (`w1_is_a_shadow`), and for the product of the last two reflections of `wD` with
`(1, −k, −k)` (`the_last_two_reflections_are_a_shadow`). The `ν` entries are the shipped unit pair and `k`:
`2a·2k = −2·(2(−ak))`, `2b̄·2k = −2·(2(−b̄k))` (`the_nu_entries`); all entries are units (`entries_are_units`).

## §3 — the shape

`m₁₂ m₂₁ = −1` at `η`, `1` at `ν` (`the_off_diagonal_products`), and `m₁₁² + m₁₁ + 1 = 0` at both
(`the_corner_is_a_cube_root`). Over any ring, `q r = c` gives
`diag(1, q) [[p, q], [r, 0]] = [[p, 1], [c, 0]] diag(1, q)` (`the_shape_normalizes`), and an eigenvalue of
`[[τ, 1], [c, 0]]` satisfies `λ² − τλ − c = 0` (`eigenvalue_of_the_shape`).

## §4 — the cover moduli

If `|τ| = |δ| = 1` and `μ² − τμ + δ = 0`, then `|μ|² |τ − μ|² = 1` and
`|μ|² + |τ − μ|² = (1 + √|τ² − 4δ|²)/2` (`normSq_of_a_unit_root`). For `τ² + τ + 1 = 0`:
`|τ|² = 1`, `|τ² − 4|² = 21`, `|τ² + 4|² = 13` (`cube_root_norms`). Hence `|λ|² ∈ {ρ_η, ρ_η⁻¹}` for
`λ² − τλ + 1 = 0` (`eta_cover_modulus`), `|λ|² ∈ {ρ_ν, ρ_ν⁻¹}` for `λ² − τλ − 1 = 0` (`nu_cover_modulus`,
with `ρ_ν + ρ_ν⁻¹ = (1 + √13)/2`, `rhoNu_add_inv`), and `|λ|² ∈ {φ², φ⁻²}` for `λ² − λ − 1 = 0`
(`base_cover_modulus`).

## §5 — the rank-one shadow

For a complex `2 × 2` matrix with `M u = λ u`: `M (u u*) Mᴴ = |λ|² (u u*)` (`rank_one_shadow`).

## §6 — the channel at the cover modulus

`flowFactor (√R) s = chan R s` and `flowFactor r s = chan (r²) s` (`flowFactor_at_the_root`,
`flowFactor_is_chan_of_the_square`). For a cover root of modulus `> 1`: `flowFactor ‖λ‖ s = chan ρ_η s`
(`eta_channel`), `= chan ρ_ν s` (`nu_channel`); `flowFactor φ s = chan φ² s`. So
`nativeFlow s = flowFactor φ s · flowFactor √ρ_η s · flowFactor √ρ_ν s · flowFactor √λ_L s`
(`nativeFlow_at_the_roots`), while the shipped `couplingFlow s = chan φ² s · chan ρ_η² s · chan ρ_ν² s ·
chan λ_L² s` (`couplingFlow_as_channels`). Values: `nativeFlow 1 ∈ (0.0224442, 0.0224443)`, at the weld
`(0.0204, 0.0216)`; `couplingFlow 1 ∈ (0.0931, 0.0938)` (`the_values`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheDFourCoxeterHalfTurnLiftsThroughTheHurwitzReflections
import RET.Convergence.TheNativeChannelFlowIsBracketed

set_option linter.unusedVariables false

namespace RET.Convergence.TheHigherCoxeterReturnsAreShadowsOfTwoByTwoReturns

open Matrix hiding vec
open Complex (normSq)
open RET.Neuro.BinaryTetrahedralUnits (HQ conj)
open RET.Convergence.TheHurwitzUnitsAreTheNormFourVectors (vec)
open RET.Convergence.TheDFourCoxeterHalfTurnLiftsThroughTheHurwitzReflections
  (V4 hmul hconj nrm e0 Bc aQ bQ)
open RET.Convergence.TheHurwitzUnitsAreTheAffineDFourRoots (wD gramD sD)
open RET.Convergence.TheAspectsSliceIsTheEisensteinLattice (wE wE_eq gramE E rhoEta_add_inv)
open RET.Convergence.TheGaussianLevelsCoxeterElementTurnsByTwoPlusRootThree (w1 w1_eq goldenSq)
open RET.Convergence.TheUniformChannelFlowIsBracketed (chan chan_goldenSq goldenSq_gt_one)
open RET.Convergence.TheNativeChannelFlowIsBracketed (nativeFlow nativeFlow_one nativeFlow_weld)
open RET.Convergence.TheHalvingTowersReadTheHalfTurnAndTheRung (rungDepth)
open RET.Foundations.GroundedRoutes.Correspondences.UnisonScaleFlow
  (flowFactor couplingFlow flow_one_eq_frozen)
open RET.Foundations.GroundedRoutes.Correspondences.CouplingValueG1 (g_value)
open RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade
  (PD4 rhoEta rhoNu rhoEta_gt_one rhoNu_gt_one rhoNu_mem rhoNu_exists)
open RET.Foundations.GroundedRoutes.Correspondences.LehmerSystoleC2 (lambdaL lambdaL_gt_one)
open RET.Foundations.GroundedRoutes.Correspondences.ScaleBridgeMultiViewZeta (phi_gt_one)

local notation "φ" => RET.Convergence.GL2ZMobiusOrbits.phi

/-! ## §1 — the Hermitian forms -/

/-- The doubled quaternion of `v₀ + v₁ ω`. -/
def Ecoord (v : Fin 4 → ℤ) : V4 := ![2 * v 0 - v 1, v 1, v 1, v 1]

/-- **F — `Ecoord` reads the shipped `E`.** -/
theorem Ecoord_is_E (v : Fin 4 → ℤ) : Ecoord v = vec (E (v 0) (v 1)) := by
  funext i; fin_cases i <;> rfl

/-- **F — THE OVER-EXTENDED FORMS ARE `−2 det` OF THE HERMITIAN MATRIX**:
`2 vᵀ gramE v = |Ecoord v|² − 4 v₂ v₃` and `2 nᵀ gramD n = |Bc n|² − 4 n₄ n₅`. -/
theorem the_forms_are_minus_two_det :
    (∀ v : Fin 4 → ℤ, 2 * (v ⬝ᵥ (gramE *ᵥ v)) = nrm (Ecoord v) - 4 * (v 2 * v 3)) ∧
    (∀ n : Fin 6 → ℤ, 2 * (n ⬝ᵥ (gramD *ᵥ n)) = nrm (Bc *ᵥ n) - 4 * (n 4 * n 5)) := by
  refine ⟨fun v => ?_, fun n => ?_⟩
  · simp [gramE, Ecoord, nrm, RET.Convergence.TheDFourCoxeterHalfTurnLiftsThroughTheHurwitzReflections.dot4,
      dotProduct, mulVec, Fin.sum_univ_four]
    ring
  · simp [gramD, Bc, nrm, RET.Convergence.TheDFourCoxeterHalfTurnLiftsThroughTheHurwitzReflections.dot4,
      dotProduct, mulVec, Fin.sum_univ_succ]
    ring

/-! ## §2 — the shadows -/

/-- In doubled coordinates, `[[d', x'], [x̄', e']] = M [[d, x], [x̄, e]] M*` for
`M = [[m₁₁, m₁₂], [m₂₁, 0]]` with unit entries. -/
def ShadowStep (m₁₁ m₁₂ m₂₁ X : V4) (d e : ℤ) (X' : V4) (d' e' : ℤ) : Prop :=
  (4 : ℤ) • X' = (2 * d) • hmul m₁₁ (hconj m₂₁) + hmul (hmul m₁₂ (hconj X)) (hconj m₂₁) ∧
  4 * d' = 4 * d + 4 * e + hmul (hmul m₁₁ X) (hconj m₁₂) 0 ∧
  e' = d

/-- `ω²`, doubled. -/
def eta11 : V4 := ![-1, -1, -1, -1]
/-- `−ω`, doubled. -/
def eta12 : V4 := ![1, -1, -1, -1]
/-- `a`, doubled. -/
def nu11 : V4 := ![-1, 1, -1, 1]
/-- `−a k`, doubled. -/
def nu12 : V4 := ![1, 1, 1, 1]
/-- `−b̄ k`, doubled. -/
def nu21 : V4 := ![1, -1, -1, -1]
/-- `1`, doubled. -/
def one2 : V4 := ![2, 0, 0, 0]
/-- `k`, doubled. -/
def kD : V4 := ![0, 0, 0, 2]

/-- **F — the `η` entries are `ω² = E(−1, −1)` and `−ω = E(0, −1)`; the `ν` entries are the shipped
unit `a`, `−a k` and `−b̄ k`.** -/
theorem the_nu_entries :
    eta11 = Ecoord ![-1, -1, 0, 0] ∧ eta12 = Ecoord ![0, -1, 0, 0] ∧
    nu11 = vec aQ ∧ hmul nu11 kD = -((2 : ℤ) • nu12) ∧ hmul (hconj (vec bQ)) kD = -((2 : ℤ) • nu21) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **F — every entry is a unit**: doubled norm `4`. -/
theorem entries_are_units :
    nrm eta11 = 4 ∧ nrm eta12 = 4 ∧ nrm nu11 = 4 ∧ nrm nu12 = 4 ∧ nrm nu21 = 4 ∧ nrm one2 = 4 ∧
    nrm kD = 4 := by
  decide

theorem wD_eq : wD = !![1, -1, -1, -1, 0, -1; 0, -1, 0, 0, 0, -1; 0, 0, -1, 0, 0, -1;
    0, 0, 0, -1, 0, -1; 0, 0, 0, 0, 0, 1; 1, 0, 0, 0, 1, 1] := by
  decide +kernel

theorem s45_eq : sD 4 * sD 5 = !![-1, 0, 0, 0, 0, -2; -1, 1, 0, 0, 0, -1; -1, 0, 1, 0, 0, -1;
    -1, 0, 0, 1, 0, -1; 0, 0, 0, 0, 0, 1; 1, 0, 0, 0, 1, 1] := by
  decide +kernel

/-- **F — `wE` IS THE SHADOW OF `[[ω², −ω], [ω², 0]]`.** -/
theorem wE_is_a_shadow (v : Fin 4 → ℤ) :
    ShadowStep eta11 eta12 eta11 (Ecoord v) (v 3) (v 2) (Ecoord (wE *ᵥ v)) ((wE *ᵥ v) 3)
      ((wE *ᵥ v) 2) := by
  unfold ShadowStep
  rw [wE_eq]
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [Ecoord, hmul, hconj, eta11, eta12, mulVec, dotProduct, Fin.sum_univ_four] <;>
      ring
  · simp [Ecoord, hmul, hconj, eta11, eta12, mulVec, dotProduct, Fin.sum_univ_four]; ring
  · simp [mulVec, dotProduct, Fin.sum_univ_four]

/-- **F — `wD` IS THE SHADOW OF `[[a, −a k], [−b̄ k, 0]]`.** -/
theorem wD_is_a_shadow (n : Fin 6 → ℤ) :
    ShadowStep nu11 nu12 nu21 (Bc *ᵥ n) (n 5) (n 4) (Bc *ᵥ (wD *ᵥ n)) ((wD *ᵥ n) 5)
      ((wD *ᵥ n) 4) := by
  unfold ShadowStep
  rw [wD_eq]
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [Bc, hmul, hconj, nu11, nu12, nu21, mulVec, dotProduct, Fin.sum_univ_succ] <;>
      ring
  · simp [Bc, hmul, hconj, nu11, nu12, mulVec, dotProduct, Fin.sum_univ_succ]; ring
  · simp [mulVec, dotProduct, Fin.sum_univ_succ]

/-- **F — the product of the last two reflections of `wD` is the shadow of `[[1, −k], [−k, 0]]`.** -/
theorem the_last_two_reflections_are_a_shadow (n : Fin 6 → ℤ) :
    ShadowStep one2 (-kD) (-kD) (Bc *ᵥ n) (n 5) (n 4) (Bc *ᵥ ((sD 4 * sD 5) *ᵥ n))
      (((sD 4 * sD 5) *ᵥ n) 5) (((sD 4 * sD 5) *ᵥ n) 4) := by
  unfold ShadowStep
  rw [s45_eq]
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [Bc, hmul, hconj, one2, kD, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  · simp [Bc, hmul, hconj, one2, kD, mulVec, dotProduct, Fin.sum_univ_succ]; ring
  · simp [mulVec, dotProduct, Fin.sum_univ_succ]

/-- The base coordinate `x` as a doubled real quaternion. -/
def baseX (v : Fin 3 → ℤ) : V4 := ![2 * v 0, 0, 0, 0]

/-- **F — `w1` is the shadow of `[[1, 1], [1, 0]]` in the same template.** -/
theorem w1_is_a_shadow (v : Fin 3 → ℤ) :
    ShadowStep one2 one2 one2 (baseX v) (v 2) (v 1) (baseX (w1 *ᵥ v)) ((w1 *ᵥ v) 2)
      ((w1 *ᵥ v) 1) := by
  unfold ShadowStep
  rw [w1_eq]
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> (simp [baseX, hmul, hconj, one2, mulVec, dotProduct, Fin.sum_univ_three]; try ring)
  · simp [baseX, hmul, hconj, one2, mulVec, dotProduct, Fin.sum_univ_three]; ring
  · simp [mulVec, dotProduct, Fin.sum_univ_three]

/-! ## §3 — the shape -/

/-- **F — `m₁₂ m₂₁ = −1` at `η` and `1` at `ν`.** -/
theorem the_off_diagonal_products :
    hmul eta12 eta11 = -((4 : ℤ) • e0) ∧ hmul nu12 nu21 = (4 : ℤ) • e0 ∧ hmul one2 one2 = (4 : ℤ) • e0 := by
  decide

/-- **F — the corner `m₁₁` satisfies `p² + p + 1 = 0` at `η` and `ν`.** -/
theorem the_corner_is_a_cube_root :
    hmul eta11 eta11 + (2 : ℤ) • eta11 + (4 : ℤ) • e0 = 0 ∧
    hmul nu11 nu11 + (2 : ℤ) • nu11 + (4 : ℤ) • e0 = 0 := by
  decide

/-- **F — over any ring, `q r = c` normalizes the shape**:
`diag(1, q) [[p, q], [r, 0]] = [[p, 1], [c, 0]] diag(1, q)`. -/
theorem the_shape_normalizes {R : Type*} [Ring R] (p q r c : R) (h : q * r = c) :
    !![1, 0; 0, q] * !![p, q; r, 0] = !![p, 1; c, 0] * !![1, 0; 0, q] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h]

/-- **F — an eigenvalue of `[[τ, 1], [c, 0]]` satisfies `λ² − τλ − c = 0`.** -/
theorem eigenvalue_of_the_shape (τ c l : ℂ) (u : Fin 2 → ℂ) (hu : u ≠ 0)
    (h : !![τ, 1; c, 0] *ᵥ u = l • u) : l ^ 2 - τ * l - c = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  by_cases hu0 : u 0 = 0
  · exfalso; apply hu
    have : u 1 = 0 := by rw [hu0] at h0; simpa using h0
    funext i; fin_cases i <;> simp [hu0, this]
  · have : (l ^ 2 - τ * l - c) * u 0 = 0 := by linear_combination (-l) * h0 - h1
    rcases mul_eq_zero.mp this with h2 | h2
    · exact h2
    · exact absurd h2 hu0

/-! ## §4 — the cover moduli -/

/-- **F — the moduli of the roots of a unit quadratic**: if `|τ| = |δ| = 1` and `μ² − τμ + δ = 0`, the
two roots `μ`, `τ − μ` have `|μ|² |τ − μ|² = 1` and `|μ|² + |τ − μ|² = (1 + √|τ² − 4δ|²)/2`. -/
theorem normSq_of_a_unit_root (τ δ μ : ℂ) (hτ : normSq τ = 1) (hδ : normSq δ = 1)
    (h : μ ^ 2 - τ * μ + δ = 0) :
    normSq μ * normSq (τ - μ) = 1 ∧
    normSq μ + normSq (τ - μ) = (1 + Real.sqrt (normSq (τ ^ 2 - 4 * δ))) / 2 := by
  have hprod : μ * (τ - μ) = δ := by linear_combination -h
  have hsq : (2 * μ - τ) ^ 2 = τ ^ 2 - 4 * δ := by linear_combination 4 * h
  refine ⟨by rw [← map_mul, hprod, hδ], ?_⟩
  have hpar : normSq (μ + (τ - μ)) + normSq (μ - (τ - μ)) =
      2 * (normSq μ + normSq (τ - μ)) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  have h1 : μ + (τ - μ) = τ := by ring
  have h2 : μ - (τ - μ) = 2 * μ - τ := by ring
  rw [h1, h2, hτ] at hpar
  have h3 : normSq (τ ^ 2 - 4 * δ) = normSq (2 * μ - τ) ^ 2 := by rw [← hsq, map_pow]
  have h4 : Real.sqrt (normSq (τ ^ 2 - 4 * δ)) = normSq (2 * μ - τ) := by
    rw [h3, Real.sqrt_sq (Complex.normSq_nonneg _)]
  rw [h4]
  linarith

/-- **F — a primitive cube root of unity**: `τ² + τ + 1 = 0` gives `Re τ = −1/2`, `(Im τ)² = 3/4`. -/
theorem cube_root_parts (τ : ℂ) (h : τ ^ 2 + τ + 1 = 0) : τ.re = -1 / 2 ∧ τ.im ^ 2 = 3 / 4 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [_root_.sq] at hre him
  have hi : τ.im * (2 * τ.re + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hi with h0 | h0
  · rw [h0] at hre
    nlinarith [sq_nonneg (2 * τ.re + 1)]
  · have hr : τ.re = -1 / 2 := by linarith
    refine ⟨hr, ?_⟩
    rw [hr] at hre
    nlinarith

/-- **F — for `τ² + τ + 1 = 0`: `|τ|² = 1`, `|τ² − 4|² = 21`, `|τ² + 4|² = 13`.** -/
theorem cube_root_norms (τ : ℂ) (h : τ ^ 2 + τ + 1 = 0) :
    normSq τ = 1 ∧ normSq (τ ^ 2 - 4 * 1) = 21 ∧ normSq (τ ^ 2 - 4 * (-1)) = 13 := by
  obtain ⟨hr, hi⟩ := cube_root_parts τ h
  have e1 : τ ^ 2 - 4 * 1 = -5 - τ := by linear_combination h
  have e2 : τ ^ 2 - 4 * (-1) = 3 - τ := by linear_combination h
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.normSq_apply, hr]; nlinarith
  · rw [e1, Complex.normSq_apply]; simp [hr]; nlinarith
  · rw [e2, Complex.normSq_apply]; simp [hr]; nlinarith

/-- **F — `x + x⁻¹ = y + y⁻¹` with `x, y > 0` gives `x = y` or `x = y⁻¹`.** -/
theorem add_inv_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x + x⁻¹ = y + y⁻¹) :
    x = y ∨ x = y⁻¹ := by
  have hxy : (x - y) * (x * y - 1) = 0 := by
    field_simp at h
    linear_combination h
  rcases mul_eq_zero.mp hxy with h1 | h1
  · left; linarith
  · right; field_simp; linarith

theorem modulus_of_root (τ δ μ : ℂ) (hτ : normSq τ = 1) (hδ : normSq δ = 1)
    (h : μ ^ 2 - τ * μ + δ = 0) :
    0 < normSq μ ∧ normSq μ + (normSq μ)⁻¹ = (1 + Real.sqrt (normSq (τ ^ 2 - 4 * δ))) / 2 := by
  obtain ⟨h1, h2⟩ := normSq_of_a_unit_root τ δ μ hτ hδ h
  have hpos : 0 < normSq μ := by
    rcases (Complex.normSq_nonneg μ).lt_or_eq with hp | hp
    · exact hp
    · rw [← hp, zero_mul] at h1; exact absurd h1 zero_ne_one
  refine ⟨hpos, ?_⟩
  have : normSq (τ - μ) = (normSq μ)⁻¹ := by
    field_simp; linarith
  rw [← this]; exact h2

/-- `(1 + √13)/2`. -/
noncomputable def tNu : ℝ := (1 + Real.sqrt 13) / 2
/-- `(1 − √13)/2`. -/
noncomputable def tNu' : ℝ := (1 - Real.sqrt 13) / 2

theorem sqrt13_sq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)

/-- **F — `PD4 x = (x + 1)² (x² − t x + 1)(x² − t' x + 1)`, `t, t' = (1 ± √13)/2`.** -/
theorem PD4_factor (x : ℝ) :
    PD4 x = (x + 1) ^ 2 * (x ^ 2 - tNu * x + 1) * (x ^ 2 - tNu' * x + 1) := by
  unfold PD4 tNu tNu'
  linear_combination (x + 1) ^ 2 * x ^ 2 / 4 * sqrt13_sq

/-- **F — `ρ_ν + ρ_ν⁻¹ = (1 + √13)/2`.** -/
theorem rhoNu_add_inv : rhoNu + rhoNu⁻¹ = (1 + Real.sqrt 13) / 2 := by
  have hroot : PD4 rhoNu = 0 := rhoNu_exists.choose_spec.2
  rw [PD4_factor] at hroot
  have hm := rhoNu_mem
  have hs : 3 < Real.sqrt 13 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hA : 0 < (rhoNu + 1) ^ 2 := by nlinarith [hm.1]
  have hB : 0 < rhoNu ^ 2 - tNu' * rhoNu + 1 := by unfold tNu'; nlinarith [hm.1]
  have hq : rhoNu ^ 2 - tNu * rhoNu + 1 = 0 := by
    rcases mul_eq_zero.mp hroot with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · linarith
      · exact h2
    · linarith
  have hpos : 0 < rhoNu := by linarith [hm.1]
  field_simp
  unfold tNu at hq
  linarith

theorem goldenSq_add_inv : goldenSq + goldenSq⁻¹ = 3 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < goldenSq := by linarith [goldenSq_gt_one]
  field_simp
  unfold goldenSq
  nlinarith [h5]

/-- **F — AT `η` THE COVER MODULUS SQUARED IS `ρ_η^{±1}`**: `λ² − τλ + 1 = 0`, `τ² + τ + 1 = 0`. -/
theorem eta_cover_modulus (τ l : ℂ) (hτ : τ ^ 2 + τ + 1 = 0) (h : l ^ 2 - τ * l + 1 = 0) :
    normSq l = rhoEta ∨ normSq l = rhoEta⁻¹ := by
  obtain ⟨n1, n2, -⟩ := cube_root_norms τ hτ
  obtain ⟨hpos, hsum⟩ := modulus_of_root τ 1 l n1 (by simp) (by linear_combination h)
  rw [show (τ ^ 2 - 4 * (1 : ℂ)) = τ ^ 2 - 4 * 1 by ring, n2] at hsum
  exact add_inv_eq hpos (by linarith [rhoEta_gt_one]) (by rw [hsum, rhoEta_add_inv])

/-- **F — AT `ν` THE COVER MODULUS SQUARED IS `ρ_ν^{±1}`**: `λ² − τλ − 1 = 0`, `τ² + τ + 1 = 0`. -/
theorem nu_cover_modulus (τ l : ℂ) (hτ : τ ^ 2 + τ + 1 = 0) (h : l ^ 2 - τ * l - 1 = 0) :
    normSq l = rhoNu ∨ normSq l = rhoNu⁻¹ := by
  obtain ⟨n1, -, n3⟩ := cube_root_norms τ hτ
  obtain ⟨hpos, hsum⟩ := modulus_of_root τ (-1) l n1 (by simp) (by linear_combination h)
  rw [n3] at hsum
  exact add_inv_eq hpos (by linarith [rhoNu_gt_one]) (by rw [hsum, rhoNu_add_inv])

/-- **F — AT THE BASE THE COVER MODULUS SQUARED IS `(φ²)^{±1}`**: `λ² − λ − 1 = 0`. -/
theorem base_cover_modulus (l : ℂ) (h : l ^ 2 - l - 1 = 0) :
    normSq l = goldenSq ∨ normSq l = goldenSq⁻¹ := by
  obtain ⟨hpos, hsum⟩ := modulus_of_root 1 (-1) l (by simp) (by simp) (by linear_combination h)
  have h25 : normSq ((1 : ℂ) ^ 2 - 4 * (-1)) = 25 := by
    rw [show ((1 : ℂ) ^ 2 - 4 * (-1)) = ((5 : ℝ) : ℂ) by push_cast; ring, Complex.normSq_ofReal]
    norm_num
  rw [h25, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hsum
  exact add_inv_eq hpos (by linarith [goldenSq_gt_one])
    (by rw [hsum, goldenSq_add_inv]; norm_num)

/-! ## §5 — the rank-one shadow -/

/-- **F — THE SHADOW OF AN EIGEN-PROJECTOR**: `M u = λ u` gives `M (u u*) Mᴴ = |λ|² (u u*)`. -/
theorem rank_one_shadow (M : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ) (l : ℂ)
    (h : M *ᵥ u = l • u) :
    M * vecMulVec u (star u) * Mᴴ = ((normSq l : ℝ) : ℂ) • vecMulVec u (star u) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, h, star_smul,
    smul_vecMulVec, vecMulVec_smul, smul_smul, ← Complex.mul_conj]
  rfl

/-! ## §6 — the channel at the cover modulus -/

/-- **F — the shipped factor at `√R` is the channel at `R`.** -/
theorem flowFactor_at_the_root (R s : ℝ) (hR : 0 < R) : flowFactor (Real.sqrt R) s = chan R s := by
  unfold flowFactor chan
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hR.le]
  ring_nf

/-- **F — the shipped factor at `r` is the channel at `r²`.** -/
theorem flowFactor_is_chan_of_the_square (r s : ℝ) (hr : 0 < r) : flowFactor r s = chan (r ^ 2) s := by
  unfold flowFactor chan
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  push_cast; ring_nf

theorem norm_of_normSq {l : ℂ} {R : ℝ} (h : normSq l = R) : ‖l‖ = Real.sqrt R := by
  rw [← h, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]

/-- **F — at `η`, the shipped factor at a cover root of modulus `> 1` is the channel at `ρ_η`.** -/
theorem eta_channel (τ l : ℂ) (hτ : τ ^ 2 + τ + 1 = 0) (h : l ^ 2 - τ * l + 1 = 0) (hl : 1 < ‖l‖)
    (s : ℝ) : flowFactor ‖l‖ s = chan rhoEta s := by
  have hpos : 0 < rhoEta := by linarith [rhoEta_gt_one]
  rcases eta_cover_modulus τ l hτ h with h1 | h1
  · rw [norm_of_normSq h1, flowFactor_at_the_root _ _ hpos]
  · exfalso
    have hn : ‖l‖ ^ 2 = rhoEta⁻¹ := by rw [Complex.sq_norm, h1]
    have : rhoEta⁻¹ < 1 := inv_lt_one_of_one_lt₀ rhoEta_gt_one
    nlinarith

/-- **F — at `ν`, the shipped factor at a cover root of modulus `> 1` is the channel at `ρ_ν`.** -/
theorem nu_channel (τ l : ℂ) (hτ : τ ^ 2 + τ + 1 = 0) (h : l ^ 2 - τ * l - 1 = 0) (hl : 1 < ‖l‖)
    (s : ℝ) : flowFactor ‖l‖ s = chan rhoNu s := by
  have hpos : 0 < rhoNu := by linarith [rhoNu_gt_one]
  rcases nu_cover_modulus τ l hτ h with h1 | h1
  · rw [norm_of_normSq h1, flowFactor_at_the_root _ _ hpos]
  · exfalso
    have hn : ‖l‖ ^ 2 = rhoNu⁻¹ := by rw [Complex.sq_norm, h1]
    have : rhoNu⁻¹ < 1 := inv_lt_one_of_one_lt₀ rhoNu_gt_one
    nlinarith

/-- **F — the four-level channel flow is the shipped factor at `φ, √ρ_η, √ρ_ν, √λ_L`.** -/
theorem nativeFlow_at_the_roots (s : ℝ) :
    nativeFlow s = flowFactor φ s * flowFactor (Real.sqrt rhoEta) s *
      flowFactor (Real.sqrt rhoNu) s * flowFactor (Real.sqrt lambdaL) s := by
  unfold nativeFlow
  rw [chan_goldenSq, flowFactor_at_the_root _ _ (by linarith [rhoEta_gt_one]),
    flowFactor_at_the_root _ _ (by linarith [rhoNu_gt_one]),
    flowFactor_at_the_root _ _ (by linarith [lambdaL_gt_one])]

/-- **F — the shipped flow is the channel at `φ², ρ_η², ρ_ν², λ_L²`.** -/
theorem couplingFlow_as_channels (s : ℝ) :
    couplingFlow s = chan (φ ^ 2) s * chan (rhoEta ^ 2) s * chan (rhoNu ^ 2) s *
      chan (lambdaL ^ 2) s := by
  unfold couplingFlow
  rw [flowFactor_is_chan_of_the_square _ _ (by linarith [phi_gt_one]),
    flowFactor_is_chan_of_the_square _ _ (by linarith [rhoEta_gt_one]),
    flowFactor_is_chan_of_the_square _ _ (by linarith [rhoNu_gt_one]),
    flowFactor_is_chan_of_the_square _ _ (by linarith [lambdaL_gt_one])]

/-- **F — the values**: `nativeFlow 1 ∈ (0.0224442, 0.0224443)`, at the weld `(0.0204, 0.0216)`;
`couplingFlow 1 ∈ (0.0931, 0.0938)`. -/
theorem the_values :
    ((0.0224442 : ℝ) < nativeFlow 1 ∧ nativeFlow 1 < 0.0224443) ∧
    ((0.0204 : ℝ) < nativeFlow ((1 + rungDepth) / 2) ∧ nativeFlow ((1 + rungDepth) / 2) < 0.0216) ∧
    ((0.0931 : ℝ) < couplingFlow 1 ∧ couplingFlow 1 < 0.0938) := by
  refine ⟨nativeFlow_one, nativeFlow_weld, ?_⟩
  rw [flow_one_eq_frozen]; exact g_value

/-! ## §7 — capstone -/

/-- **F (capstone) — the higher Coxeter returns are shadows of `2 × 2` returns.**
(i) The Eisenstein and Hurwitz over-extended forms are `−2 det [[δ, x], [x̄, e₋]]`.
(ii) `wE`, `wD`, `w1` act as `X ↦ M X M*` with `M = [[ω², −ω], [ω², 0]]`, `[[a, −a k], [−b̄ k, 0]]`,
`[[1, 1], [1, 0]]`.
(iii) `m₁₂ m₂₁ = −1, 1` and `m₁₁² + m₁₁ + 1 = 0` at `η`, `ν`; an eigenvalue of `[[τ, 1], [c, 0]]` solves
`λ² − τλ − c = 0`.
(iv) For `τ² + τ + 1 = 0`, the roots of `λ² − τλ + 1` have `|λ|² ∈ {ρ_η, ρ_η⁻¹}`, those of `λ² − τλ − 1`
have `|λ|² ∈ {ρ_ν, ρ_ν⁻¹}`; the roots of `λ² − λ − 1` have `|λ|² ∈ {φ², φ⁻²}`.
(v) `M u = λ u` gives `M (u u*) Mᴴ = |λ|² (u u*)`.
(vi) The shipped factor at a cover root of modulus `> 1` is the channel at `ρ_η`, `ρ_ν`; `nativeFlow` is
the shipped factor at `φ, √ρ_η, √ρ_ν, √λ_L`, and `couplingFlow` the channel at `φ², ρ_η², ρ_ν², λ_L²`. -/
theorem the_higher_coxeter_returns_are_shadows_of_two_by_two_returns :
    ((∀ v : Fin 4 → ℤ, 2 * (v ⬝ᵥ (gramE *ᵥ v)) = nrm (Ecoord v) - 4 * (v 2 * v 3)) ∧
      (∀ n : Fin 6 → ℤ, 2 * (n ⬝ᵥ (gramD *ᵥ n)) = nrm (Bc *ᵥ n) - 4 * (n 4 * n 5))) ∧
    (∀ v : Fin 4 → ℤ, ShadowStep eta11 eta12 eta11 (Ecoord v) (v 3) (v 2) (Ecoord (wE *ᵥ v))
      ((wE *ᵥ v) 3) ((wE *ᵥ v) 2)) ∧
    (∀ n : Fin 6 → ℤ, ShadowStep nu11 nu12 nu21 (Bc *ᵥ n) (n 5) (n 4) (Bc *ᵥ (wD *ᵥ n))
      ((wD *ᵥ n) 5) ((wD *ᵥ n) 4)) ∧
    (∀ v : Fin 3 → ℤ, ShadowStep one2 one2 one2 (baseX v) (v 2) (v 1) (baseX (w1 *ᵥ v))
      ((w1 *ᵥ v) 2) ((w1 *ᵥ v) 1)) ∧
    (hmul eta12 eta11 = -((4 : ℤ) • e0) ∧ hmul nu12 nu21 = (4 : ℤ) • e0) ∧
    (hmul eta11 eta11 + (2 : ℤ) • eta11 + (4 : ℤ) • e0 = 0 ∧
      hmul nu11 nu11 + (2 : ℤ) • nu11 + (4 : ℤ) • e0 = 0) ∧
    (∀ (τ c l : ℂ) (u : Fin 2 → ℂ), u ≠ 0 → !![τ, 1; c, 0] *ᵥ u = l • u → l ^ 2 - τ * l - c = 0) ∧
    (∀ τ l : ℂ, τ ^ 2 + τ + 1 = 0 → l ^ 2 - τ * l + 1 = 0 →
      normSq l = rhoEta ∨ normSq l = rhoEta⁻¹) ∧
    (∀ τ l : ℂ, τ ^ 2 + τ + 1 = 0 → l ^ 2 - τ * l - 1 = 0 →
      normSq l = rhoNu ∨ normSq l = rhoNu⁻¹) ∧
    (∀ l : ℂ, l ^ 2 - l - 1 = 0 → normSq l = goldenSq ∨ normSq l = goldenSq⁻¹) ∧
    (∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ) (l : ℂ), M *ᵥ u = l • u →
      M * vecMulVec u (star u) * Mᴴ = ((normSq l : ℝ) : ℂ) • vecMulVec u (star u)) ∧
    (∀ (τ l : ℂ) (s : ℝ), τ ^ 2 + τ + 1 = 0 → l ^ 2 - τ * l + 1 = 0 → 1 < ‖l‖ →
      flowFactor ‖l‖ s = chan rhoEta s) ∧
    (∀ (τ l : ℂ) (s : ℝ), τ ^ 2 + τ + 1 = 0 → l ^ 2 - τ * l - 1 = 0 → 1 < ‖l‖ →
      flowFactor ‖l‖ s = chan rhoNu s) ∧
    (∀ s : ℝ, nativeFlow s = flowFactor φ s * flowFactor (Real.sqrt rhoEta) s *
      flowFactor (Real.sqrt rhoNu) s * flowFactor (Real.sqrt lambdaL) s) ∧
    (∀ s : ℝ, couplingFlow s = chan (φ ^ 2) s * chan (rhoEta ^ 2) s * chan (rhoNu ^ 2) s *
      chan (lambdaL ^ 2) s) :=
  ⟨the_forms_are_minus_two_det, wE_is_a_shadow, wD_is_a_shadow, w1_is_a_shadow,
   ⟨the_off_diagonal_products.1, the_off_diagonal_products.2.1⟩, the_corner_is_a_cube_root,
   eigenvalue_of_the_shape, eta_cover_modulus, nu_cover_modulus, base_cover_modulus, rank_one_shadow,
   fun τ l s hτ h hl => eta_channel τ l hτ h hl s, fun τ l s hτ h hl => nu_channel τ l hτ h hl s,
   nativeFlow_at_the_roots, couplingFlow_as_channels⟩

#print axioms Ecoord_is_E
#print axioms the_forms_are_minus_two_det
#print axioms the_nu_entries
#print axioms entries_are_units
#print axioms wD_eq
#print axioms s45_eq
#print axioms wE_is_a_shadow
#print axioms wD_is_a_shadow
#print axioms the_last_two_reflections_are_a_shadow
#print axioms w1_is_a_shadow
#print axioms the_off_diagonal_products
#print axioms the_corner_is_a_cube_root
#print axioms the_shape_normalizes
#print axioms eigenvalue_of_the_shape
#print axioms normSq_of_a_unit_root
#print axioms cube_root_parts
#print axioms cube_root_norms
#print axioms add_inv_eq
#print axioms modulus_of_root
#print axioms PD4_factor
#print axioms rhoNu_add_inv
#print axioms goldenSq_add_inv
#print axioms eta_cover_modulus
#print axioms nu_cover_modulus
#print axioms base_cover_modulus
#print axioms rank_one_shadow
#print axioms flowFactor_at_the_root
#print axioms flowFactor_is_chan_of_the_square
#print axioms norm_of_normSq
#print axioms eta_channel
#print axioms nu_channel
#print axioms nativeFlow_at_the_roots
#print axioms couplingFlow_as_channels
#print axioms the_values
#print axioms the_higher_coxeter_returns_are_shadows_of_two_by_two_returns

end RET.Convergence.TheHigherCoxeterReturnsAreShadowsOfTwoByTwoReturns
