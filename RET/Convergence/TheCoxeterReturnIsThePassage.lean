/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCoxeterReturnIsThePassage — the base level's over-extension Coxeter element fixes the line of
  `(1, 2, −2)` with sign `−1` and acts on the sublattice spanned by `(1, 0, 1)`, `(0, 1, 1)`, where the
  form is `2(a² − ab − b²)`, by exactly `Mφ² = [[2,1],[1,1]]`; the leg `Mφ` negates that form while
  `Mφ²` preserves it; every level's reflection product preserves its form; and no real linear map
  negates the `A1pp`, `A2pp`, `D4pp` or `T(2,3,7)` form

## §1 — the base Coxeter element on its Salem sublattice

With `P` the matrix of columns `u₁ = (1,0,1)`, `u₂ = (0,1,1)`, `v = (1,2,−2)`:
`w1 · P = P · (Mφ² ⊕ (−1))` (`w1_splits`) and `Pᵀ · gram1 · P = Q ⊕ (10)` with `Q = [[2,−1],[−1,−2]]`
(`gram1_splits`); `det P = −5` (`P_det`). So `w1` acts on the sublattice `ℤu₁ + ℤu₂`, of form
`2(a² − ab − b²)` (`Q_form`), exactly as `Mφ · Mφ`.

## §2 — the leg and the passage on that sublattice

`Mφᵀ Q Mφ = −Q` and `(Mφ Mφ)ᵀ Q (Mφ Mφ) = Q` (`leg_negates_passage_preserves`): the leg reverses the
form, the passage keeps it. A map that both keeps and reverses `Q` would make `Q = 0`, so no
form-preserving map is a form-reversing one (`isometry_is_not_a_leg`).

## §3 — every reflection product preserves its form

`w1`, the Eisenstein over-extension's `wE`, the Hurwitz over-extension's `wD` and `coxE10` each preserve
their Gram matrices (`coxeter_elements_preserve_their_forms`).

## §4 — no form-negating map on the over-extended forms

If an `n × n` real form `G` has an `n × k` matrix `M` with `n < 2k` and `Mᵀ G M` positive definite, no
real `L` satisfies `Lᵀ G L = −G` (`no_form_negating_map`): the `2k` columns of `M` and `L M` are
dependent, and a vector in both spans would have form value both `≥ 0` and `≤ 0`. Instances: `A1pp`
(nodes `0, 2`), `A2pp` (nodes `0, 1, 3`), `D4pp` (nodes `1, 2, 3, 4`) and `cartanE10` (nodes
`1, 2, 3, 5, 6, 8, 9`) (`no_leg_on_the_over_extended_forms`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheHurwitzUnitsAreTheAffineDFourRoots
import RET.Convergence.GL2ZMobiusOrbits

set_option linter.unusedVariables false

namespace RET.Convergence.TheCoxeterReturnIsThePassage

open Matrix
open RET.Convergence.GL2ZMobiusOrbits (Mφ det_Mφ Mφ_sq_explicit)
open RET.Convergence.TheGaussianLevelsCoxeterElementTurnsByTwoPlusRootThree (w1 gram1)
open RET.Convergence.TheAspectsSliceIsTheEisensteinLattice (wE gramE)
open RET.Convergence.TheHurwitzUnitsAreTheAffineDFourRoots (wD gramD)
open RET.Convergence.TheOverExtensionPolynomialsAreTheirDiagramsCoxeterPolynomials (coxE10 cartanE10)
open RET.Convergence.GPlusPlusCascadeDoubling (A1pp A2pp D4pp)

/-! ## §1 — the base Coxeter element on its Salem sublattice -/

/-- Columns `(1,0,1)`, `(0,1,1)`, `(1,2,−2)`. -/
def P : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 1; 0, 1, 2; 1, 1, -2]

/-- The form on `ℤu₁ + ℤu₂`. -/
def Q : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, -2]

/-- **F — `w1 · P = P · (Mφ² ⊕ (−1))`.** -/
theorem w1_splits : w1 * P = P * !![2, 1, 0; 1, 1, 0; 0, 0, -1] := by decide +kernel

/-- **F — `Pᵀ · gram1 · P = Q ⊕ (10)`.** -/
theorem gram1_splits : Pᵀ * gram1 * P = !![2, -1, 0; -1, -2, 0; 0, 0, 10] := by decide +kernel

theorem P_det : P.det = -5 := by
  rw [Matrix.det_fin_three]; decide

/-- **F — the form on the sublattice is `2(a² − ab − b²)`.** -/
theorem Q_form (a b : ℤ) : ![a, b] ⬝ᵥ (Q *ᵥ ![a, b]) = 2 * (a ^ 2 - a * b - b ^ 2) := by
  simp [Q, dotProduct, mulVec, Fin.sum_univ_two]; ring

/-- **F — the upper block of `w1` on that sublattice is `Mφ · Mφ`.** -/
theorem the_block_is_the_passage : (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) = Mφ * Mφ :=
  Mφ_sq_explicit.symm

/-! ## §2 — the leg and the passage on that sublattice -/

/-- **F — the leg negates the form and the passage preserves it.** -/
theorem leg_negates_passage_preserves :
    Mφᵀ * Q * Mφ = -Q ∧ (Mφ * Mφ)ᵀ * Q * (Mφ * Mφ) = Q ∧ Mφ.det = -1 := by
  refine ⟨by decide, by decide, det_Mφ⟩

/-- **F — no map both preserves and negates `Q`.** -/
theorem isometry_is_not_a_leg (X : Matrix (Fin 2) (Fin 2) ℤ) (h : Xᵀ * Q * X = Q) :
    Xᵀ * Q * X ≠ -Q := by
  intro h'
  rw [h] at h'
  have := congrFun (congrFun h' 0) 0
  simp [Q] at this

/-! ## §3 — every reflection product preserves its form -/

/-- **F — the four reflection products preserve their forms.** -/
theorem coxeter_elements_preserve_their_forms :
    w1ᵀ * gram1 * w1 = gram1 ∧ wEᵀ * gramE * wE = gramE ∧ wDᵀ * gramD * wD = gramD ∧
    coxE10ᵀ * cartanE10 * coxE10 = cartanE10 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## §4 — no form-negating map on the over-extended forms -/

theorem quad_pullback {n k : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin n) (Fin k) ℝ)
    (a : Fin k → ℝ) : (M *ᵥ a) ⬝ᵥ (G *ᵥ (M *ᵥ a)) = a ⬝ᵥ ((Mᵀ * G * M) *ᵥ a) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec a Mᵀ,
    Matrix.vecMul_transpose]

/-- **F — a form with a positive definite pull-back of more than half its dimension admits no
form-negating linear map.** -/
theorem no_form_negating_map {n k : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin n) (Fin k) ℝ)
    (hk : n < k + k) (hpos : ∀ a : Fin k → ℝ, a ≠ 0 → 0 < a ⬝ᵥ ((Mᵀ * G * M) *ᵥ a))
    (L : Matrix (Fin n) (Fin n) ℝ) (hL : Lᵀ * G * L = -G) : False := by
  have hHL : (L * M)ᵀ * G * (L * M) = -(Mᵀ * G * M) := by
    rw [Matrix.transpose_mul]
    calc Mᵀ * Lᵀ * G * (L * M) = Mᵀ * (Lᵀ * G * L) * M := by simp only [Matrix.mul_assoc]
      _ = -(Mᵀ * G * M) := by rw [hL]; simp [Matrix.mul_neg, Matrix.neg_mul]
  have hnn : ∀ c : Fin k → ℝ, 0 ≤ c ⬝ᵥ ((Mᵀ * G * M) *ᵥ c) := by
    intro c
    by_cases hc : c = 0
    · simp [hc]
    · exact (hpos c hc).le
  let f : Fin k ⊕ Fin k → (Fin n → ℝ) :=
    Sum.elim (fun i r => M r i) (fun i r => (L * M) r i)
  have hnot : ¬ LinearIndependent ℝ f := by
    intro hli
    have h := hli.fintype_card_le_finrank
    simp only [Fintype.card_sum, Fintype.card_fin, Module.finrank_fin_fun] at h
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnot
  set a : Fin k → ℝ := fun j => g (Sum.inl j) with ha
  set b : Fin k → ℝ := fun j => g (Sum.inr j) with hb
  have hsum : M *ᵥ a + (L * M) *ᵥ b = 0 := by
    rw [Fintype.sum_sum_type] at hg
    funext r
    have h := congrFun hg r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr, f,
      Pi.add_apply, Pi.zero_apply] at h
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, a, b]
    rw [← h]
    congr 1 <;> exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have hv : M *ᵥ a = -((L * M) *ᵥ b) := eq_neg_of_add_eq_zero_left hsum
  have hqa := quad_pullback G M a
  have hqb := quad_pullback G (L * M) b
  rw [hHL] at hqb
  rw [hv] at hqa
  have hneg : (-((L * M) *ᵥ b)) ⬝ᵥ (G *ᵥ (-((L * M) *ᵥ b))) =
      ((L * M) *ᵥ b) ⬝ᵥ (G *ᵥ ((L * M) *ᵥ b)) := by
    simp [Matrix.mulVec_neg]
  rw [hneg, hqb] at hqa
  have hb' : b ⬝ᵥ (-(Mᵀ * G * M) *ᵥ b) = -(b ⬝ᵥ ((Mᵀ * G * M) *ᵥ b)) := by
    simp [Matrix.neg_mulVec]
  rw [hb'] at hqa
  have h1 := hnn a
  have h2 := hnn b
  have ha0 : a = 0 := by
    by_contra hne; have := hpos a hne; linarith
  have hb0 : b = 0 := by
    by_contra hne; have := hpos b hne; linarith
  apply hi
  rcases i with j | j
  · exact congrFun ha0 j
  · exact congrFun hb0 j

/-- The real image of an integer matrix. -/
noncomputable def toR {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℝ :=
  A.map (Int.cast : ℤ → ℝ)

theorem toR_pullback {n k : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (M : Matrix (Fin n) (Fin k) ℤ) :
    (toR M)ᵀ * toR G * toR M = toR (Mᵀ * G * M) := by
  unfold toR
  have hc : (Int.cast : ℤ → ℝ) = ⇑(Int.castRingHom ℝ) := rfl
  rw [hc, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]

/-- **F — the integer form of `no_form_negating_map`.** -/
theorem no_form_negating_map_int {n k : ℕ} (G : Matrix (Fin n) (Fin n) ℤ)
    (M : Matrix (Fin n) (Fin k) ℤ) (H : Matrix (Fin k) (Fin k) ℤ) (hH : Mᵀ * G * M = H)
    (hk : n < k + k) (hpos : ∀ a : Fin k → ℝ, a ≠ 0 → 0 < a ⬝ᵥ (toR H *ᵥ a))
    (L : Matrix (Fin n) (Fin n) ℝ) (hL : Lᵀ * toR G * L = -toR G) : False :=
  no_form_negating_map (toR G) (toR M) hk (by rw [toR_pullback, hH]; exact hpos) L hL

theorem vec_eq_zero_of {k : ℕ} (a : Fin k → ℝ) (h : ∀ i, a i = 0) : a = 0 := funext h

/-- Nodes `0, 2` of `A1pp`. -/
def selA1 : Matrix (Fin 3) (Fin 2) ℤ := !![1, 0; 0, 0; 0, 1]
/-- Nodes `0, 1, 3` of `A2pp`. -/
def selA2 : Matrix (Fin 4) (Fin 3) ℤ := !![1, 0, 0; 0, 1, 0; 0, 0, 0; 0, 0, 1]
/-- Nodes `1, 2, 3, 4` of `D4pp`. -/
def selD4 : Matrix (Fin 6) (Fin 4) ℤ :=
  !![0, 0, 0, 0; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0]
/-- Nodes `1, 2, 3, 5, 6, 8, 9` of `cartanE10`. -/
def selE10 : Matrix (Fin 10) (Fin 7) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 1]

def HA1 : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 0, 2]
def HA2 : Matrix (Fin 3) (Fin 3) ℤ := !![2, -1, 0; -1, 2, 0; 0, 0, 2]
def HD4 : Matrix (Fin 4) (Fin 4) ℤ := !![2, 0, 0, 0; 0, 2, 0, 0; 0, 0, 2, 0; 0, 0, 0, 2]
def HE10 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![2, 0, 0, 0, 0, 0, 0; 0, 2, -1, 0, 0, 0, 0; 0, -1, 2, 0, 0, 0, 0; 0, 0, 0, 2, -1, 0, 0;
     0, 0, 0, -1, 2, 0, 0; 0, 0, 0, 0, 0, 2, -1; 0, 0, 0, 0, 0, -1, 2]

theorem pullbacks :
    selA1ᵀ * A1pp * selA1 = HA1 ∧ selA2ᵀ * A2pp * selA2 = HA2 ∧ selD4ᵀ * D4pp * selD4 = HD4 ∧
    selE10ᵀ * cartanE10 * selE10 = HE10 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem HA1_pos (a : Fin 2 → ℝ) (ha : a ≠ 0) : 0 < a ⬝ᵥ (toR HA1 *ᵥ a) := by
  have key : a ⬝ᵥ (toR HA1 *ᵥ a) = 2 * a 0 ^ 2 + 2 * a 1 ^ 2 := by
    simp [toR, HA1, dotProduct, mulVec, Fin.sum_univ_two]; ring
  rw [key]
  by_contra h
  apply ha
  have h0 : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
  have h1 : a 1 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
  exact vec_eq_zero_of a (fun i => by fin_cases i <;> assumption)

theorem HA2_pos (a : Fin 3 → ℝ) (ha : a ≠ 0) : 0 < a ⬝ᵥ (toR HA2 *ᵥ a) := by
  have key : a ⬝ᵥ (toR HA2 *ᵥ a) = (a 0 - a 1) ^ 2 + a 0 ^ 2 + a 1 ^ 2 + 2 * a 2 ^ 2 := by
    simp [toR, HA2, dotProduct, mulVec, Fin.sum_univ_three]; ring
  rw [key]
  by_contra h
  apply ha
  have h0 : a 0 = 0 := by nlinarith [sq_nonneg (a 0 - a 1), sq_nonneg (a 1), sq_nonneg (a 2)]
  have h1 : a 1 = 0 := by nlinarith [sq_nonneg (a 0 - a 1), sq_nonneg (a 0), sq_nonneg (a 2)]
  have h2 : a 2 = 0 := by nlinarith [sq_nonneg (a 0 - a 1), sq_nonneg (a 0), sq_nonneg (a 1)]
  exact vec_eq_zero_of a (fun i => by fin_cases i <;> assumption)

theorem HD4_pos (a : Fin 4 → ℝ) (ha : a ≠ 0) : 0 < a ⬝ᵥ (toR HD4 *ᵥ a) := by
  have key : a ⬝ᵥ (toR HD4 *ᵥ a) = 2 * a 0 ^ 2 + 2 * a 1 ^ 2 + 2 * a 2 ^ 2 + 2 * a 3 ^ 2 := by
    simp [toR, HD4, dotProduct, mulVec, Fin.sum_univ_four]; ring
  rw [key]
  by_contra h
  apply ha
  have s := fun i => sq_nonneg (a i)
  have h0 : a 0 = 0 := by nlinarith [s 0, s 1, s 2, s 3]
  have h1 : a 1 = 0 := by nlinarith [s 0, s 1, s 2, s 3]
  have h2 : a 2 = 0 := by nlinarith [s 0, s 1, s 2, s 3]
  have h3 : a 3 = 0 := by nlinarith [s 0, s 1, s 2, s 3]
  exact vec_eq_zero_of a (fun i => by fin_cases i <;> assumption)

theorem HE10_pos (a : Fin 7 → ℝ) (ha : a ≠ 0) : 0 < a ⬝ᵥ (toR HE10 *ᵥ a) := by
  have key : a ⬝ᵥ (toR HE10 *ᵥ a) = 2 * a 0 ^ 2 + ((a 1 - a 2) ^ 2 + a 1 ^ 2 + a 2 ^ 2) +
      ((a 3 - a 4) ^ 2 + a 3 ^ 2 + a 4 ^ 2) + ((a 5 - a 6) ^ 2 + a 5 ^ 2 + a 6 ^ 2) := by
    simp [toR, HE10, dotProduct, mulVec, Fin.sum_univ_succ]; ring
  rw [key]
  by_contra h
  apply ha
  have s := fun i => sq_nonneg (a i)
  have d1 := sq_nonneg (a 1 - a 2)
  have d2 := sq_nonneg (a 3 - a 4)
  have d3 := sq_nonneg (a 5 - a 6)
  have h0 : a 0 = 0 := by nlinarith [s 0, s 1, s 2, s 3, s 4, s 5, s 6]
  have h1 : a 1 = 0 := by nlinarith [s 0, s 1, s 2, s 3, s 4, s 5, s 6]
  have h2 : a 2 = 0 := by nlinarith [s 0, s 1, s 2, s 3, s 4, s 5, s 6]
  have h3 : a 3 = 0 := by nlinarith [s 0, s 1, s 2, s 3, s 4, s 5, s 6]
  have h4 : a 4 = 0 := by nlinarith [s 0, s 1, s 2, s 3, s 4, s 5, s 6]
  have h5 : a 5 = 0 := by nlinarith [s 0, s 1, s 2, s 3, s 4, s 5, s 6]
  have h6 : a 6 = 0 := by nlinarith [s 0, s 1, s 2, s 3, s 4, s 5, s 6]
  exact vec_eq_zero_of a (fun i => by fin_cases i <;> assumption)

/-- **F — NO REAL LINEAR MAP NEGATES THE `A1pp`, `A2pp`, `D4pp` OR `T(2,3,7)` FORM.** -/
theorem no_leg_on_the_over_extended_forms :
    (∀ L : Matrix (Fin 3) (Fin 3) ℝ, Lᵀ * toR A1pp * L ≠ -toR A1pp) ∧
    (∀ L : Matrix (Fin 4) (Fin 4) ℝ, Lᵀ * toR A2pp * L ≠ -toR A2pp) ∧
    (∀ L : Matrix (Fin 6) (Fin 6) ℝ, Lᵀ * toR D4pp * L ≠ -toR D4pp) ∧
    (∀ L : Matrix (Fin 10) (Fin 10) ℝ, Lᵀ * toR cartanE10 * L ≠ -toR cartanE10) := by
  refine ⟨fun L hL => no_form_negating_map_int A1pp selA1 HA1 pullbacks.1 (by norm_num) HA1_pos L hL,
    fun L hL => no_form_negating_map_int A2pp selA2 HA2 pullbacks.2.1 (by norm_num) HA2_pos L hL,
    fun L hL => no_form_negating_map_int D4pp selD4 HD4 pullbacks.2.2.1 (by norm_num) HD4_pos L hL,
    fun L hL => no_form_negating_map_int cartanE10 selE10 HE10 pullbacks.2.2.2 (by norm_num)
      HE10_pos L hL⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — the Coxeter return is the passage.**
(i) The base Coxeter element `w1` splits as `Mφ · Mφ` on the sublattice `ℤ(1,0,1) + ℤ(0,1,1)`, of form
`Q = [[2,−1],[−1,−2]]`, and `−1` on the line of `(1,2,−2)`.
(ii) On that sublattice the leg `Mφ` (determinant `−1`) negates `Q` and the passage `Mφ · Mφ` preserves
it; no map preserving `Q` negates it.
(iii) The reflection products `w1`, `wE`, `wD`, `coxE10` preserve their forms.
(iv) No real linear map negates the `A1pp`, `A2pp`, `D4pp` or `T(2,3,7)` form. -/
theorem the_coxeter_return_is_the_passage :
    (w1 * P = P * !![2, 1, 0; 1, 1, 0; 0, 0, -1] ∧
      Pᵀ * gram1 * P = !![2, -1, 0; -1, -2, 0; 0, 0, 10] ∧
      (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) = Mφ * Mφ) ∧
    (Mφᵀ * Q * Mφ = -Q ∧ (Mφ * Mφ)ᵀ * Q * (Mφ * Mφ) = Q ∧ Mφ.det = -1) ∧
    (∀ X : Matrix (Fin 2) (Fin 2) ℤ, Xᵀ * Q * X = Q → Xᵀ * Q * X ≠ -Q) ∧
    (w1ᵀ * gram1 * w1 = gram1 ∧ wEᵀ * gramE * wE = gramE ∧ wDᵀ * gramD * wD = gramD ∧
      coxE10ᵀ * cartanE10 * coxE10 = cartanE10) ∧
    ((∀ L : Matrix (Fin 3) (Fin 3) ℝ, Lᵀ * toR A1pp * L ≠ -toR A1pp) ∧
      (∀ L : Matrix (Fin 4) (Fin 4) ℝ, Lᵀ * toR A2pp * L ≠ -toR A2pp) ∧
      (∀ L : Matrix (Fin 6) (Fin 6) ℝ, Lᵀ * toR D4pp * L ≠ -toR D4pp) ∧
      (∀ L : Matrix (Fin 10) (Fin 10) ℝ, Lᵀ * toR cartanE10 * L ≠ -toR cartanE10)) :=
  ⟨⟨w1_splits, gram1_splits, the_block_is_the_passage⟩, leg_negates_passage_preserves,
   isometry_is_not_a_leg, coxeter_elements_preserve_their_forms, no_leg_on_the_over_extended_forms⟩

#print axioms w1_splits
#print axioms gram1_splits
#print axioms P_det
#print axioms Q_form
#print axioms the_block_is_the_passage
#print axioms leg_negates_passage_preserves
#print axioms isometry_is_not_a_leg
#print axioms coxeter_elements_preserve_their_forms
#print axioms quad_pullback
#print axioms no_form_negating_map
#print axioms toR_pullback
#print axioms no_form_negating_map_int
#print axioms pullbacks
#print axioms HA1_pos
#print axioms HA2_pos
#print axioms HD4_pos
#print axioms HE10_pos
#print axioms no_leg_on_the_over_extended_forms
#print axioms the_coxeter_return_is_the_passage

end RET.Convergence.TheCoxeterReturnIsThePassage
