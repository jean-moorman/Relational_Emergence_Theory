/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheBaseOverExtensionIsTheSymmetricSquareOfTheArena — the base over-extended lattice `A1 ⊕ U` is the
  lattice of symmetric `2 × 2` integer matrices with the form `−2 det`; its hyperbolic plane is spanned
  by the squares of the two arena registers and its root by their cross term; each of the three simple
  reflections is `X ↦ M X Mᵀ` for an arena map — the mediator exchange `C`, the register exchange `E`,
  and `B` with `C B` the shear `T` — and their product `w1` is `X ↦ Mφ X Mφᵀ`; the eigenlines of `w1` are the squares and the cross
  term of the leg's two eigenlines, the `−1` line is the leg's own form `v ↦ 2 det [v, Mφ v]`, and no
  rational vector on it has the root's norm; on the arena itself the hyperbolic-plane form is
  `det [v, conj v]`, which is minus the isometric part of the square in deck units

## §1 — the symmetric square

`symOf v = [[v₂, v₀], [v₀, v₁]]` on the coordinates of `ℤ³` used by `gram1`. The form of `gram1` is
`−2 det (symOf v)` (`gram1_is_minus_two_det`). For an arena map `M`, `symSq M` is the matrix of
`X ↦ M X Mᵀ` in these coordinates: `symOf (symSq M v) = M (symOf v) Mᵀ` (`symOf_sq`); `symSq` is multiplicative
(`symSq_mul`) and scales the form by `det M ²` (`sq_scales_the_form`).

## §2 — the register squares and the cross term

`tens v w` is the coordinate vector of `v wᵀ + w vᵀ` (`symOf_tens`). With the arena's register
generators `r = (1, 0)`, `d = (0, 1)`: `tens r r = 2 · e₂`, `tens d d = 2 · e₁`, `tens r d = e₀`
(`register_tensors`), so the hyperbolic plane `ℤe₁ + ℤe₂` of `gram1` is spanned by the two register
squares and the root `e₀` is their cross term. Every `tens v v` has form value `0`
(`squares_are_null`).

## §3 — the reflections and the Coxeter element

`sA1 = symSq C`, `sB1 = symSq B`, `sC1 = symSq E` with `C = diag(1, −1)`, `B = [[1,1],[0,−1]]`,
`E = [[0,1],[1,0]]` (`reflections_are_symmetric_squares`); `C B = T = [[1,1],[0,1]]` and `T E = Mφ`
(`the_lifts_compose_to_the_leg`); so `w1 = symSq Mφ` and `w1 w1 = symSq (Mφ Mφ)` (`w1_is_the_square_of_the_leg`).
On the arena lattice `ℤ·rungGen + ℤ·windGen`, complex conjugation — the exchange of the two mediators —
acts by `C` (`conj_acts_by_C`).

## §4 — the eigenlines

Over `ℝ`, `w1 (tens v w) = tens (Mφ v) (Mφ w)` (`w1_on_tensors`). With `Mφ (φ, 1) = φ (φ, 1)` and
`Mφ (ψ, 1) = ψ (ψ, 1)` (`leg_eigen`): `tens (φ,1) (φ,1) = (2φ, 2, 2φ²)` is fixed up to `φ²`, the analogous
vector up to `ψ²`, and `tens (φ,1) (ψ,1) = (1, 2, −2)` up to `φψ = −1` (`w1_eigenlines`).

## §5 — the half-turn line is the leg's form

`symOf (1, 2, −2) = −Q` with `Q = J Mφ − Mφᵀ J` (`half_turn_line_is_the_legs_form`), and
`vᵀ Q v = 2 det [v, Mφ v]` (`Q_is_the_legs_pairing`).

## §6 — the root line is not the half-turn line

No rational `−1` eigenvector of `w1` has form value `2` (`no_rational_half_turn_vector_is_a_root`).
`w1` moves the root line and the hyperbolic plane (`w1_moves_the_root_and_the_plane`), while a
register-diagonal arena map keeps both (`diagonal_maps_keep_the_split`).

## §7 — the hyperbolic plane on the arena

For `z = m·rungGen + n·windGen`, `−Im(z²)/pitch = −2mn = (m,n)ᵀ U (m,n)` with `U = [[0,−1],[−1,0]]`
(`minus_isometric_square_is_U`); `Im(z²) = 0` exactly on the two registers (`square_is_radial_iff`);
`det [v, C v] = vᵀ U v` (`U_is_the_pairing_with_the_conjugate`); `ι (m, n) = (0, n, m)` carries this form
onto `gram1` (`iota_is_isometric`). The integer maps preserving `U` are `±1, ±E` (`isometries_of_U`), so
the passage `Mφ Mφ` does not preserve `U` (`the_passage_moves_U`), while it preserves `Q`.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheHalfTurnsOfTheCoxeterReturns
import RET.Convergence.ArenaIsTheTwoRegisterLattice

set_option linter.unusedVariables false

namespace RET.Convergence.TheBaseOverExtensionIsTheSymmetricSquareOfTheArena

open Matrix
open RET.Convergence.GL2ZMobiusOrbits (Mat Mφ phi psi phi_add_psi phi_mul_psi phi_sq)
open RET.Convergence.TheGaussianLevelsCoxeterElementTurnsByTwoPlusRootThree
  (w1 gram1 sA1 sB1 sC1 w1_eq)
open RET.Convergence.TheCoxeterReturnIsThePassage (Q leg_negates_passage_preserves)
open RET.Convergence.TheHalfTurnsOfTheCoxeterReturns (castR lineB w1_half_turn_line)
open RET.Convergence.ArenaIsTheTwoRegisterLattice (rungGen windGen)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch pitch_pos)

/-! ## §1 — the symmetric square -/

/-- The symmetric matrix of a coordinate vector: `[[v₂, v₀], [v₀, v₁]]`. -/
def symOf (v : Fin 3 → ℤ) : Mat := !![v 2, v 0; v 0, v 1]

/-- The matrix of `X ↦ M X Mᵀ` in the coordinates of `symOf`. -/
def symSq (M : Mat) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![M 0 0 * M 1 1 + M 0 1 * M 1 0, M 0 1 * M 1 1, M 0 0 * M 1 0;
     2 * M 1 0 * M 1 1, M 1 1 ^ 2, M 1 0 ^ 2;
     2 * M 0 0 * M 0 1, M 0 1 ^ 2, M 0 0 ^ 2]

/-- **F — the form of `gram1` is `−2 det`.** -/
theorem gram1_is_minus_two_det (v : Fin 3 → ℤ) : v ⬝ᵥ (gram1 *ᵥ v) = -2 * (symOf v).det := by
  simp [gram1, symOf, Matrix.det_fin_two, dotProduct, mulVec, Fin.sum_univ_three]
  ring

/-- **F — `symSq M` is `X ↦ M X Mᵀ`.** -/
theorem symOf_sq (M : Mat) (v : Fin 3 → ℤ) : symOf (symSq M *ᵥ v) = M * symOf v * Mᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symOf, symSq, Matrix.mul_apply, Fin.sum_univ_two, mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- **F — `symSq` is multiplicative.** -/
theorem symSq_mul (M N : Mat) : symSq (M * N) = symSq M * symSq N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symSq, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

/-- **F — `symSq M` scales the form by `det M ²`.** -/
theorem sq_scales_the_form (M : Mat) : (symSq M)ᵀ * gram1 * symSq M = (M.det ^ 2) • gram1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symSq, gram1, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-! ## §2 — the register squares and the cross term -/

/-- The coordinates of `v wᵀ + w vᵀ`. -/
def tens {R : Type*} [CommRing R] (v w : Fin 2 → R) : Fin 3 → R :=
  ![v 0 * w 1 + v 1 * w 0, 2 * (v 1 * w 1), 2 * (v 0 * w 0)]

/-- **F — `tens v w` is the coordinate vector of `v wᵀ + w vᵀ`.** -/
theorem symOf_tens (v w : Fin 2 → ℤ) :
    symOf (tens v w) = vecMulVec v w + vecMulVec w v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symOf, tens, vecMulVec] <;> ring

/-- The rung generator `(1, 0)` of the arena lattice. -/
def rr : Fin 2 → ℤ := ![1, 0]
/-- The winding generator `(0, 1)` of the arena lattice. -/
def dd : Fin 2 → ℤ := ![0, 1]

/-- **F — the register squares span the hyperbolic plane and the root is their cross term**:
`tens r r = 2 e₂`, `tens d d = 2 e₁`, `tens r d = e₀`. -/
theorem register_tensors :
    tens rr rr = ![0, 0, 2] ∧ tens dd dd = ![0, 2, 0] ∧ tens rr dd = ![1, 0, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — every square `tens v v` is null.** -/
theorem squares_are_null (v : Fin 2 → ℤ) : tens v v ⬝ᵥ (gram1 *ᵥ tens v v) = 0 := by
  simp [tens, gram1, dotProduct, mulVec, Fin.sum_univ_three]
  ring

/-! ## §3 — the reflections and the Coxeter element -/

/-- `diag(1, −1)`. -/
def C : Mat := !![1, 0; 0, -1]
/-- `[[1, 1], [0, −1]]`. -/
def B : Mat := !![1, 1; 0, -1]
/-- The register exchange `[[0, 1], [1, 0]]`. -/
def E : Mat := !![0, 1; 1, 0]
/-- `[[1, 1], [0, 1]]`. -/
def T : Mat := !![1, 1; 0, 1]

/-- **F — THE THREE SIMPLE REFLECTIONS ARE SYMMETRIC SQUARES**: `sA1 = symSq C`, `sB1 = symSq B`,
`sC1 = symSq E`; each of `C`, `B`, `E` squares to `1` and has determinant `−1`. -/
theorem reflections_are_symmetric_squares :
    sA1 = symSq C ∧ sB1 = symSq B ∧ sC1 = symSq E ∧
    C * C = 1 ∧ B * B = 1 ∧ E * E = 1 ∧ C.det = -1 ∧ B.det = -1 ∧ E.det = -1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide, by decide,
    ?_, ?_, ?_⟩ <;> simp [C, B, E, Matrix.det_fin_two]

/-- **F — the lifts compose to the leg**: `C B = T` and `T E = Mφ`. -/
theorem the_lifts_compose_to_the_leg : C * B = T ∧ T * E = Mφ := by
  refine ⟨by decide, by decide⟩

/-- **F — THE BASE COXETER ELEMENT IS THE SYMMETRIC SQUARE OF THE LEG**: `w1 = symSq Mφ`, and
`w1 w1 = symSq (Mφ Mφ)`. -/
theorem w1_is_the_square_of_the_leg : w1 = symSq Mφ ∧ w1 * w1 = symSq (Mφ * Mφ) := by
  have h : w1 = symSq Mφ := by rw [w1_eq]; decide
  exact ⟨h, by rw [symSq_mul, h]⟩

/-- **F — on the arena lattice, the exchange of the two mediators acts by `C`.** -/
theorem conj_acts_by_C (m n : ℤ) :
    (starRingEnd ℂ) ((m : ℂ) * rungGen + (n : ℂ) * windGen) =
      ((C *ᵥ ![m, n]) 0 : ℂ) * rungGen + ((C *ᵥ ![m, n]) 1 : ℂ) * windGen := by
  simp [C, mulVec, dotProduct, Fin.sum_univ_two, rungGen, windGen, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I]

/-! ## §4 — the eigenlines -/

/-- `Mφ` over `ℝ`. -/
noncomputable def MφR : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 0]
/-- `w1` over `ℝ`. -/
noncomputable def w1R : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 1; 0, 0, 1; 2, 1, 1]

theorem w1R_eq : w1R = w1.map (Int.cast : ℤ → ℝ) := by
  rw [w1_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [w1R]

/-- **F — `w1 (tens v w) = tens (Mφ v) (Mφ w)`.** -/
theorem w1_on_tensors (v w : Fin 2 → ℝ) : w1R *ᵥ tens v w = tens (MφR *ᵥ v) (MφR *ᵥ w) := by
  funext i
  fin_cases i <;> simp [w1R, MφR, tens, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] <;>
    ring

/-- **F — the leg's eigenvectors**: `Mφ (φ, 1) = φ (φ, 1)`, `Mφ (ψ, 1) = ψ (ψ, 1)`. -/
theorem leg_eigen : MφR *ᵥ ![phi, 1] = phi • ![phi, 1] ∧ MφR *ᵥ ![psi, 1] = psi • ![psi, 1] := by
  have hψ : psi ^ 2 = psi + 1 := by
    have h1 := phi_add_psi; have h2 := phi_mul_psi
    have : psi = 1 - phi := by linarith
    rw [this]; nlinarith [phi_sq]
  refine ⟨?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    simp [MφR, mulVec, dotProduct, Fin.sum_univ_two] <;> nlinarith [phi_sq, hψ]

/-- **F — THE EIGENLINES OF `w1` ARE THE SQUARES AND THE CROSS TERM OF THE LEG'S EIGENLINES**:
`(2φ, 2, 2φ²)` at `φ²`, `(2ψ, 2, 2ψ²)` at `ψ²`, and `(1, 2, −2) = tens (φ,1) (ψ,1)` at `φψ = −1`. -/
theorem w1_eigenlines :
    tens ![phi, 1] ![phi, 1] = ![2 * phi, 2, 2 * phi ^ 2] ∧
    w1R *ᵥ tens ![phi, 1] ![phi, 1] = phi ^ 2 • tens ![phi, 1] ![phi, 1] ∧
    w1R *ᵥ tens ![psi, 1] ![psi, 1] = psi ^ 2 • tens ![psi, 1] ![psi, 1] ∧
    tens ![phi, 1] ![psi, 1] = ![1, 2, -2] ∧
    w1R *ᵥ tens ![phi, 1] ![psi, 1] = (phi * psi) • tens ![phi, 1] ![psi, 1] ∧ phi * psi = -1 := by
  have hsm : ∀ (a b : ℝ) (v w : Fin 2 → ℝ), tens (a • v) (b • w) = (a * b) • tens v w := by
    intro a b v w; funext i; fin_cases i <;> simp [tens] <;> ring
  obtain ⟨e1, e2⟩ := leg_eigen
  refine ⟨?_, ?_, ?_, ?_, ?_, phi_mul_psi⟩
  · funext i; fin_cases i <;> simp [tens] <;> ring
  · rw [w1_on_tensors, e1, hsm]; ring_nf
  · rw [w1_on_tensors, e2, hsm]; ring_nf
  · funext i; fin_cases i <;> simp [tens]
    · linarith [phi_add_psi]
    · linarith [phi_mul_psi]
  · rw [w1_on_tensors, e1, e2, hsm]

/-! ## §5 — the half-turn line is the leg's form -/

/-- The arena's determinant pairing. -/
def J : Mat := !![0, 1; -1, 0]

/-- **F — THE HALF-TURN LINE IS THE LEG'S FORM**: `symOf (1, 2, −2) = −Q` and `Q = J Mφ − Mφᵀ J`. -/
theorem half_turn_line_is_the_legs_form : symOf ![1, 2, -2] = -Q ∧ Q = J * Mφ - Mφᵀ * J := by
  refine ⟨by decide, by decide⟩

/-- **F — `vᵀ Q v = 2 det [v, Mφ v]`.** -/
theorem Q_is_the_legs_pairing (v : Fin 2 → ℤ) :
    v ⬝ᵥ (Q *ᵥ v) = 2 * (v 0 * (Mφ *ᵥ v) 1 - v 1 * (Mφ *ᵥ v) 0) := by
  simp [Q, Mφ, dotProduct, mulVec, Fin.sum_univ_two]
  ring

/-! ## §6 — the root line is not the half-turn line -/

theorem no_rational_square_five (t : ℚ) : t * t ≠ 5 := by
  intro h
  have hirr : Irrational (Real.sqrt 5) := Nat.Prime.irrational_sqrt (by norm_num)
  apply hirr
  refine ⟨|t|, ?_⟩
  have h' : ((t : ℝ)) ^ 2 = 5 := by exact_mod_cast (by rw [_root_.sq]; exact h)
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, h']

/-- **F — NO RATIONAL `−1` EIGENVECTOR OF `w1` HAS THE ROOT'S NORM `2`.** -/
theorem no_rational_half_turn_vector_is_a_root (x : Fin 3 → ℚ) (hx : castR ℚ w1 *ᵥ x = -x) :
    x ⬝ᵥ (castR ℚ gram1 *ᵥ x) ≠ 2 := by
  obtain ⟨y, rfl⟩ := ((w1_half_turn_line ℚ).1 x).mp hx
  intro h
  have key : (castR ℚ lineB *ᵥ y) ⬝ᵥ (castR ℚ gram1 *ᵥ (castR ℚ lineB *ᵥ y)) = 10 * (y 0) ^ 2 := by
    simp [castR, lineB, gram1, dotProduct, mulVec, Fin.sum_univ_three]
    ring
  rw [key] at h
  exact no_rational_square_five (5 * y 0) (by nlinarith)

/-- **F — `w1` moves the root line and the hyperbolic plane**: `w1 e₀ = (1, 0, 2)` and
`w1 e₁ = (0, 0, 1)`, `w1 e₂ = (1, 1, 1)`. -/
theorem w1_moves_the_root_and_the_plane :
    w1 *ᵥ ![1, 0, 0] = ![1, 0, 2] ∧ w1 *ᵥ ![0, 1, 0] = ![0, 0, 1] ∧
    w1 *ᵥ ![0, 0, 1] = ![1, 1, 1] := by
  rw [w1_eq]; refine ⟨by decide, by decide, by decide⟩

/-- **F — a register-diagonal arena map keeps the root line and the hyperbolic plane.** -/
theorem diagonal_maps_keep_the_split (d₁ d₂ : ℤ) :
    symSq !![d₁, 0; 0, d₂] = !![d₁ * d₂, 0, 0; 0, d₂ ^ 2, 0; 0, 0, d₁ ^ 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [symSq]

/-! ## §7 — the hyperbolic plane on the arena -/

/-- The hyperbolic plane `[[0, −1], [−1, 0]]`. -/
def U : Mat := !![0, -1; -1, 0]

/-- **F — MINUS THE ISOMETRIC PART OF THE SQUARE, IN DECK UNITS, IS THE FORM `U`.** -/
theorem minus_isometric_square_is_U (m n : ℤ) :
    -(((m : ℂ) * rungGen + (n : ℂ) * windGen) ^ 2).im / pitch = -2 * m * n ∧
    ((-2 * m * n : ℤ) : ℝ) = ((![m, n] ⬝ᵥ (U *ᵥ ![m, n]) : ℤ) : ℝ) := by
  have hp : pitch ≠ 0 := pitch_pos.ne'
  constructor
  · simp [rungGen, windGen, _root_.sq, Complex.mul_im, Complex.mul_re]
    field_simp
    ring
  · simp [U, dotProduct, mulVec, Fin.sum_univ_two]; ring

/-- **F — the square of a closure coordinate is radial exactly when the coordinate lies in one
register.** -/
theorem square_is_radial_iff (z : ℂ) : (z ^ 2).im = 0 ↔ z.re = 0 ∨ z.im = 0 := by
  rw [_root_.sq, Complex.mul_im]
  constructor
  · intro h
    have : 2 * (z.re * z.im) = 0 := by linarith
    rcases mul_eq_zero.mp this with h2 | h2
    · norm_num at h2
    · exact mul_eq_zero.mp h2
  · rintro (h | h) <;> simp [h]

/-- **F — `det [v, C v] = vᵀ U v`.** -/
theorem U_is_the_pairing_with_the_conjugate (v : Fin 2 → ℤ) :
    v 0 * (C *ᵥ v) 1 - v 1 * (C *ᵥ v) 0 = v ⬝ᵥ (U *ᵥ v) := by
  simp [C, U, dotProduct, mulVec, Fin.sum_univ_two]; ring

/-- The arena lattice into the diagonal: `(m, n) ↦ (0, n, m)`. -/
def iota (v : Fin 2 → ℤ) : Fin 3 → ℤ := ![0, v 1, v 0]

/-- **F — `ι` carries `U` onto `gram1`, and the registers onto the register squares.** -/
theorem iota_is_isometric (v : Fin 2 → ℤ) :
    iota v ⬝ᵥ (gram1 *ᵥ iota v) = v ⬝ᵥ (U *ᵥ v) ∧ (2 : ℤ) • iota rr = tens rr rr ∧
    (2 : ℤ) • iota dd = tens dd dd := by
  refine ⟨?_, by decide, by decide⟩
  simp [iota, gram1, U, dotProduct, mulVec, Fin.sum_univ_three, Fin.sum_univ_two]; ring

/-- **F — THE INTEGER MAPS PRESERVING `U` ARE `±1` AND `±E`.** -/
theorem isometries_of_U (X : Mat) (h : Xᵀ * U * X = U) : X = 1 ∨ X = -1 ∨ X = E ∨ X = -E := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h11 := congrFun (congrFun h 1) 1
  simp [U, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h11
  have e00 : X 0 0 * X 1 0 = 0 := by linarith
  have e11 : X 0 1 * X 1 1 = 0 := by linarith
  have e01 : X 0 0 * X 1 1 + X 0 1 * X 1 0 = 1 := by linarith
  have hX : X = !![X 0 0, X 0 1; X 1 0, X 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rcases mul_eq_zero.mp e00 with ha | hc
  · rw [ha, zero_mul, zero_add] at e01
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' e01 with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · have hd : X 1 1 = 0 := by rw [hb, one_mul] at e11; exact e11
      right; right; left; rw [hX, ha, hb, hc, hd]; decide
    · have hd : X 1 1 = 0 := by rw [hb] at e11; linarith
      right; right; right; rw [hX, ha, hb, hc, hd]; decide
  · rw [hc, mul_zero, add_zero] at e01
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' e01 with ⟨ha, hd⟩ | ⟨ha, hd⟩
    · have hb : X 0 1 = 0 := by rw [hd, mul_one] at e11; exact e11
      left; rw [hX, ha, hb, hc, hd]; decide
    · have hb : X 0 1 = 0 := by rw [hd] at e11; linarith
      right; left; rw [hX, ha, hb, hc, hd]; decide

/-- **F — the passage does not preserve `U`, and does preserve `Q`.** -/
theorem the_passage_moves_U : (Mφ * Mφ)ᵀ * U * (Mφ * Mφ) ≠ U ∧ (Mφ * Mφ)ᵀ * Q * (Mφ * Mφ) = Q :=
  ⟨by decide, leg_negates_passage_preserves.2.1⟩

/-! ## §8 — capstone -/

/-- **F (capstone) — the base over-extension is the symmetric square of the arena.**
(i) The form of `gram1` is `−2 det` of `symOf`; `symSq M` is `X ↦ M X Mᵀ`, multiplicative, scaling the form
by `det M ²`.
(ii) The register squares are `2 e₂`, `2 e₁` and their cross term is the root `e₀`; every square is null.
(iii) `sA1 = symSq C`, `sB1 = symSq B`, `sC1 = symSq E`; `C B = T`, `T E = Mφ`; `w1 = symSq Mφ`; conjugation acts on
the arena lattice by `C`.
(iv) `w1`'s eigenlines are `tens (φ,1) (φ,1)` at `φ²`, `tens (ψ,1) (ψ,1)` at `ψ²`, and
`tens (φ,1) (ψ,1) = (1, 2, −2)` at `−1`.
(v) `symOf (1, 2, −2) = −Q`, `Q = J Mφ − Mφᵀ J`, `vᵀ Q v = 2 det [v, Mφ v]`.
(vi) No rational `−1` eigenvector of `w1` has form value `2`.
(vii) On the arena, `−Im(z²)/pitch = vᵀ U v = det [v, C v]`; the integer isometries of `U` are `±1, ±E`;
the passage moves `U` and keeps `Q`. -/
theorem the_base_over_extension_is_the_symmetric_square_of_the_arena :
    (∀ v : Fin 3 → ℤ, v ⬝ᵥ (gram1 *ᵥ v) = -2 * (symOf v).det) ∧
    (∀ (M : Mat) (v : Fin 3 → ℤ), symOf (symSq M *ᵥ v) = M * symOf v * Mᵀ) ∧
    (∀ M N : Mat, symSq (M * N) = symSq M * symSq N) ∧
    (∀ M : Mat, (symSq M)ᵀ * gram1 * symSq M = (M.det ^ 2) • gram1) ∧
    (tens rr rr = ![0, 0, 2] ∧ tens dd dd = ![0, 2, 0] ∧ tens rr dd = ![1, 0, 0]) ∧
    (∀ v : Fin 2 → ℤ, tens v v ⬝ᵥ (gram1 *ᵥ tens v v) = 0) ∧
    (sA1 = symSq C ∧ sB1 = symSq B ∧ sC1 = symSq E) ∧ (C * B = T ∧ T * E = Mφ) ∧ w1 = symSq Mφ ∧
    (∀ m n : ℤ, (starRingEnd ℂ) ((m : ℂ) * rungGen + (n : ℂ) * windGen) =
      ((C *ᵥ ![m, n]) 0 : ℂ) * rungGen + ((C *ᵥ ![m, n]) 1 : ℂ) * windGen) ∧
    (w1R *ᵥ tens ![phi, 1] ![phi, 1] = phi ^ 2 • tens ![phi, 1] ![phi, 1] ∧
      w1R *ᵥ tens ![psi, 1] ![psi, 1] = psi ^ 2 • tens ![psi, 1] ![psi, 1] ∧
      tens ![phi, 1] ![psi, 1] = ![1, 2, -2] ∧
      w1R *ᵥ tens ![phi, 1] ![psi, 1] = (phi * psi) • tens ![phi, 1] ![psi, 1]) ∧
    (symOf ![1, 2, -2] = -Q ∧ Q = J * Mφ - Mφᵀ * J) ∧
    (∀ x : Fin 3 → ℚ, castR ℚ w1 *ᵥ x = -x → x ⬝ᵥ (castR ℚ gram1 *ᵥ x) ≠ 2) ∧
    (∀ m n : ℤ, -(((m : ℂ) * rungGen + (n : ℂ) * windGen) ^ 2).im / pitch = -2 * m * n) ∧
    (∀ v : Fin 2 → ℤ, v 0 * (C *ᵥ v) 1 - v 1 * (C *ᵥ v) 0 = v ⬝ᵥ (U *ᵥ v)) ∧
    (∀ X : Mat, Xᵀ * U * X = U → X = 1 ∨ X = -1 ∨ X = E ∨ X = -E) ∧
    ((Mφ * Mφ)ᵀ * U * (Mφ * Mφ) ≠ U ∧ (Mφ * Mφ)ᵀ * Q * (Mφ * Mφ) = Q) :=
  ⟨gram1_is_minus_two_det, symOf_sq, symSq_mul, sq_scales_the_form, register_tensors, squares_are_null,
   ⟨reflections_are_symmetric_squares.1, reflections_are_symmetric_squares.2.1,
    reflections_are_symmetric_squares.2.2.1⟩,
   the_lifts_compose_to_the_leg, w1_is_the_square_of_the_leg.1, conj_acts_by_C,
   ⟨w1_eigenlines.2.1, w1_eigenlines.2.2.1, w1_eigenlines.2.2.2.1, w1_eigenlines.2.2.2.2.1⟩,
   half_turn_line_is_the_legs_form, no_rational_half_turn_vector_is_a_root,
   fun m n => (minus_isometric_square_is_U m n).1, U_is_the_pairing_with_the_conjugate,
   isometries_of_U, the_passage_moves_U⟩

#print axioms gram1_is_minus_two_det
#print axioms symOf_sq
#print axioms symSq_mul
#print axioms sq_scales_the_form
#print axioms symOf_tens
#print axioms register_tensors
#print axioms squares_are_null
#print axioms reflections_are_symmetric_squares
#print axioms the_lifts_compose_to_the_leg
#print axioms w1_is_the_square_of_the_leg
#print axioms conj_acts_by_C
#print axioms w1R_eq
#print axioms w1_on_tensors
#print axioms leg_eigen
#print axioms w1_eigenlines
#print axioms half_turn_line_is_the_legs_form
#print axioms Q_is_the_legs_pairing
#print axioms no_rational_square_five
#print axioms no_rational_half_turn_vector_is_a_root
#print axioms w1_moves_the_root_and_the_plane
#print axioms diagonal_maps_keep_the_split
#print axioms minus_isometric_square_is_U
#print axioms square_is_radial_iff
#print axioms U_is_the_pairing_with_the_conjugate
#print axioms iota_is_isometric
#print axioms isometries_of_U
#print axioms the_passage_moves_U
#print axioms the_base_over_extension_is_the_symmetric_square_of_the_arena

end RET.Convergence.TheBaseOverExtensionIsTheSymmetricSquareOfTheArena
