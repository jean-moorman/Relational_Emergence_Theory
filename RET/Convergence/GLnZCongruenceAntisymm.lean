/-
  RET/Convergence/GLnZCongruenceAntisymm.lean

  The GL_n(ℤ)-by-congruence action on antisymmetric n×n integer matrices —
  the lattice-change-of-basis sub-action of the multidimensional noncommutative
  torus moduli (WSG-geom §74).

  Context (substrate). WSG-geom §74.2(I) supplied, at combinatorial-image grade,
  the GL_n(ℤ)-by-congruence action

      Θ  ↦  transpose(A) · Θ · A,    A ∈ GL_n(ℤ),  Θ ∈ 𝔄_n(ℤ)

  on antisymmetric n×n integer matrices, as the lattice-change-of-basis
  sub-action of the full SO(n,n|ℤ)-fractional-linear Morita-equivalence action
  on multidim NC-torus parameters Θ (Rieffel–Schwarz 1998 "Morita equivalence of
  multidimensional noncommutative tori"). At n = 2, antisymmetric Θ is the scalar
  θ = Θ ⟨0,1⟩, and the n = 2 specialization links to the n = 2 reduction of the
  GL₂(ℤ)-Möbius shipped at `RET/Convergence/GL2ZMobiusOrbits.lean` (WSG-geom
  §72.2(II) + §73 Block 3, M_φ Fibonacci matrix).

  Substrate-of-origin: WSG-geom §74.2(I) (GL_n(ℤ)-by-congruence MulAction on
  antisymmetric Θ + n = 2 reduction to scalar θ) + §74.4 (honest (a)/(c) split —
  this module ships the (a) AFFIRMATIVE sub-action at finite-arithmetic image
  grade); standard math (transpose preserves antisymmetry under congruence;
  Mathlib `Matrix.transpose`, `Matrix.mul`).

  Honest-scope: ships the finite-arithmetic image — the antisymmetric subtype
  `Antisymm n`, the well-definedness of the congruence action (Block 1 + 2),
  the identity and multiplicativity laws (Block 2), and at `n = 2` the
  antisymmetric matrix is determined by its `(0,1)`-entry (Block 3, link to
  `GL2ZMobiusOrbits`). The FULL Morita-equivalence group is `SO(n,n|ℤ)` acting
  by the fractional-linear rule `Θ ↦ (AΘ + B)(CΘ + D)⁻¹` (Rieffel–Schwarz 1998);
  the `GL_n(ℤ)`-by-congruence sub-action shipped here corresponds to the
  diagonal block embedding modulo standard conventions. The full `SO(n,n|ℤ)`
  content and the non-degeneracy locus for `(CΘ + D)⁻¹` are out-of-vein per
  WSG-geom §71.1(A), routed to WS17 via `Q-WSG-geom.102`, and stay RED
  (not formalized here).
-/

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace RET.Convergence.GLnZCongruenceAntisymm

open Matrix

/-! ### Block 1 — antisymmetric n×n integer matrices

`Antisymm n` is the subtype of n×n integer matrices Θ with `Θ.transpose = -Θ`.
This is the discrete moduli space `𝔄_n(ℤ)` of WSG-geom §74.2(I): an
`n(n−1)/2`-dimensional integer lattice (in the n×n matrix space) on which
`GL_n(ℤ)` acts by congruence. -/

/-- The subtype of antisymmetric n×n integer matrices: `Θ.transpose = -Θ`. -/
abbrev Antisymm (n : ℕ) : Type :=
  { Θ : Matrix (Fin n) (Fin n) ℤ // Matrix.transpose Θ = -Θ }

/-- The defining identity unpacked. -/
theorem Antisymm.transpose_eq_neg {n : ℕ} (Θ : Antisymm n) :
    Matrix.transpose Θ.val = -Θ.val := Θ.property

/-! ### Block 2 — the `A.transpose * Θ * A` action preserves antisymmetry, with monoid laws

For any integer matrix `A` and antisymmetric `Θ`, the congruence `A.transpose * Θ * A` is
again antisymmetric. Identity acts trivially and the action is multiplicative
in `A` (with the right convention `(A · B)·Θ = B·(A·Θ)` matching the congruence
rule). This is the well-definedness + monoid-law content of WSG-geom §74.4(a). -/

/-- **Congruence preserves antisymmetry.** If `Θ.transpose = -Θ` then
`(A.transpose * Θ * A).transpose = -(A.transpose * Θ * A)`.

  Computation: `(Aᵀ · Θ · A)ᵀ = Aᵀ · Θᵀ · (Aᵀ)ᵀ = Aᵀ · (-Θ) · A = -(Aᵀ · Θ · A)`. -/
theorem congr_antisymm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (Θ : Matrix (Fin n) (Fin n) ℤ) (hΘ : Matrix.transpose Θ = -Θ) :
    Matrix.transpose (Matrix.transpose A * Θ * A) = -(Matrix.transpose A * Θ * A) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hΘ,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

/-- The congruence action on `Antisymm n`: `Θ ↦ A.transpose * Θ * A` (any integer
`A`; we use this for `A ∈ GL_n(ℤ)`, but the well-definedness needs no
invertibility). -/
def conj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (Θ : Antisymm n) : Antisymm n :=
  ⟨Matrix.transpose A * Θ.val * A, congr_antisymm A Θ.val Θ.property⟩

@[simp] theorem conj_val {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (Θ : Antisymm n) :
    (conj A Θ).val = Matrix.transpose A * Θ.val * A := rfl

/-- Identity acts trivially: `1.transpose * Θ * 1 = Θ`. -/
theorem conj_one {n : ℕ} (Θ : Antisymm n) :
    conj (1 : Matrix (Fin n) (Fin n) ℤ) Θ = Θ := by
  apply Subtype.ext
  simp [conj]

/-- Multiplicativity (right convention): `((A · B).transpose · Θ · (A · B)) =
B.transpose · (A.transpose · Θ · A) · B`, i.e. `conj (A * B) Θ = conj B (conj A Θ)`. -/
theorem conj_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) (Θ : Antisymm n) :
    conj (A * B) Θ = conj B (conj A Θ) := by
  apply Subtype.ext
  simp [conj, Matrix.transpose_mul, Matrix.mul_assoc]

/-! ### Block 3 — the n = 2 reduction: antisymmetric 2×2 is the scalar θ = Θ⟨0,1⟩

At `n = 2`, an antisymmetric `Θ : Matrix (Fin 2) (Fin 2) ℤ` has `Θ ⟨0,0⟩ = 0`,
`Θ ⟨1,1⟩ = 0`, and `Θ ⟨1,0⟩ = -Θ ⟨0,1⟩`. The single integer entry `Θ ⟨0,1⟩` is
the discrete analog of the §72.2 `θ`-line scalar. This block ships the explicit
identification — the n = 2 specialization linking this module to
`RET/Convergence/GL2ZMobiusOrbits.lean` (WSG-geom §72.2(II) + §73 M_φ).

Honest-scope: this is the *discrete* moduli (integer Θ); the `GL2ZMobiusOrbits`
substrate operates on the real θ-line. The link at finite-arithmetic image grade
is the scalar identification below; the rationality-type stratification (rational
single-orbit; real-quadratic countably-many; generic uncountably-many) is the
§72.2(III) extension to ℝ, not formalized here. -/

/-- At `n = 2`, the diagonal entries of an antisymmetric integer matrix are zero. -/
theorem diag_zero_of_antisymm (Θ : Antisymm 2) (i : Fin 2) : Θ.val i i = 0 := by
  have h := Θ.property
  have h1 : (Matrix.transpose Θ.val) i i = (-Θ.val) i i := by rw [h]
  simp [Matrix.transpose_apply, Matrix.neg_apply] at h1
  linarith

/-- At `n = 2`, the `(1,0)`-entry is the negative of the `(0,1)`-entry. -/
theorem skew_off_diag (Θ : Antisymm 2) : Θ.val 1 0 = -Θ.val 0 1 := by
  have h := Θ.property
  have h1 : (Matrix.transpose Θ.val) 0 1 = (-Θ.val) 0 1 := by rw [h]
  simpa [Matrix.transpose_apply, Matrix.neg_apply] using h1

/-- The "theta scalar" at `n = 2`: the `(0,1)`-entry. -/
def theta (Θ : Antisymm 2) : ℤ := Θ.val 0 1

/-- The explicit normal form of an antisymmetric 2×2 integer matrix: it is the
matrix `!![0, θ; -θ, 0]` where `θ = Θ ⟨0,1⟩`. -/
theorem antisymm_two_normal_form (Θ : Antisymm 2) :
    Θ.val = !![0, theta Θ; -theta Θ, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [theta, diag_zero_of_antisymm, skew_off_diag]

/-- For any integer `θ`, the matrix `!![0, θ; -θ, 0]` is antisymmetric. This is
the canonical lift `ℤ → Antisymm 2` matching the §72.2 θ-line at the discrete
sub-lattice. -/
theorem mk_antisymm_two (θ : ℤ) :
    Matrix.transpose (!![0, θ; -θ, 0] : Matrix (Fin 2) (Fin 2) ℤ)
      = -(!![0, θ; -θ, 0] : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The discrete scalar lift: `θ ∈ ℤ ↦ !![0, θ; -θ, 0] ∈ Antisymm 2`. -/
def ofTheta (θ : ℤ) : Antisymm 2 :=
  ⟨!![0, θ; -θ, 0], mk_antisymm_two θ⟩

@[simp] theorem theta_ofTheta (θ : ℤ) : theta (ofTheta θ) = θ := by
  simp [theta, ofTheta]

end RET.Convergence.GLnZCongruenceAntisymm
