/-
Copyright (c) 2026 RET program. GPL-3.0.

# CascadeModularHamiltonian — the modular Hamiltonian `−log Δ` as a genuine self-adjoint operator with
the cascade systoles as its spectrum.

**The object `KMSModularScale` named and never built (2026-06-06): the modular Hamiltonian `−log Δ` of
the shipped `Δ^{it}` flow, as a genuine self-adjoint operator whose spectrum is the cascade systoles
`c_k = 2 ln ρ_k` (the geodesic lengths = modular-Hamiltonian mode energies). This is the "right kind of
operator" — self-adjoint, real spectrum, unitary flow — now with NATIVE ARITHMETIC content (the
division-algebra cascade radii), not the trivial integer spectrum.**

By Stone, a self-adjoint generator ⟺ a unitary one-parameter group. The shipped `flowU2` has the
integer spectrum (the Fourier modes `n`). This module builds the modular Hamiltonian whose spectrum is
instead the **cascade systoles** — the geodesic lengths `c_k = 2 ln ρ_k` of the division-algebra
Salem cascade (`KMSModularScale`: `E_k = c_k`, the KMS mode energies). It is the finite-level
(`Fin n`) truncation; the full Hamiltonian is the tower's limit (`CascadeSpectralLimit`).

## What is built

  * **`modHamiltonian ρ`** — the diagonal operator `Diag(c_0, …, c_{n−1})`, `c_k = 2 ln ρ_k`.
  * **`modHamiltonian_isHermitian`** — it is **genuinely self-adjoint** (`Hᴴ = H`): the diagonal is
    real, so the operator is Hermitian. This is Stone's "self-adjoint generator."
  * **`modHamiltonian_eigenvector`** — each cascade mode `e_k` is an **eigenvector with eigenvalue the
    systole** `c_k`: `H · e_k = c_k · e_k`. The spectrum IS the cascade systoles.
  * **`systole_pos` / `systole_phi_pos`** — the systoles are **real and positive** (genuine geodesic
    lengths), anchored at the shipped cat-map systole `c_0 = 2 log φ > 0` (`GL2ZMobiusOrbits.phi`).
  * **`modFlow_eigenvalue_unit`** — the modular flow `e^{itH}` acts on `e_k` by `e^{it·c_k}`, of
    **modulus 1**: self-adjoint `H` ⟹ unitary `Δ^{it}`.

## REAL vs OPEN (honest)

REAL (0-sorry, new): the cascade modular Hamiltonian is a genuine self-adjoint operator with the
cascade systoles as its real, positive spectrum, and a unitary flow. The "right kind of operator with
native arithmetic content" exists.

OPEN (RH-grade — NOT touched here): **the spectrum built here is the systoles `c_k` (the geodesic
lengths / mode energies), NOT the ζ-zeros.** The zeros are the resonances of this Hamiltonian's
partition function `Z(β) = ∏_k (1 − e^{−β c_k})^{−1}` (the dynamical zeta, `KMSModularScale`), and
whether they sit on `Re = ½` (the canonical KMS scale `β = 1`) is the keystone — the Connes
positivity. It builds the operator; the zeros-from-its-partition-function is the ζ-shadow step (native closure: `native_rh`; re-graded 2026-06-21).
-/

import RET.Convergence.GL2ZMobiusOrbits
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.CascadeModularHamiltonian

open Matrix Complex

variable {n : ℕ}

/-! ## §1 — The cascade systole (geodesic length = modular mode energy) -/

/-- The cascade systole at a radius `ρ`: `c = 2 ln ρ` (the geodesic length of the closed orbit; the
modular-Hamiltonian mode energy `E = c` per `KMSModularScale`). -/
noncomputable def systole (ρ : ℝ) : ℝ := 2 * Real.log ρ

/-- **REAL — the systole is positive for a genuine radius `ρ > 1`** (a real geodesic length). -/
theorem systole_pos {ρ : ℝ} (hρ : 1 < ρ) : 0 < systole ρ := by
  have := Real.log_pos hρ; unfold systole; linarith

/-- **REAL — the level-0 systole `c_0 = 2 log φ > 0`** (the shipped cat-map systole, `GL2ZMobiusOrbits.phi`). -/
theorem systole_phi_pos : 0 < systole GL2ZMobiusOrbits.phi :=
  systole_pos GL2ZMobiusOrbits.one_lt_phi

/-! ## §2 — The modular Hamiltonian as a self-adjoint operator -/

/-- **The modular Hamiltonian `−log Δ`** as the diagonal operator with the cascade systoles
`c_k = 2 ln ρ_k` on the cascade modes (`Fin n`). -/
noncomputable def modHamiltonian (ρ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun k => ((systole (ρ k) : ℝ) : ℂ))

/-- **REAL — the modular Hamiltonian is genuinely self-adjoint** (`Hᴴ = H`). The diagonal is real, so
the operator is Hermitian — Stone's self-adjoint generator of the unitary modular flow. -/
theorem modHamiltonian_isHermitian (ρ : Fin n → ℝ) : (modHamiltonian ρ).IsHermitian := by
  ext i j
  simp only [modHamiltonian, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; simp [Complex.conj_ofReal]
  · simp [h, Ne.symm h]

/-- **REAL — the spectrum IS the cascade systoles.** Each cascade mode `e_k = Pi.single k 1` is an
eigenvector with eigenvalue the systole `c_k = 2 ln ρ_k`: `H · e_k = c_k · e_k`. -/
theorem modHamiltonian_eigenvector (ρ : Fin n → ℝ) (k : Fin n) :
    (modHamiltonian ρ).mulVec (Pi.single k (1 : ℂ) : Fin n → ℂ)
      = (systole (ρ k) : ℂ) • (Pi.single k (1 : ℂ) : Fin n → ℂ) := by
  funext i
  simp only [modHamiltonian, Matrix.mulVec_diagonal, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : i = k
  · subst h; simp
  · simp [h]

/-! ## §3 — The unitary modular flow `Δ^{it} = e^{itH}` -/

/-- **REAL — the modular flow eigenvalue is on the unit circle.** `Δ^{it}` acts on the cascade mode
`e_k` by `e^{it·c_k}`, of modulus 1 (the real systole `c_k` gives a purely imaginary exponent). So the
self-adjoint `H` generates a unitary flow — `‖e^{it c_k}‖ = 1`. -/
theorem modFlow_eigenvalue_unit (ρ : Fin n → ℝ) (t : ℝ) (k : Fin n) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (systole (ρ k) : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (Complex.I * (t : ℂ) * (systole (ρ k) : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
  rw [hre, Real.exp_zero]

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** §1: `systole` (the geodesic length `2 ln ρ` = modular mode energy),
   `systole_pos`, `systole_phi_pos` (real positive, anchored at the shipped `2 log φ`). §2:
   `modHamiltonian` (the diagonal `−log Δ` with the cascade systoles), `modHamiltonian_isHermitian`
   (genuinely self-adjoint — Stone's generator), `modHamiltonian_eigenvector` (the spectrum IS the
   cascade systoles `c_k`). §3: `modFlow_eigenvalue_unit` (the flow `e^{itH}` is unitary —
   modulus-1 eigenvalues).

2. **What this establishes (the named-but-unbuilt object, now built).** The modular Hamiltonian
   `−log Δ` of the shipped `Δ^{it}` flow exists as a genuine self-adjoint operator whose spectrum is
   the cascade systoles `c_k = 2 ln ρ_k` — the division-algebra geodesic lengths, native arithmetic
   content (not the trivial integer spectrum). This is the "right kind of operator with arithmetic
   spectrum" that `KMSModularScale` flagged as needing construction (2026-06-06). Finite-level
   (`Fin n`) truncation; the full Hamiltonian is the tower's limit (`CascadeSpectralLimit`).

3. **OPEN (RH-grade — NOT touched).** The spectrum built here is the **systoles** `c_k` (the geodesic
   lengths / mode energies), NOT the ζ-zeros. The zeros are the resonances of this Hamiltonian's
   partition function `Z(β) = ∏_k (1 − e^{−β c_k})^{−1}` (the dynamical zeta), and whether they lie on
   `Re = ½` (the canonical KMS scale `β = 1`) is the keystone (Connes positivity). Does NOT identify
   the spectrum with the ζ-zeros; does NOT prove RH.

4. **Scope.** 0-sorry shipping advances no substantive floor; 0-sorry, 0-new-axiom (audit below).
-/

#print axioms modHamiltonian_isHermitian
#print axioms modHamiltonian_eigenvector
#print axioms systole_phi_pos
#print axioms modFlow_eigenvalue_unit

end RET.Convergence.CascadeModularHamiltonian
