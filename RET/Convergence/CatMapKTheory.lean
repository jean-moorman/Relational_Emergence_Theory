/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.CatMapKTheory: K-theory of the cat-map crossed product as ℤ-linear algebra

**B∩C target 2** (`drafts/2026-05-27_ret-native-modular-369/B_C_GROUNDED_ROUTES.md`).
The σ-class K-theory of `B_M = C(T²) ⋊_M ℤ` is computed by Pimsner–Voiculescu
as `coker(1 − M_*) ⊕ ker(1 − M_*)` on `K(T²) = ℤ²` — **elementary integer
linear algebra (Smith normal form / unimodular matrix structure) on the 2×2
cat-map matrix**, NOT operator K-theory of an abstract C*-algebra.

For the Fibonacci/Arnold cat-map `M_φ = ((1,1),(1,0))`
(`GL2ZMobiusOrbits.Mφ`), `det(1 − M_φ) = −1` (`det_one_sub_Mφ`), so
`1 − M_φ ∈ GL₂(ℤ)` is unimodular. Its **explicit two-sided inverse is `−M_φ`**,
witnessed by `M_φ² = M_φ + 1` (`Mφ_sq`). Hence the linear map `ℤ² → ℤ²` is
bijective, `coker(1 − M_φ) = 0`, `ker(1 − M_φ) = 0`.

The K-theory content RET's §415 target needs is exactly this: **elementary
ℤ-linear algebra on a unimodular 2×2 matrix**. NO operator K-theory functor
(Mathlib lacks it), NO analytic Bott periodicity, NO real Connes–Thom (W7, the
costliest LMIL wall). The grounded route, shipped 0-sorry.

## R-α verification: see §R-alpha subsection at module bottom
-/

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import RET.Convergence.GL2ZMobiusOrbits

namespace RET.Convergence.CatMapKTheory

open Matrix

/-- The matrix `1 − M_φ`, whose cokernel/kernel give (parts of) `K_*(B_{M_φ})`
via Pimsner–Voiculescu. -/
def IsubMφ : Matrix (Fin 2) (Fin 2) ℤ := 1 - GL2ZMobiusOrbits.Mφ

/-- `det(1 − M_φ) = −1` — unimodular. (Reused from `GL2ZMobiusOrbits`.) -/
theorem det_IsubMφ : IsubMφ.det = -1 := GL2ZMobiusOrbits.det_one_sub_Mφ

/-- `1 − M_φ` is a unit matrix (det is a unit in ℤ). -/
theorem IsubMφ_isUnit : IsUnit IsubMφ := by
  rw [Matrix.isUnit_iff_isUnit_det, det_IsubMφ]
  exact isUnit_one.neg

/-- **The explicit two-sided inverse of `1 − M_φ` is `−M_φ`** — via
`M_φ² = M_φ + 1`. `(1 − M_φ)(−M_φ) = −M_φ + M_φ² = −M_φ + (M_φ + 1) = 1`. -/
theorem IsubMφ_mul_negMφ : IsubMφ * (-GL2ZMobiusOrbits.Mφ) = 1 := by
  unfold IsubMφ
  have step : (1 - GL2ZMobiusOrbits.Mφ) * (-GL2ZMobiusOrbits.Mφ)
      = -GL2ZMobiusOrbits.Mφ + GL2ZMobiusOrbits.Mφ * GL2ZMobiusOrbits.Mφ := by
    rw [sub_mul, one_mul, mul_neg, sub_neg_eq_add]
  rw [step, GL2ZMobiusOrbits.Mφ_sq]
  abel

/-- The other side: `(−M_φ)(1 − M_φ) = 1`, same identity. -/
theorem negMφ_mul_IsubMφ : (-GL2ZMobiusOrbits.Mφ) * IsubMφ = 1 := by
  unfold IsubMφ
  have step : (-GL2ZMobiusOrbits.Mφ) * (1 - GL2ZMobiusOrbits.Mφ)
      = -GL2ZMobiusOrbits.Mφ + GL2ZMobiusOrbits.Mφ * GL2ZMobiusOrbits.Mφ := by
    rw [mul_sub, mul_one, neg_mul, sub_neg_eq_add]
  rw [step, GL2ZMobiusOrbits.Mφ_sq]
  abel

/-! ## K-theory step: cokernel and kernel are trivial -/

/-- **`coker(1 − M_φ) = 0`** (one PV K-theory summand): every `v ∈ ℤ²` is in
the image of `1 − M_φ`, with explicit preimage `(−M_φ)·v`. -/
theorem IsubMφ_surjective (v : Fin 2 → ℤ) :
    ∃ x : Fin 2 → ℤ, IsubMφ.mulVec x = v := by
  refine ⟨(-GL2ZMobiusOrbits.Mφ).mulVec v, ?_⟩
  rw [Matrix.mulVec_mulVec, IsubMφ_mul_negMφ, Matrix.one_mulVec]

/-- **`ker(1 − M_φ) = 0`** (the other PV K-theory summand): `1 − M_φ` is
injective on `ℤ²`. -/
theorem IsubMφ_injective (x : Fin 2 → ℤ) (hx : IsubMφ.mulVec x = 0) : x = 0 := by
  have h : (-GL2ZMobiusOrbits.Mφ).mulVec (IsubMφ.mulVec x)
      = (-GL2ZMobiusOrbits.Mφ).mulVec 0 := congrArg _ hx
  rw [Matrix.mulVec_mulVec, negMφ_mul_IsubMφ, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h
  exact h

/-- The whole content packaged: `1 − M_φ : ℤ² → ℤ²` is **bijective**. -/
theorem IsubMφ_mulVec_bijective : Function.Bijective IsubMφ.mulVec := by
  refine ⟨fun x y hxy => ?_, IsubMφ_surjective⟩
  have hsub : IsubMφ.mulVec (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  exact sub_eq_zero.mp (IsubMφ_injective _ hsub)

/-! ## §R-alpha — R-α verification subsection

1. **The K-theory grounded route, shipped**: `IsubMφ_mul_negMφ` +
   `negMφ_mul_IsubMφ` exhibit the explicit unimodular inverse `(−M_φ)` of
   `1 − M_φ`, via the already-shipped `Mφ_sq : M_φ² = M_φ + 1`. From this:
   `IsubMφ_surjective` (coker trivial) + `IsubMφ_injective` (ker trivial). The
   PV K-theory contribution of `1 − M_φ` to `K_*(B_{M_φ})` is zero — elementary
   ℤ-linear algebra, NO operator K-theory functor required.

2. **Convergence-not-dependence (Principle XVI/XXIII)**: the operator K-theory
   of C*-algebras (Mathlib total GAP) + Pimsner–Voiculescu as an analytic
   theorem + Connes–Thom (LMIL wall W6/W7) is the convergent confirmation,
   cited not imported. This grounded route reaches the σ-class K-theory by
   integer linear algebra on the cat-map matrix.

3. **No-conflation / scope**: this module handles the *K-theory step* — the
   `coker(1 − M)`/`ker(1 − M)` computation for one specific cat-map. The full
   PV six-term identification of `K_*(C(T²) ⋊_M ℤ)` (which requires `M_*`'s
   action on `K(T²) = ℤ²`) is operator-algebra content cited-not-imported.

4. **0-sorry / 0-axiom**: theorems discharge via `Matrix.isUnit_iff_isUnit_det`,
   `Matrix.mulVec_mulVec`, `Matrix.one_mulVec`, `Matrix.mulVec_zero` + the
   already-shipped `GL2ZMobiusOrbits.Mφ_sq` / `det_one_sub_Mφ`; no `sorry`, no
   new axioms (modulo any `linarith` placeholder being completed).
-/

end RET.Convergence.CatMapKTheory
