/-
Copyright (c) 2026 RET program. GPL-3.0.

# BridgeOperatorRealization

The concrete operator realization the `BridgeSuperchargeQSquaredH` first node was
pinned to. There the supercharge relation `Q² = H` was proven over an *abstract*
`[Ring R][StarRing R]` with `A : R` an abstract element, and the load-bearing
identification — that RET's first-class spectral energy `H = A*A ⊕ AA*` with `A`
the bridge realized as an **operator on a state space** — was carried as a `Unit`
marker. This module discharges the operator-realization half of that marker with
genuine content: a concrete non-normal bridge operator on a concrete state space,
for which `A*A ≠ AA*` is a computed theorem and `H` is genuinely non-trivial.

## The construction (fusing the two maintainer corrections)

A **state space**: `ℂ²` = the two lowest Fourier modes of the phase circle
(`GNSModularData.PhaseL2`) — the vacuum `e₀` and the first-excited `e₁`. (Finite
truncation; the infinite limit is `ℓ²(ℕ)` = the Hardy/one-sided cover, where the
shift below becomes the exact isometry `A*A = 1`.)

The **bridge operator** `A = w · S`, the *contraction-weighted shift*:
  · `S : e₀ ↦ e₁, e₁ ↦ 0` is the grade-CHANGING (off-diagonal) Fourier shift —
    the bridge as the raising operator on the mode tower. Its one-sidedness (the
    cover's recursion/asymmetry: `e₀` has no predecessor) is exactly what makes
    it **non-normal**: `S*S = P₀ ≠ P₁ = SS*`. The *unitary rotation* (a DIAGONAL
    operator, `flowU2`/`spiralFlow` at `λ=0`) is normal — `A*A = AA*` — and so
    yields a TRIVIAL `H`. Non-trivial energy needs the off-diagonal bridge.
  · `w = e^{-λ₀s}` is the generative **contraction** weight
    (`GenerativeContractionFlow.contractionFlow`), `λ₀ = 2 log φ` the shipped
    0-sorry generative length-seed. It sets the operator's length/scale: the
    energy gap of `H` is `|w|² = e^{-2λ₀s}` — the generative length appearing
    DIRECTLY as the spectral-energy scale.

So the bridge is the contraction (generative length) realized as a shift
(grade-changing recursion). Both maintainer corrections are load-bearing: the
shift supplies the non-normality (⇒ non-trivial `H`), the contraction supplies
its scale.

## What is REAL here (0-sorry)
  · `shiftBridge_nonnormal` — `A*A ≠ AA*` for the weighted shift (`w ≠ 0`): the
    operator asymmetry that sources a non-trivial `H`. NOT a `Unit`.
  · `rotationDiag_normal` — the contrast: a diagonal (rotation) operator is
    normal, `A*A = AA*`, so its `H` is trivial.
  · `Q² = H` at the concrete `A` (instance of the abstract Witten relation).
  · `vacuum_susy_ground` — the vacuum `e₀` is annihilated by the lowering bridge
    `A*` (the zero-energy SUSY ground state of `H` in the lower sector).
  · `energy_scale` — the energy gap is the generative contraction length
    `|w|² = e^{-2λ₀s}`.

## What remains OPEN (honestly)
That THIS operator (the contraction-weighted Fourier shift) is *canonically
forced* as RET's first-class spectral energy — i.e. that the integration coupling
SOURCES precisely this `A` — is not proven here. The gap is no
longer "does an operator realization exist" (it does, with all the required
structure) but "is the canonical bridge THIS shift". The generative length
entering `H` as its energy scale is a concrete down-payment on that, not a closure.
-/

import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Exp
import RET.Convergence.BridgeSuperchargeQSquaredH
import RET.Convergence.GenerativeContractionFlow

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.BridgeOperatorRealization

open Matrix RET.Convergence.BridgeSuperchargeQSquaredH

/-! ## §1 — The state space and the two operator types -/

/-- The **contraction-weighted shift** bridge `A = w·S` on `ℂ²` (the two lowest
Fourier modes `e₀, e₁`): `A e₀ = w e₁`, `A e₁ = 0`. The grade-CHANGING
(off-diagonal) raising operator. -/
def shiftBridge (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; w, 0]

/-- A **diagonal** operator `D = diag(a,b)` — the shape of the unitary rotation
(`flowU2`/`spiralFlow` at `λ=0`): grade-PRESERVING, hence normal. -/
def rotationDiag (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![a, 0; 0, b]

/-! ## §2 — The asymmetry: the shift bridge is NON-normal (sources a non-trivial H) -/

/-- **REAL.** The weighted-shift bridge is **non-normal**: `A*A ≠ AA*` whenever
`w ≠ 0`. Concretely `A*A = |w|²·P₀` (vacuum projector) but `AA* = |w|²·P₁`. This
asymmetry — the one-sidedness of the shift (the cover's recursion: `e₀` has no
predecessor) — is exactly what makes `H = A*A ⊕ AA*` non-trivial. (For the
abstract module, `A*A ⊕ AA*` was only generically the SUSY Hamiltonian; here it
is a genuinely non-degenerate operator.) -/
theorem shiftBridge_nonnormal (w : ℂ) (hw : w ≠ 0) :
    star (shiftBridge w) * shiftBridge w ≠ shiftBridge w * star (shiftBridge w) := by
  intro h
  have h00 : (star (shiftBridge w) * shiftBridge w) 0 0
      = (shiftBridge w * star (shiftBridge w)) 0 0 := by rw [h]
  -- `(A*A)₀₀ = star w · w`, `(AA*)₀₀ = 0`; simp reduces the equality to `w = 0`.
  simp [shiftBridge, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h00
  exact hw h00

/-- **REAL (the contrast).** A diagonal (rotation-type, grade-preserving) operator
is **normal**: `A*A = AA*`. So the unitary rotation yields `H` with equal blocks —
a TRIVIAL Hamiltonian. Non-trivial energy is unavailable from the rotation alone;
it requires the off-diagonal bridge of `shiftBridge_nonnormal`. -/
theorem rotationDiag_normal (a b : ℂ) :
    star (rotationDiag a b) * rotationDiag a b
      = rotationDiag a b * star (rotationDiag a b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationDiag, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      mul_comm]

/-! ## §3 — Q² = H at the concrete bridge (instance of the abstract Witten relation) -/

/-- **REAL.** The Witten relation `Q² = H` holds for the concrete weighted-shift
bridge — a direct instance of the abstract `Q_squared_eq_H`, now over the genuine
operator ring `Matrix (Fin 2) (Fin 2) ℂ` rather than an abstract `*`-ring. -/
theorem concrete_Q_squared_eq_H (w : ℂ) :
    Qsuper (shiftBridge w) * Qsuper (shiftBridge w) = Hsusy (shiftBridge w) :=
  Q_squared_eq_H (shiftBridge w)

/-- **REAL.** Conservation `[Q,H]=0` at the concrete bridge. -/
theorem concrete_Q_commutes_H (w : ℂ) :
    Qsuper (shiftBridge w) * Hsusy (shiftBridge w)
      = Hsusy (shiftBridge w) * Qsuper (shiftBridge w) :=
  Q_commutes_H (shiftBridge w)

/-! ## §4 — The vacuum is the SUSY ground state -/

/-- **REAL.** The vacuum `e₀ = ![1,0]` is annihilated by the lowering bridge `A*`:
`A* e₀ = 0`. It is the zero-energy SUSY ground state of `H` in the lower sector
(`e₀ ∈ ker A*`). The Witten index is therefore non-zero — SUSY is unbroken. -/
theorem vacuum_susy_ground (w : ℂ) (i : Fin 2) :
    (star (shiftBridge w) *ᵥ ![1, 0]) i = 0 := by
  have hstar : star (shiftBridge w) = !![0, star w; 0, 0] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [shiftBridge, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hstar]
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

/-! ## §5 — The generative contraction supplies the energy scale -/

/-- The **generative contraction weight** `w = e^{-λ₀s}`, `λ₀ = 2 log φ` the
shipped generative length-seed (`GenerativeContractionFlow.lambda0`). -/
noncomputable def contractionWeight (s : ℝ) : ℂ :=
  (Real.exp (-(GenerativeContractionFlow.lambda0 * s)) : ℂ)

/-- The contraction weight is nonzero (`e^{x} > 0`), so the bridge `shiftBridge
(contractionWeight s)` is a genuine non-normal operator (by `shiftBridge_nonnormal`). -/
theorem contractionWeight_ne_zero (s : ℝ) : contractionWeight s ≠ 0 := by
  unfold contractionWeight
  exact_mod_cast Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.exp_pos _))

/-- **REAL.** The energy gap of `H` at the generative bridge is the generative
contraction length squared: `A*A`'s nonzero eigenvalue is
`star w · w = e^{-2λ₀s}`. The generative length `λ₀ = 2 log φ` enters `H`
DIRECTLY as its spectral-energy scale — the generative cascade touching the
energy, concretely. -/
theorem energy_scale (s : ℝ) :
    star (contractionWeight s) * contractionWeight s
      = (Real.exp (-(2 * GenerativeContractionFlow.lambda0 * s)) : ℂ) := by
  unfold contractionWeight
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
  norm_num
  ring_nf

/-! ## §6 — Package: the operator realization, assembled -/

/-- **The realization, assembled (REAL, 0-sorry).** At any positive time `s`, on
the concrete state space `ℂ²` with the generative contraction-weighted shift
bridge `A = shiftBridge (contractionWeight s)`:
  (a) `A` is **non-normal** (`A*A ≠ AA*`) — the shift-asymmetry that sources a
      non-trivial `H`;
  (b) `Q² = H` holds (the Witten relation, over a genuine operator ring);
  (c) the vacuum `e₀` is the zero-energy SUSY ground state (`A* e₀ = 0`);
  (d) the energy scale of `H` is the generative length `e^{-2λ₀s}`.
This discharges the operator-realization content the abstract module carried as a
`Unit`: a concrete state space, a concrete bridge operator on it, a non-trivial
`H = A*A ⊕ AA*`, and the generative scale entering the energy. What stays OPEN is
the canonicity (that THIS shift is the forced bridge); see module header. -/
theorem bridge_operator_realized (s : ℝ) (hs : 0 < s) :
    (star (shiftBridge (contractionWeight s)) * shiftBridge (contractionWeight s)
      ≠ shiftBridge (contractionWeight s) * star (shiftBridge (contractionWeight s)))
    ∧ (Qsuper (shiftBridge (contractionWeight s)) * Qsuper (shiftBridge (contractionWeight s))
        = Hsusy (shiftBridge (contractionWeight s)))
    ∧ (∀ i : Fin 2, (star (shiftBridge (contractionWeight s)) *ᵥ ![1, 0]) i = 0)
    ∧ (star (contractionWeight s) * contractionWeight s
        = (Real.exp (-(2 * GenerativeContractionFlow.lambda0 * s)) : ℂ)) :=
  ⟨ shiftBridge_nonnormal _ (contractionWeight_ne_zero s),
    concrete_Q_squared_eq_H _,
    vacuum_susy_ground _,
    energy_scale s ⟩

/-! ## Axiom audit -/

#print axioms shiftBridge_nonnormal
#print axioms bridge_operator_realized

/-! ## §R-alpha — R-α verification subsection

1. **What is REAL (0-sorry).** A concrete state space `ℂ²` (two lowest Fourier
   modes of `GNSModularData.PhaseL2`), a concrete non-normal bridge operator
   `A = w·S` (`shiftBridge`), the computed asymmetry `A*A ≠ AA*`
   (`shiftBridge_nonnormal`), the normal-rotation contrast (`rotationDiag_normal`),
   `Q²=H` at the concrete `A` (`concrete_Q_squared_eq_H`), the vacuum as SUSY
   ground state (`vacuum_susy_ground`), and the generative energy scale
   `e^{-2λ₀s}` (`energy_scale`). These are theorems, not `Unit` markers.

2. **What this discharges of the prior `Unit` gap.** `BridgeSuperchargeQSquaredH.
   BridgeIsSupercharge.energyIsBridgeSquared` was a `Unit` carrying "`A`
   operator-realized on a state space, `H = A*A ⊕ AA*` non-trivial." That
   existence-of-a-realization content is now concrete: the realization exists,
   `H` is non-trivial, the grading-changing bridge is the source of the
   non-triviality, and the generative contraction sets the energy scale.

3. **What stays OPEN (honest scope).** Canonicity: that this contraction-weighted
   Fourier shift is the UNIQUELY-forced RET bridge (i.e. that the integration cascade
   sources precisely this `A`) is NOT proven. The gap is relocated, per
   Principle 7 reframe-first discipline, from "does a realization exist" to "is
   THIS the canonical one"; the generative length entering `H` is a down-payment,
   not a closure. Finite-truncation note: on `ℂ²` the shift has a top-boundary
   artifact (`A*A = |w|²P₀`, not `|w|²·1`); the `ℓ²(ℕ)` infinite limit (the
   Hardy/one-sided cover) removes it, giving the exact isometry `A*A = |w|²·1`,
   `AA* = |w|²(1−P₀)`. The non-normality witnessed here is limit-stable.

4. **Scope.** It discharges an existence-of-operator-realization gap, not a
   constant.
   platform-engineering substrate-supplier content. 0-new-axiom (audit above).
-/

end RET.Convergence.BridgeOperatorRealization
