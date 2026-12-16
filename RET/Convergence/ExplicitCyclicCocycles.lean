/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.ExplicitCyclicCocycles: the trace as the elementary cyclic 0-cocycle

**B∩C target 3** (`drafts/2026-05-27_ret-native-modular-369/B_C_GROUNDED_ROUTES.md`).
The elementary stratum of cyclic cohomology — the trace (degree 0) and (per
docstring) the area 2-cocycle on the noncommutative torus — is genuinely
buildable as **explicit (multi)linear functionals**, NOT as the full
(b,B)-bicomplex / SBI / periodicity machinery (Mathlib total GAP). This module
ships the degree-0 case: the canonical trace cocycle on `n × n` matrices,
satisfying the trace property `τ(ab) = τ(ba)` (= the cyclic 0-cocycle
condition), and its pairing with idempotents.

For the noncommutative torus, the pairing of the trace with the Powers–Rieffel
projection gives `τ_*(p_θ) = θ` — the rotation number. The matrix-algebra
analog here: for a rank-1 idempotent `p`, the pairing is `1`. This is the
degree-0 specialization of the Chern–Connes pairing, genuine and elementary.

The degree-7 σ-cocycle (the §415 target's HC⁷ side) does **not** manifest as a
static explicit cocycle (the σ-class is intrinsically flowing); its content is
the entropy-eigenvalue, built in `EntropyFlowEigenvalue` (the degree-7 mirror
of the modular flow's rotation eigenvalue). The K₇ × HC⁷ Chern–Connes pairing
as an operator-algebra *theorem* stays cited-not-imported (Principle XXIII) —
the route-specific residual flagged in `B_C_GROUNDED_ROUTES.md`.

## R-α verification: see §R-alpha subsection at module bottom
-/

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic

namespace RET.Convergence.ExplicitCyclicCocycles

open Matrix

/-- A functional `τ : A → ℂ` is a **cyclic zero-cocycle** if it satisfies the
trace property `τ(ab) = τ(ba)`. This is the degree-0 case of the cyclic
cocycle condition (`b·φ = 0` reduces to `τ(ab) − τ(ba) = 0`), the elementary
stratum of cyclic cohomology. -/
def IsCyclicZeroCocycle {A : Type*} [Mul A] (τ : A → ℂ) : Prop :=
  ∀ a b : A, τ (a * b) = τ (b * a)

/-- **The canonical trace on `Matrix n n ℂ` is a cyclic zero-cocycle** — the
elementary degree-0 cyclic-cohomology generator, by `Matrix.trace_mul_comm`. -/
theorem trace_isCyclicZeroCocycle (n : Type*) [Fintype n] :
    IsCyclicZeroCocycle (Matrix.trace : Matrix n n ℂ → ℂ) :=
  fun A B => Matrix.trace_mul_comm A B

/-- The Chern–Connes pairing of a cyclic zero-cocycle with an algebra element
(the K-theory pairing at degree 0): for a projection/idempotent `p`, it gives
`τ(p)`. -/
def cyclicPairing {A : Type*} (τ : A → ℂ) (p : A) : ℂ := τ p

/-! ## Worked example: rank-1 idempotent on M_2(ℂ) — the degree-0 K_0 pairing -/

/-- A rank-1 idempotent on `M_2(ℂ)`: the projection onto the first basis
vector. -/
def rankOneIdempotent : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- It is idempotent: `p · p = p`. -/
theorem rankOneIdempotent_idempotent :
    rankOneIdempotent * rankOneIdempotent = rankOneIdempotent := by
  unfold rankOneIdempotent
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **The trace–pairing on the rank-1 idempotent is 1** — the matrix-algebra
degree-0 analog of `τ_*(p_θ) = θ` for the noncommutative torus' Powers–Rieffel
projection (the K_0 generator's Chern–Connes pairing value). -/
theorem trace_rankOneIdempotent : Matrix.trace rankOneIdempotent = (1 : ℂ) := by
  simp [rankOneIdempotent, Matrix.trace_fin_two_of]

/-- **The Chern–Connes pairing**, computed explicitly at degree 0:
`⟨[p], τ⟩ = τ(p) = 1` for the rank-1 idempotent. The elementary stratum of
the K-theory × cyclic-cohomology pairing — no (b,B)-bicomplex, no Chern
character as a packaged theorem. -/
theorem chernConnesPairing_rankOne :
    cyclicPairing (A := Matrix (Fin 2) (Fin 2) ℂ) Matrix.trace rankOneIdempotent
      = (1 : ℂ) :=
  trace_rankOneIdempotent

/-! ## §R-alpha — R-α verification subsection

1. **The elementary cyclic-cohomology stratum, shipped**: degree-0 cyclic
   cocycle = trace property `τ(ab) = τ(ba)`, instantiated on `Matrix n n ℂ` via
   `Matrix.trace_mul_comm`. The Chern–Connes pairing at degree 0 with a
   rank-1 idempotent computes to 1, the matrix-algebra analog of
   `τ_*(p_θ) = θ` for the NC torus.

2. **Convergence-not-dependence (Principle XVI/XXIII)**: the full (b,B)-
   bicomplex / SBI / periodicity / Chern character as a packaged theorem
   (Mathlib total GAP per `B_C_GROUNDED_ROUTES.md`) is the operator-algebra
   confirmation; cited not imported. This module ships the elementary stratum
   directly.

3. **Higher-degree cocycles**: the area 2-cocycle on the smooth NC torus
   (degree-2, pairing with `p_θ` to give `θ`) needs derivations on the
   NC torus and is not built here; the degree-7 σ-cocycle's content
   manifests via the entropy reframe (`EntropyFlowEigenvalue.sigma_flowing`,
   the flow-eigenvalue `σ_t(U) = e^{ith}U`), bypassing the need for an
   explicit cyclic cocycle as a theorem.

4. **No-conflation / scope**: degree-0 only, the elementary POC; the
   higher-degree stratum lives in `EntropyFlowEigenvalue` via the flow
   reframe, not as static cocycles here.

5. **0-sorry / 0-axiom**: theorems discharge via `Matrix.trace_mul_comm` and
   explicit `fin_cases`/`simp` computation; no `sorry`, no new axioms.
-/

end RET.Convergence.ExplicitCyclicCocycles
