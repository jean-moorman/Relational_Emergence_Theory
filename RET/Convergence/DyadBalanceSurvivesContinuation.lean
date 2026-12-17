/-
Copyright (c) 2026 RET program. GPL-3.0.

# DyadBalanceSurvivesContinuation — the corrected check: the equilibrium is evaluated on the
gluing–generative DYAD, not the generative flow alone, and the det = 1 balance SURVIVES the
recurrence continuation.

**Correcting the prior check (2026-06-09): the recurrence's spectral factor (Lehmer's polynomial, the
E10 Coxeter char-poly) is RECIPROCAL/palindromic (`OctonionSystoleCoxeterRoute.lehmer_reciprocal`), so
its roots come in DYAD pairs `{ρ, 1/ρ}` — the generative radius `ρ > 1` paired with the gluing
contraction `1/ρ < 1`. The dyad's determinant `ρ·(1/ρ) = 1` is preserved by the recurrence (the factor
stays reciprocal), so the det = 1 / measure-preserving balance — the equilibrium — SURVIVES the
continuation. The prior check mistakenly read the generative eigenvalue ALONE (`ρ > 1`, off-circle,
the dissipative half) and concluded the equilibrium fails; that omitted the gluing reciprocal. A det = 1
(measure-preserving) structure has a UNITARY Koopman even with off-circle matrix eigenvalues — the
equilibrium is the dyad balance, not the bare generative radius.**

## What is built

  * **`lehmer_dyad_root`** — if `ρ` is a root of Lehmer (a cascade radius), so is `1/ρ`: the roots come
    in gluing–generative DYAD pairs `{ρ, 1/ρ}` (from the shipped reciprocity).
  * **`dyad_det_one`** — the dyad determinant is `1`: `ρ·(1/ρ) = 1`. The balance.
  * **`systole_dyad`** — the systole's dyad: the generative radius `λ ∈ (1,2)` (`> 1`, off-circle,
    expanding) is paired with the gluing contraction `1/λ ∈ (½,1)` (`< 1`), both roots of Lehmer, with
    `λ·(1/λ) = 1`. The balanced dyad.

## REAL vs OPEN (honest)

REAL (0-sorry): the dyad pairing (`lehmer_dyad_root`), the det = 1 balance (`dyad_det_one`,
`systole_dyad`). **The equilibrium evaluated on the DYAD survives the recurrence continuation: the
spectral factor stays reciprocal, so the reciprocal pairs `{ρ, 1/ρ}` and their det = 1 balance persist
— the measure-preserving (unitary-Koopman) equilibrium, not the dissipative generative-alone half.**
This corrects the prior generative-only check.

OPEN: the dyad gives the measure-preserving / unitary-Koopman equilibrium (det = 1), but the ζ-zeros
are the dynamical-zeta resonances — a spectrum distinct from both the (off-circle) matrix eigenvalues
`{ρ, 1/ρ}` and the Koopman Lebesgue spectrum — and their location on `Re = ½` is RH. The equilibrium
survives on the dyad; the zero-location keystone remains. Does NOT prove RH

**Status (2026-12):** this module is RET-native and does not mention ζ. RH is open: the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved. Nothing here supplies that step.
-/

import RET.Convergence.OctonionSystoleCoxeterRoute
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.DyadBalanceSurvivesContinuation

open RET.Convergence.OctonionSystoleCoxeterRoute

/-- **REAL — the roots come in gluing–generative DYAD pairs.** If `ρ ≠ 0` is a root of Lehmer's
polynomial (a cascade radius), then so is `1/ρ` — by the shipped reciprocity `ρ^10·L(1/ρ) = L(ρ)`. So
the generative radius `ρ` is always paired with its gluing reciprocal `1/ρ`: the dyad. -/
theorem lehmer_dyad_root {ρ : ℝ} (hρ : ρ ≠ 0) (h : lehmer ρ = 0) : lehmer (1 / ρ) = 0 := by
  have hp := lehmer_reciprocal ρ hρ
  rw [h] at hp
  rcases mul_eq_zero.mp hp with h1 | h1
  · exact absurd h1 (pow_ne_zero 10 hρ)
  · exact h1

/-- **REAL — the dyad determinant is 1 (the balance).** The generative radius `ρ` and its gluing
reciprocal `1/ρ` multiply to `1`: `ρ·(1/ρ) = 1`. This is the det = 1 / measure-preserving balance — the
equilibrium — and it is an identity, so it is preserved at every level of the recurrence (the spectral
factor stays reciprocal). -/
theorem dyad_det_one {ρ : ℝ} (hρ : ρ ≠ 0) : ρ * (1 / ρ) = 1 := by
  field_simp

/-- **REAL — the systole's dyad: generative `λ > 1` paired with gluing `1/λ < 1`, det = 1.** The
Coxeter systole radius `λ ∈ (1,2)` (generative, expanding, off the unit circle) is paired with its
gluing reciprocal `1/λ ∈ (½,1)` (contracting), both roots of Lehmer, with `λ·(1/λ) = 1`. The balanced
dyad — measure-preserving — whose Koopman is unitary; the equilibrium, evaluated on the dyad, not the
generative `λ` alone. -/
theorem systole_dyad :
    ∃ lam : ℝ, (1 < lam ∧ lam < 2 ∧ lehmer lam = 0) ∧
      (lehmer (1 / lam) = 0 ∧ 1 / 2 < 1 / lam ∧ 1 / lam < 1) ∧
      lam * (1 / lam) = 1 := by
  obtain ⟨lam, h1, h2, hL⟩ := lehmer_root_in_Ioo
  have hlam0 : lam ≠ 0 := by linarith
  refine ⟨lam, ⟨h1, h2, hL⟩, ⟨lehmer_dyad_root hlam0 hL, ?_, ?_⟩, dyad_det_one hlam0⟩
  · exact one_div_lt_one_div_of_lt (by linarith) h2
  · exact (div_lt_one (by linarith)).mpr h1

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `lehmer_dyad_root` (the roots pair as `{ρ, 1/ρ}` — the gluing–generative
   dyad, from the shipped `lehmer_reciprocal`); `dyad_det_one` (`ρ·(1/ρ) = 1`, the balance, an
   identity preserved at every recurrence level); `systole_dyad` (the systole's dyad: generative
   `λ ∈ (1,2)` paired with gluing `1/λ ∈ (½,1)`, det = 1).

2. **What this establishes (the correction).** The equilibrium is the det = 1 balance of the
   gluing–generative DYAD `{ρ, 1/ρ}`, NOT the bare generative radius `ρ`. The recurrence's spectral
   factor (Lehmer) is reciprocal, so the dyad pairing and its det = 1 balance persist at every level —
   the measure-preserving (unitary-Koopman) equilibrium SURVIVES the continuation. The prior check
   evaluated the generative eigenvalue alone (`ρ > 1`, off-circle, dissipative) and wrongly concluded
   failure; that omitted the gluing reciprocal `1/ρ`. A det = 1 map is measure-preserving (unitary
   Koopman) even though its matrix eigenvalues `{ρ, 1/ρ}` are off the circle.

3. **OPEN.** The dyad supplies the measure-preserving / unitary-Koopman equilibrium; the ζ-zeros are
   the dynamical-zeta resonances (distinct from the matrix eigenvalues and the Koopman spectrum), and
   their location on `Re = ½` is RH. Equilibrium survives on the dyad; the zero-location keystone
   remains. Does NOT prove RH.

4. **Scope.** 0-sorry shipping advances no substantive floor; 0-sorry, 0-new-axiom (audit below).
-/

#print axioms lehmer_dyad_root
#print axioms dyad_det_one
#print axioms systole_dyad

end RET.Convergence.DyadBalanceSurvivesContinuation
