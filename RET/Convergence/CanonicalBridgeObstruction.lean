/-
Copyright (c) 2026 RET program. GPL-3.0.

# CanonicalBridgeObstruction

The honest result of attacking CANONICITY for the bridge-as-supercharge: is the
contraction-weighted shift `A` of `BridgeOperatorRealization` the UNIQUELY-forced
RET bridge — i.e. does the integration cascade source precisely that operator, so that
`H = A*A ⊕ AA*` is RET's energy rather than one faithful model?

**Verdict from substrate (recorded honestly):** NOT forced. Three obstructions,
one of them refutational; and one genuine localization of where the dynamics
actually comes from.

## §A — The refutational obstruction (REAL, 0-sorry)

The non-triviality of the SUSY Hamiltonian is EQUIVALENT to the non-normality of
the bridge (`susy_nondegenerate_iff_nonnormal`). But the generative coupling's only
SHIPPED operator realizations are NORMAL: the modular/entropy flow `z ↦ e^{ith}z`
(`EntropyFlowEigenvalue.entropyFlow`, unitary) and the scalar contraction
`z ↦ e^{-λs}z` (`GenerativeContractionFlow.contractionFlow`, a scalar) are both
normal — diagonal/scalar operators (`realized_generative_flows_are_normal`).
A normal bridge gives `A*A = AA*` ⇒ DEGENERATE `H` (`normal_gives_degenerate_susy`).
So **the realized generative flow cannot be the bridge**: it sources no energy
splitting. The bridge must be a genuinely non-normal, grade-CHANGING operator.

## §B — Where the dynamics is actually sourced (REAL, 0-sorry — the yield)

On a *closed loop* (the cyclic shift `e₀↦e₁↦e₀`, where the vacuum HAS a
predecessor) the shift is a permutation = unitary = NORMAL (`cyclicShift_normal`)
⇒ trivial `H`. Break the loop — remove the vacuum's predecessor, making `e₀` a
genuine BOTTOM with nothing below it (the contraction-weighted *truncated* shift
`BridgeOperatorRealization.shiftBridge`) — and it becomes NON-normal
(`shiftBridge_nonnormal`) ⇒ non-trivial `H`. The two operators differ in exactly
ONE entry (the wrap-around `e₁↦e₀`). Therefore:

  **the entire non-trivial SUSY dynamics is sourced by ONE structural feature —
  the vacuum being a bottom with no predecessor (the cover's one-sidedness).**

This is `dynamics_sourced_by_vacuum_boundary`.

## §C — The relocated (open) residual

The non-normality — hence the dynamics — is now localized to the vacuum-as-bottom.
The strongest CANDIDATE forcing of that feature is the GCC's prior role = the
INITIAL object `∅` (categorically a bottom: nothing below it), so the Fourier
tower built on the vacuum would be one-sided BECAUSE its bottom is `∅`. This
identification — Fourier-tower-bottom = categorical-`∅` — is the open step; the
GCC as shipped carries NO explicit graded tower (it is the single contractible
`Map(∅,*)`), so the identification is not yet a theorem.

The contraction RATE `λ₀ = 2 log φ` is **forced by minimality**, and the claim here
that it is "independently NOT forced" is withdrawn: `GenerativeRateMinimality` proves
`φ²` the minimal hyperbolic spectral radius of a det-1 integer automorphism, hence
`log φ² = 2 log φ` the minimal entropy, and `GenerativeRateForcedEndToEnd` composes
that chain with its two premises named as explicit hypotheses. What is open there is
the **arena** (premises A and B — that the generative dynamics IS such an
automorphism), not the rate. Separately and still true of *this* module: every result
below holds for any nonzero weight, so nothing here depends on the rate either way.
Canonicity therefore stands OPEN at: (i) forcing the one-sidedness from
`∅`-initiality, (ii) forcing the arena the rate is minimal within. The one
genuinely-forced step-structure in the program (the Cayley–Dickson / Hopf depth
ladder, Adams 1960) is not currently routed through `I_T` — connecting them is the
constructive frontier this obstruction isolates.
-/

import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import RET.Convergence.BridgeSuperchargeQSquaredH
import RET.Convergence.BridgeOperatorRealization

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.CanonicalBridgeObstruction

open Matrix RET.Convergence.BridgeSuperchargeQSquaredH
open RET.Convergence.BridgeOperatorRealization

variable {R : Type*} [Ring R] [StarRing R]

/-! ## §A.1 — The criterion: non-trivial energy ⟺ non-normal bridge -/

/-- **REAL.** The SUSY Hamiltonian `H = A*A ⊕ AA*` is NON-degenerate (its two
diagonal blocks — the boson and fermion energies — differ) if and only if the
bridge `A` is NON-normal. Energy splitting is exactly operator asymmetry. -/
theorem susy_nondegenerate_iff_nonnormal (A : R) :
    (Hsusy A) 0 0 ≠ (Hsusy A) 1 1 ↔ star A * A ≠ A * star A := by
  unfold Hsusy
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

/-- **REAL.** A NORMAL bridge gives a DEGENERATE Hamiltonian: equal blocks, no
energy splitting. (Contrapositive of the criterion.) -/
theorem normal_gives_degenerate_susy (A : R) (hN : star A * A = A * star A) :
    (Hsusy A) 0 0 = (Hsusy A) 1 1 := by
  by_contra h
  exact (susy_nondegenerate_iff_nonnormal A).mp h hN

/-! ## §A.2 — The shipped generative flows are NORMAL (so cannot be the bridge) -/

/-- **REAL.** The generative coupling's shipped operator realizations are normal:
both the modular/entropy flow `z ↦ e^{ith}z` and the scalar contraction
`z ↦ e^{-λs}z` are diagonal/scalar operators `rotationDiag a b`, which are normal
(`rotationDiag_normal`). Hence by `normal_gives_degenerate_susy` they give a
TRIVIAL `H` — they cannot be the bridge. -/
theorem realized_generative_flows_are_normal (a b : ℂ) :
    star (rotationDiag a b) * rotationDiag a b
      = rotationDiag a b * star (rotationDiag a b) :=
  rotationDiag_normal a b

/-- **REAL.** The scalar contraction `c·I` (the realized `contractionFlow` shape)
is the diagonal `rotationDiag c c`, hence normal — and so gives degenerate `H`. -/
theorem scalar_contraction_gives_degenerate_susy (c : ℂ) :
    (Hsusy (rotationDiag c c)) 0 0 = (Hsusy (rotationDiag c c)) 1 1 :=
  normal_gives_degenerate_susy _ (rotationDiag_normal c c)

/-! ## §B — The dynamics is sourced by the vacuum boundary (the yield) -/

/-- The **cyclic shift** `e₀ ↦ e₁ ↦ e₀`: the closed loop in which the vacuum `e₀`
HAS a predecessor (`e₁ ↦ e₀`, the wrap-around). A permutation = unitary. -/
def cyclicShift : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- **REAL.** The cyclic shift is NORMAL (`A*A = AA* = I`): with the vacuum's
predecessor restored (the loop closed), the operator is unitary and the SUSY
Hamiltonian trivializes. -/
theorem cyclicShift_normal :
    star cyclicShift * cyclicShift = cyclicShift * star cyclicShift := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cyclicShift, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **REAL — THE YIELD.** The non-trivial SUSY dynamics is sourced by exactly ONE
structural feature: the vacuum having no predecessor (the cover's one-sidedness).
  · CLOSED loop (`cyclicShift`, vacuum has a predecessor `e₁↦e₀`): NORMAL ⇒
    degenerate `H` (equal blocks).
  · BROKEN loop (`shiftBridge w`, `w ≠ 0`: vacuum `e₀` is a bottom, no
    predecessor): NON-normal ⇒ non-degenerate `H` (split blocks).
The two operators differ in a single entry — the wrap-around. So removing the
vacuum's predecessor is *precisely* what turns on the dynamics. -/
theorem dynamics_sourced_by_vacuum_boundary (w : ℂ) (hw : w ≠ 0) :
    -- closed loop ⇒ degenerate (normal)
    ((Hsusy cyclicShift) 0 0 = (Hsusy cyclicShift) 1 1)
    -- broken loop ⇒ non-degenerate (non-normal): the vacuum-bottom turns on dynamics
    ∧ ((Hsusy (shiftBridge w)) 0 0 ≠ (Hsusy (shiftBridge w)) 1 1) :=
  ⟨ normal_gives_degenerate_susy _ cyclicShift_normal,
    (susy_nondegenerate_iff_nonnormal _).mpr (shiftBridge_nonnormal w hw) ⟩

/-! ## R-α verification

1. **§A REAL (0-sorry).** `susy_nondegenerate_iff_nonnormal` (energy splitting ⟺
   non-normality), `normal_gives_degenerate_susy`, and that the shipped generative
   flows (`rotationDiag`, the modular flow and scalar contraction shapes) are
   normal (`realized_generative_flows_are_normal`,
   `scalar_contraction_gives_degenerate_susy`). Consequence: the realized
   generative operator cannot be the bridge — REFUTES the naive canonicity
   identification ("the generative flow IS the bridge").

2. **§B REAL (0-sorry) — the yield.** `cyclicShift_normal` +
   `dynamics_sourced_by_vacuum_boundary`: the non-trivial SUSY dynamics is sourced
   by the single structural feature of the vacuum-as-bottom (no predecessor / the
   cover's one-sidedness); closing the loop trivializes `H`.

3. **OPEN (honest, not encoded as theorems).** Canonicity is NOT established:
   (i) the one-sidedness is only a CANDIDATE consequence of the GCC prior =
   `∅`-initial (the Fourier-tower-bottom = `∅` identification is unproven; GCC as
   shipped carries no graded tower — substrate: `WS5_findings.md` GCC =
   `Map(∅,*)`, single contractible step); (ii) the **arena** — that the generative
   dynamics is a det-1 hyperbolic integer automorphism — which is what
   `GenerativeRateForcedEndToEnd` carries as an explicit premise. The *rate*
   `λ₀ = 2 log φ` is not open: it is anchored as a Lean definition
   (`GenerativeContractionFlow.lambda0 := cExtracted`) and independently forced as
   the minimal entropy given that arena (`GenerativeRateMinimality`). Every theorem
   here holds for any `w ≠ 0`, so this module is insensitive to the rate regardless.

4. **Scope.** 0-sorry; This RECORDS an obstruction +
   localizes the open residual; it does not close canonicity.
-/

#print axioms susy_nondegenerate_iff_nonnormal
#print axioms dynamics_sourced_by_vacuum_boundary

end RET.Convergence.CanonicalBridgeObstruction
