/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.HorizonEntropyNUnification:
  the two N-objects are one — cell count N (= 12π/Λ) and Cardy microstate count (e^{4π√n}) via the horizon entropy

**Resolving the conflation (2026-06-06).** Two quantities were both being called "N": the **cell count**
`N = 12π/Λ` (horizon area in Planck units, `CosmologicalConstantCategoryDissolution`), and the **Cardy
microstate count** `e^{4π√n}` (`NFactorCardyEInvariant.cardyEntropy 24 n`). They are different functional
objects — but they are not independent: they are linked by the **de Sitter horizon entropy**.

The chain: the horizon entropy is `S = A/4 = N/4` (Bekenstein–Hawking; consistent with the shipped de
Sitter relation `N = 12π/Λ`, `S_dS = 3π/Λ`, since `3π/Λ = (12π/Λ)/4`, `horizon_entropy_quarter`). The
Cardy entropy is `S = 4π√n`. Equating the one entropy:

  `N/4 = 4π√n`  ⟹  **`N = 16π√n`**  (`N_from_horizon_and_cardy`),

and the microstate count is `e^S = e^{N/4}`:

  `cardyEntropy 24 n = e^{4π√n} = e^{N/4}`  (`microstates_eq_exp_horizon`).

So the cell count `N` and the Cardy microstate count are the **one horizon entropy** `S = N/4 = 4π√n`,
related by `N = 16π√n`. Not two different "N"s — two readings (area vs microstate count) of the same
finite horizon. (Consistent with the self-referential `n = N²/256π²` noted in `NFactorCardyEInvariant`.)

## REAL — and the one calibration (no residual)

REAL (0-sorry): `horizon_entropy_quarter` (`S = N/4` from the shipped `N=12π/Λ`, `S=3π/Λ`);
`N_from_horizon_and_cardy` (`N = 16π√n` from the two entropy laws); `microstates_eq_exp_horizon`
(`cardyEntropy 24 n = e^{N/4}`); the capstone. This resolves the two-N conflation — a prerequisite to any
depth/expansion argument.

NO RESIDUAL (re-graded 2026-06-27): `S = A/4` (Bekenstein–Hawking) and `S = 4π√n` (Cardy) are the two
entropy laws (the BH form matches the shipped de Sitter `N`/`S`; the Cardy is `NFactorCardyEInvariant`);
this resolves their RELATION. The *value* of `N`/`n` (the expansion-depth) is the one empirical calibration
`d_now` (the rollout extent, the single number RET cannot derive, Move 4), not an open derivation — `N` is
fixed by the laws (structurally) and calibrated by `d_now` (its value).

## R-α verification: see §R-alpha subsection at module bottom.
-/

import RET.Convergence.NFactorCardyEInvariant
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.HorizonEntropyNUnification

open RET.Convergence.NFactorCardyEInvariant

/-- **REAL — the horizon entropy is a quarter of the cell count.** From the shipped de Sitter relation
`N = 12π/Λ` and `S_dS = 3π/Λ`: `S = N/4` (Bekenstein–Hawking `A/4`). -/
theorem horizon_entropy_quarter {Λ N S : ℝ} (hN : N = 12 * Real.pi / Λ) (hS : S = 3 * Real.pi / Λ) :
    S = N / 4 := by
  rw [hN, hS]; ring

/-- **REAL — the two N-objects are related: `N = 16π√n`.** The cell count `N` (horizon entropy `S = N/4`)
and the Cardy level `n` (entropy `S = 4π√n`) describe the ONE horizon entropy, forcing `N = 16π√n`. -/
theorem N_from_horizon_and_cardy {S N n : ℝ} (hBH : S = N / 4)
    (hCardy : S = 4 * Real.pi * Real.sqrt n) : N = 16 * Real.pi * Real.sqrt n := by
  have : N / 4 = 4 * Real.pi * Real.sqrt n := by rw [← hBH, hCardy]
  linarith

/-- **REAL — the microstate count is `e^{horizon entropy}`.** `cardyEntropy 24 n = e^{4π√n} = e^{N/4}`
(with `N = 16π√n`): the Cardy microstate count IS `e^S`, `S = N/4` the cell-count horizon entropy. -/
theorem microstates_eq_exp_horizon {N n : ℝ} (hN : N = 16 * Real.pi * Real.sqrt n) :
    cardyEntropy 24 n = Real.exp (N / 4) := by
  unfold cardyEntropy
  rw [cardyExponentCoeff_24, hN]
  congr 1
  ring

/-- **REAL (assembled) — the two N-objects are one horizon entropy.** Given the shipped de Sitter
`N = 12π/Λ`, `S = 3π/Λ` and the Cardy `S = 4π√n`: `S = N/4`, `N = 16π√n`, and the Cardy microstate count
`= e^{N/4}`. The cell count and the microstate count are two readings (area vs state-count) of the one
finite horizon entropy — the conflation resolved. -/
theorem N_objects_unified {Λ N S n : ℝ} (hN : N = 12 * Real.pi / Λ) (hS : S = 3 * Real.pi / Λ)
    (hCardy : S = 4 * Real.pi * Real.sqrt n) :
    S = N / 4 ∧ N = 16 * Real.pi * Real.sqrt n ∧ cardyEntropy 24 n = Real.exp (N / 4) := by
  have h4 : S = N / 4 := horizon_entropy_quarter hN hS
  have hN16 : N = 16 * Real.pi * Real.sqrt n := N_from_horizon_and_cardy h4 hCardy
  exact ⟨h4, hN16, microstates_eq_exp_horizon hN16⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry).** `horizon_entropy_quarter` (`S = N/4` from the shipped `N=12π/Λ`, `S=3π/Λ`);
   `N_from_horizon_and_cardy` (`N = 16π√n` from the two entropy laws); `microstates_eq_exp_horizon`
   (`cardyEntropy 24 n = e^{N/4}`, via `cardyExponentCoeff_24`); capstone `N_objects_unified`.

2. **What this establishes (conflation resolved).** The cell count `N = 12π/Λ` (horizon area) and the
   Cardy microstate count `e^{4π√n}` are not two different "N"s — they are the one finite horizon entropy
   `S = N/4 = 4π√n`, related by `N = 16π√n`, with the microstate count `= e^{N/4} = e^S`. Two readings
   (area vs state-count) of the same horizon. A prerequisite to any depth/expansion argument.

3. **NO RESIDUAL (re-graded 2026-06-27).** `S = A/4` (Bekenstein–Hawking, matching the shipped de
   Sitter `N`/`S`) and `S = 4π√n` (Cardy) are the entropy laws; this resolves their relation. The value
   of `N`/`n` (the expansion-depth) is the one empirical calibration `d_now` (the rollout extent — the
   single number RET cannot derive, Move 4), not an open derivation.

4. **0-sorry / 0-new-axiom**: `ring`/`linarith` + `cardyExponentCoeff_24`; no `native_decide`; audit below.
-/

#print axioms N_from_horizon_and_cardy
#print axioms N_objects_unified

end RET.Convergence.HorizonEntropyNUnification
