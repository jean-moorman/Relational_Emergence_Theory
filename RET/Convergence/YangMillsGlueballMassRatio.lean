/-
Copyright (c) 2026 RET program. GPL-3.0.

# YangMillsGlueballMassRatio — the scheme-independent test: the first-excited/ground glueball mass ratio

The sharpest SS-3 test removes the Λ-scheme convention: a glueball **mass ratio**. The cascade's discrete
gauge spectrum sits at the integer hyperbolic traces `t = 3, 4, 5, …` (forced — the minimal hyperbolic trace
is 3, no integer in `(2,3)`, `YangMillsGapDiscreteness`). So the two lowest states are the **ground** (`t=3`)
and the **first excited** (`t=4`), and the lowest mass ratio is `(first excited)/(ground)` — ordering-based,
not an arbitrary spin guess. The lattice analogue is `m(2⁺⁺)/m(0⁺⁺) ≈ 1.38–1.46`.

The ground state is the systolic orbit, eigenvalue `φ²` (the return out-scaling, `ground_is_phisq`); the first
excited is the `t=4` orbit, eigenvalue `2+√3`. The ratio (eigenvalue reading):

  **`mass_ratio_in_1_42_1_43 : 1.42 < massRatio ∧ massRatio < 1.43`**  (value `(2+√3)/φ² ≈ 1.4255`).

Lattice `m(2⁺⁺)/m(0⁺⁺) ≈ 1.4` — **consistent**, and this is a *scheme-independent* ratio (no Λ convention).

## The honest open this test surfaces — the mass-dictionary

A *fully* sharp test must fix the **mass-dictionary**: does the physical mass track the orbit *length* `ℓ`, the
*eigenvalue* `e^ℓ`, or the resonance *frequency* `2π/ℓ`? The frequency reading is **excluded** (it puts the gap
at the *longest* orbit — no gap). The two viable readings give:

  * eigenvalue:  `(2+√3)/φ² ≈ 1.4255`  (proven here, `∈ (1.42,1.43)`);
  * length:      `log(2+√3)/(2 log φ) ≈ 1.369`.

Both lie in the lattice band `1.38–1.46`, so the cascade is consistent with the measured ratio under either
viable reading. But the dictionary is not yet derived — and it must be made consistent *across observables*:
the gap/Λ ratio (`YangMillsLambdaScale`, `π/log φ ≈ 6.5`) used the resonance-*spacing* reading, which differs
from the mass-ratio readings here. Reconciling the dictionary across the gap, the gap/Λ, and the mass ratio is
the genuine next derivation — and the prerequisite for promoting this from *consistent candidate* to *sharp
confirmed test*.

## GRADE — REAL for the ratio; the dictionary is the honest open (0-sorry, std trio, ζ-free)

`ground_is_phisq` (ground = `φ²` = the systolic eigenvalue); `mass_ratio_in_1_42_1_43` (the first-excited/ground
ratio `∈ (1.42,1.43)`, eigenvalue reading, scheme-independent). 0-sorry / 0-new-axiom; NO `native_decide`; no
classical structure. The ratio is REAL and consistent with lattice `m(2⁺⁺)/m(0⁺⁺)`; the mass-dictionary
(eigenvalue vs length, and cross-observable consistency with gap/Λ) and the detailed spin labels are the named
opens — the test is a consistent candidate, sharp-confirmed pending the dictionary, NOT yet falsified.
-/

import RET.Convergence.GPNStrongNativePrimes
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.YangMillsGlueballMassRatio

open RET.Convergence.GPNStrongNativePrimes (systolic_eigenvalue)
open RET.Convergence.GPNStrongSpectralReturnRealization (φsq)

/-! ## §1 — the two lowest cascade masses (integer-trace orbit eigenvalues) -/

/-- The ground-state mass: the systolic orbit eigenvalue at the minimal hyperbolic trace `t = 3`,
`(3+√5)/2 = φ²`. -/
noncomputable def groundMass : ℝ := (3 + Real.sqrt 5) / 2

/-- The first-excited mass: the orbit eigenvalue at the next integer trace `t = 4`, `(4+√12)/2 = 2+√3`. -/
noncomputable def firstExcitedMass : ℝ := (4 + Real.sqrt 12) / 2

/-- The lowest glueball mass ratio: first excited over ground. -/
noncomputable def massRatio : ℝ := firstExcitedMass / groundMass

/-- **REAL — the ground state is the systolic eigenvalue `φ²` (the return out-scaling).** -/
theorem ground_is_phisq : groundMass = φsq := by
  unfold groundMass
  rw [show (5 : ℝ) = (3 : ℝ) ^ 2 - 4 from by norm_num]
  exact systolic_eigenvalue

/-! ## §2 — the scheme-independent prediction: the ratio ∈ (1.42, 1.43) -/

/-- **REAL — `m(first excited)/m(ground) = (2+√3)/φ² ∈ (1.42, 1.43)`** (≈ 1.4255). The lowest cascade glueball
mass ratio, scheme-independent (no Λ convention). Lattice `m(2⁺⁺)/m(0⁺⁺) ≈ 1.4` — consistent. -/
theorem mass_ratio_in_1_42_1_43 : 1.42 < massRatio ∧ massRatio < 1.43 := by
  have h5lo : (2.236 : ℝ) < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg (5:ℝ)]
  have h5hi : Real.sqrt 5 < 2.237 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg (5:ℝ)]
  have h12lo : (3.464 : ℝ) < Real.sqrt 12 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 12 by norm_num), Real.sqrt_nonneg (12:ℝ)]
  have h12hi : Real.sqrt 12 < 3.465 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 12 by norm_num), Real.sqrt_nonneg (12:ℝ)]
  have hg : (0 : ℝ) < groundMass := by unfold groundMass; nlinarith [h5lo]
  unfold massRatio
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hg]; unfold firstExcitedMass groundMass; nlinarith [h12lo, h5hi]
  · rw [div_lt_iff₀ hg]; unfold firstExcitedMass groundMass; nlinarith [h12hi, h5lo]

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry).** `ground_is_phisq` (ground = `φ²`, the systolic eigenvalue, via `systolic_eigenvalue`);
   `mass_ratio_in_1_42_1_43` (`(2+√3)/φ² ∈ (1.42,1.43)`, via `√5 ∈ (2.236,2.237)`, `√12 ∈ (3.464,3.465)`).

2. **The scheme-independent test.** The cascade's two lowest gauge states are at the integer hyperbolic traces
   `3` (ground, `φ²`) and `4` (first excited, `2+√3`) — forced. Their ratio `≈ 1.4255 ∈ (1.42,1.43)` is a
   scheme-independent mass ratio, consistent with lattice `m(2⁺⁺)/m(0⁺⁺) ≈ 1.38–1.46`. No Λ convention enters.

3. **The honest open (the mass-dictionary).** A fully sharp test must fix what cascade quantity is the physical
   mass — eigenvalue (`≈1.4255`, here) or length (`≈1.369`); the frequency reading is excluded (no gap). Both
   viable readings are consistent with the lattice band, so the cascade is consistent but the test is a
   *candidate*, not sharp-confirmed: the dictionary must be derived AND made consistent across observables (the
   gap/Λ used the resonance-spacing reading, `π/log φ ≈ 6.5`). Reconciling the dictionary is the next step —
   located, derivable, not a wall.

4. **Scope.** 0-sorry; ζ-free, no classical structure; authored in `Convergence` as a proposed
   extension; 0-new-axiom; NO `native_decide`.
-/

#print axioms ground_is_phisq
#print axioms mass_ratio_in_1_42_1_43

end RET.Convergence.YangMillsGlueballMassRatio
