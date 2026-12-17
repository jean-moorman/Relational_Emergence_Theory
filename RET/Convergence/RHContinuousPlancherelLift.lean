/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHContinuousPlancherelLift

The **finite → continuous lift** of the character-grade Parseval (`RHCharacterParseval`): the
energy-invariance `∑‖⟨χᵢ, f⟩‖² = ‖f‖²` over the orthonormal ℝ-cover characters lifts to the
continuous Plancherel on the self-dual `ℝ`-cover —

  `‖𝓕 f‖_{L²} = ‖f‖_{L²}`  (`continuous_plancherel`),

i.e. the continuous Fourier transform is an ISOMETRY of `L²(ℝ, ℂ)` (Mathlib
`Lp.fourierTransformₗᵢ`, a `≃ₗᵢ[ℂ]`). The self-relation energy is the same in position and
frequency space — Plancherel, the continuous version of the character-grade energy-invariance.
Every conceptual ingredient was shipped (orthonormality of the characters at character grade,
the self-dual Gaussian fixed point, the self-dual pairing); this module discharges the analytic
lift by the Mathlib L² Plancherel.

The self-dual/unitary axis where this holds for the Mellin-normalized transform is `Re s = 1/2`,
the critical line — so the continuous energy-invariance shipped here lives on the same self-dual
axis as the whole arc.

## REAL vs RESIDUAL (honest grade)

REAL (0-sorry, new): `continuous_plancherel` (`‖𝓕 f‖ = ‖f‖`, the continuous energy-invariance =
the finite→continuous lift of `RHCharacterParseval.energy_view_independent`),
`continuous_energy_invariance` (`‖𝓕 f‖² = ‖f‖²`), `fourier_energy_nonneg` (`0 ≤ ‖𝓕 f‖²`, the
Fourier positivity, now at L² grade), `continuous_parseval` (`⟪𝓕 f, 𝓕 g⟫ = ⟪f, g⟫`, the inner
form). RESIDUAL (NOT proven here): the Mellin half — `Γ_ℝ(s) = ∫ |x|^s · gaussian d×x` (the
archimedean local factor as the self-dual Gaussian's zeta integral, Mathlib `GammaIntegral_eq_mellin`
+ a change of variables) — and the identification "archimedean Weil term = `∫‖ĝ‖²`" pairing the
`Γ_ℝ` log-derivative against the test function via this Plancherel. Both native-statable; the
Plancherel half is now shipped. Does NOT prove RH.

**Status (2026-12):** this module builds analytic machinery (Γ, Mellin, Stirling, Hadamard) used on the routes to RH. RH is open. RET constructs the setting natively: the weld (`WeldTheorem`), ζ as the product over the indecomposable self-covers (`TheLoopsSelfRelationsAreThePrimes`), and the unique reading equal to `completedRiemannZeta` (`TheSpectralPoleReadingIsUnique`). the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved.
-/

import Mathlib.Analysis.Fourier.LpSpace
import RET.Convergence.RHCharacterParseval
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHContinuousPlancherelLift

open MeasureTheory ComplexInnerProductSpace

/-! ## §1 — Continuous Plancherel: Fourier preserves the L² self-relation energy -/

/-- **REAL (the continuous lift) — Plancherel: `‖𝓕 f‖ = ‖f‖`.** The continuous Fourier transform
on `L²(ℝ, ℂ)` is an isometry (Mathlib `Lp.fourierTransformₗᵢ`, a linear isometry equiv): it
preserves the self-relation energy. This is the finite→continuous lift of the character-grade
energy-invariance (`RHCharacterParseval.energy_view_independent`) — the position energy `‖f‖`
equals the frequency energy `‖𝓕 f‖`. -/
theorem continuous_plancherel (f : Lp (α := ℝ) ℂ 2) :
    ‖Lp.fourierTransformₗᵢ ℝ ℂ f‖ = ‖f‖ :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map f

/-- **REAL — the continuous energy-invariance.** `‖𝓕 f‖² = ‖f‖²`: the self-relation energy is
view-independent at the continuous (L²) grade, as it was at the character grade. -/
theorem continuous_energy_invariance (f : Lp (α := ℝ) ℂ 2) :
    ‖Lp.fourierTransformₗᵢ ℝ ℂ f‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [continuous_plancherel]

/-- **REAL — the Fourier positivity at L² grade.** `0 ≤ ‖𝓕 f‖²` — the frequency-space
self-relation energy is non-negative (and equals the position energy, `continuous_energy_invariance`).
The archimedean positivity `∫‖ĝ‖² ≥ 0`, now at continuous grade. -/
theorem fourier_energy_nonneg (f : Lp (α := ℝ) ℂ 2) :
    0 ≤ ‖Lp.fourierTransformₗᵢ ℝ ℂ f‖ ^ 2 := by positivity

/-- **REAL — continuous Parseval (the inner form).** `⟪𝓕 f, 𝓕 g⟫ = ⟪f, g⟫`: the Fourier isometry
preserves inner products — the continuous lift of the character-grade `∑⟨bᵢ,f⟩·conj⟨bᵢ,g⟩`. -/
theorem continuous_parseval (f g : Lp (α := ℝ) ℂ 2) :
    ⟪Lp.fourierTransformₗᵢ ℝ ℂ f, Lp.fourierTransformₗᵢ ℝ ℂ g⟫ = ⟪f, g⟫ :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map f g

/-! ## R-α verification

1. **REAL (0-sorry, new).** `continuous_plancherel` (`‖𝓕 f‖ = ‖f‖`, Fourier is an L² isometry —
   the continuous energy-invariance, the finite→continuous lift of the character-grade Parseval),
   `continuous_energy_invariance` (`‖𝓕 f‖² = ‖f‖²`), `fourier_energy_nonneg` (`0 ≤ ‖𝓕 f‖²`, the
   Fourier positivity at L² grade), `continuous_parseval` (`⟪𝓕 f, 𝓕 g⟫ = ⟪f, g⟫`).

2. **What this establishes (the lift discharged on the Plancherel half).** The character-grade
   energy-invariance (`RHCharacterParseval`) lifts to the continuous Plancherel on the self-dual
   `ℝ`-cover, via Mathlib's L² Fourier isometry. The conceptual load (orthonormality, the Gaussian
   fixed point, the self-dual pairing) was shipped; the analytic L² lift is now discharged. The
   self-relation energy is view-independent at the continuous grade, and `∫‖ĝ‖² ≥ 0` holds at L².

3. **RESIDUAL (NOT proven here).** The Mellin half — `Γ_ℝ = ∫|x|^s·gaussian d×x` (archimedean local
   factor as the self-dual Gaussian's zeta integral) and the identification "archimedean Weil term
   = `∫‖ĝ‖²`" (pairing the `Γ_ℝ` log-derivative against the test function via this Plancherel). Both
   native-statable; the Plancherel half is shipped. Does NOT prove RH.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms continuous_plancherel
#print axioms continuous_parseval

end RET.Convergence.RHContinuousPlancherelLift
