/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHCharacterParseval

Ships the **character-grade Parseval** as the source of energy-invariance — making "the
self-relation energy is view-independent" (the load-bearing content of Plancherel) a shipped
consequence of the **orthonormality of the ℝ-cover characters** that RET already has (Pontryagin
duality / `CyclicPontryaginDuality` / `CharacterGroupIso`).

The reframe-first analysis: Plancherel signifies that the self-relation energy `‖f‖² = ⟨f, f⟩` is
the same whether read in position coordinates or in character/frequency coordinates — because the
self-dual change of view (Fourier/Mellin) is an ISOMETRY. Its load-bearing content is exactly the
**orthonormality of the characters** (Parseval): for an orthonormal character basis `χ`,
  `∑ᵢ ‖⟨χᵢ, f⟩‖² = ‖f‖²`  (`character_grade_parseval`),
the energy equals the sum of squared character-coordinates. Applied to any two orthonormal bases
(position vs. character/frequency), both equal `‖f‖²`, so the energy is the SAME in either view
(`energy_view_independent`) — Plancherel at the character grade, a consequence of orthonormality,
which RET ships.

`x(x)=x` reading: orthonormality is the characters self-relating to a delta (`⟨χᵢ, χⱼ⟩ = δᵢⱼ`);
that self-relation of the basis is what makes the change of view preserve the self-relation
`⟨f, f⟩`. So energy-invariance is `x(x)=x` lifted from the characters to the whole space.

## The continuous lift (the explicitly-named residual)

The continuous Plancherel `∫‖f‖² = ∫‖ĝ‖²` on the self-dual `ℝ`-cover is the LIFT of this
character-grade Parseval to the integral (Mathlib `Fourier/LpSpace` L² Plancherel). The
self-dual/unitary axis of the (Γ_ℝ-normalized) Mellin transform — where this holds continuously —
is exactly `Re s = 1/2`, the critical line. So "Plancherel on the self-dual ℝ" and "the critical
line" are one self-dual axis; the finite Parseval here is its character-grade source.

## REAL vs RESIDUAL (honest grade)

REAL (0-sorry, new): `character_grade_parseval` (`∑‖⟨χᵢ, f⟩‖² = ‖f‖²`, the energy as sum of
character-coordinates, from orthonormality), `energy_view_independent` (the energy is the same in
any two orthonormal — position vs. character/frequency — views: the character-grade Plancherel).
RESIDUAL (named lift, NOT proven here): the continuous Plancherel on the `ℝ`-cover (the
finite→integral lift; Mathlib L² Plancherel), holding on the critical line = the Mellin-unitary
axis; and the identification "archimedean Weil term = `∫‖ĝ‖²`". Conceptual load (orthonormality,
Gaussian fixed point, self-duality) shipped; only the analytic lift is owed. Does NOT prove RH.

**Status (2026-12):** this module builds analytic machinery (Γ, Mellin, Stirling, Hadamard) used on the routes to RH. RH is open. RET constructs the setting natively: the weld (`WeldTheorem`), ζ as the product over the indecomposable self-covers (`TheLoopsSelfRelationsAreThePrimes`), and the unique reading equal to `completedRiemannZeta` (`TheSpectralPoleReadingIsUnique`). the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved.
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHCharacterParseval

open scoped InnerProductSpace

variable {ι 𝕜 E : Type*} [Fintype ι] [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-! ## §1 — Character-grade Parseval: energy = sum of character-coordinates -/

/-- **REAL (character-grade Parseval) — the energy IS the sum of squared character-coordinates.**
For an orthonormal character basis `χ` (the ℝ-cover characters, RET's Pontryagin duality), the
self-relation energy `‖f‖²` equals `∑ᵢ ‖⟨χᵢ, f⟩‖²` — the energy read in character/frequency
coordinates `⟨χᵢ, f⟩` (the `f̂(i)`). This is the load-bearing content of Plancherel, a direct
consequence of orthonormality. -/
theorem character_grade_parseval (χ : OrthonormalBasis ι 𝕜 E) (f : E) :
    ∑ i, ‖⟪χ i, f⟫_𝕜‖ ^ 2 = ‖f‖ ^ 2 :=
  χ.sum_sq_norm_inner_right f

/-! ## §2 — Energy is view-independent (the character-grade Plancherel) -/

/-- **REAL (energy-invariance) — the energy is the SAME in any two orthonormal views.** For
orthonormal bases `b` (e.g. position) and `c` (e.g. the character/frequency basis), the energy
computed in either is the same:
  `∑ᵢ ‖⟨bᵢ, f⟩‖² = ∑ᵢ ‖⟨cᵢ, f⟩‖²`  (both `= ‖f‖²`).
This is Plancherel at the character grade: the self-dual change of view (position ↔ frequency)
preserves the self-relation energy — a consequence of orthonormality, which RET ships. -/
theorem energy_view_independent (b c : OrthonormalBasis ι 𝕜 E) (f : E) :
    ∑ i, ‖⟪b i, f⟫_𝕜‖ ^ 2 = ∑ i, ‖⟪c i, f⟫_𝕜‖ ^ 2 := by
  rw [b.sum_sq_norm_inner_right, c.sum_sq_norm_inner_right]

/-! ## §3 — A concrete finite ℝ-cover model (non-vacuous) -/

/-- **REAL — Parseval on the finite ℝ-cover model `ℂ^n`.** Instantiated on
`EuclideanSpace ℂ (Fin n)` (the finite model of the ℝ-cover / functions on `ℤ/n`) with the
standard orthonormal basis: the character-grade Parseval is non-vacuous. -/
theorem parseval_finite_cover (n : ℕ) (f : EuclideanSpace ℂ (Fin n)) :
    ∑ i, ‖⟪(EuclideanSpace.basisFun (Fin n) ℂ) i, f⟫_ℂ‖ ^ 2 = ‖f‖ ^ 2 :=
  character_grade_parseval _ f

/-! ## R-α verification

1. **REAL (0-sorry, new).** `character_grade_parseval`: `∑ᵢ ‖⟨χᵢ, f⟩‖² = ‖f‖²` — the self-relation
   energy as the sum of squared character-coordinates, from orthonormality (Mathlib
   `OrthonormalBasis.sum_sq_norm_inner_right`). `energy_view_independent`: the energy is the same
   in any two orthonormal (position vs. character/frequency) views — Plancherel at the character
   grade. `parseval_finite_cover`: the non-vacuous finite ℝ-cover instance `ℂ^n`.

2. **What this establishes (the reframe realized).** Plancherel's load-bearing content —
   "the self-relation energy is view-independent" — is a SHIPPED consequence of the orthonormality
   of characters that RET already has (Pontryagin duality). The change of view (Fourier/Mellin)
   preserves the self-relation energy because the characters self-relate to a delta
   (`⟨χᵢ, χⱼ⟩ = δᵢⱼ`); energy-invariance is `x(x)=x` lifted from the characters to the space.

3. **RESIDUAL (named lift, NOT proven).** The continuous Plancherel on the `ℝ`-cover (finite→integral
   lift; Mathlib `Fourier/LpSpace` L² Plancherel), holding on `Re s = 1/2` = the Mellin-unitary
   axis = the critical line; and the identification "archimedean Weil term = `∫‖ĝ‖²`". Conceptual
   load shipped; only the analytic lift owed. Does NOT prove RH.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms character_grade_parseval
#print axioms energy_view_independent

end RET.Convergence.RHCharacterParseval
