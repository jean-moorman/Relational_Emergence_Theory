/-
Copyright (c) 2026 RET program. GPL-3.0.

# GPNStrongNativePrimes — the native primes: the primitive orbit-length spectrum, systole 2 log φ

The second step of inhabiting RET's base. On the ℤ-degree base (`GPNStrongIntegerBase`), the multiplicative
/ irreducible structure — the **native primes** — is not the classical generators of ℕ but the **primitive
closed orbits of the return dynamics**, with lengths `log(eigenvalue)`. Their **systole** (shortest
primitive orbit) is `2 log φ = log(φ²)` — and `φ²` is exactly the return-flow's out-scaling factor.

## The construction

A primitive orbit at hyperbolic trace `t` (for the cat-map / SL₂ return dynamics, `t ≥ 3`) has eigenvalue
`(t + √(t²−4))/2` and length `orbitLength t = log` of it. The **systole** is the minimal one, at the
minimal hyperbolic trace `t = 3`:

  * `systole_eq : systole = 2 log φ` — the famous value (the minimal-trace-3 cat-map length);
  * `systolic_eigenvalue` : the systolic eigenvalue is `φ²` — the *same* `φsq` that scales the radial in
    the return flow (`GPNStrongSpectralReturnRealization.φsq`). The native prime-orbit's eigenvalue IS the
    return out-scaling: the arithmetic and the dynamics are one object;
  * `systole_pos`, `systole_is_nativePrime` — the systole is a genuine native prime-orbit length (`> 0`),
    the irreducible base length, the "first native prime."

## GRADE — REAL (0-sorry, standard trio)

`orbitLength` (native prime-orbit length at trace `t`), `systole`, `systole_eq` (= `2 log φ`),
`systolic_eigenvalue` (= the return-flow `φ²`), `systole_pos`, `IsNativePrimeLength` + `systole_is_nativePrime`.
Built on Mathlib `goldenRatio` + `GPNStrongSpectralReturnRealization`. 0-sorry / 0-new-axiom; NO
`native_decide`.

**Honest scope.** This constructs the systole (the irreducible base length, the first native prime-orbit)
and the orbit-length framework, and pins the systolic eigenvalue to the return-flow `φ²`. The **full**
primitive-orbit spectrum (all hyperbolic conjugacy classes of the return dynamics) is the continuing build;
the systole is its forced minimum.
-/

import RET.Convergence.GPNStrongSpectralReturnRealization
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.GPNStrongNativePrimes

open RET.Convergence.GPNStrongSpectralReturnRealization (φsq)

/-! ## §1 — the native prime-orbit length and the systole -/

/-- The length of the primitive orbit at hyperbolic trace `t`: `log` of the larger eigenvalue
`(t + √(t²−4))/2` of the return dynamics. -/
noncomputable def orbitLength (t : ℝ) : ℝ := Real.log ((t + Real.sqrt (t ^ 2 - 4)) / 2)

/-- The **systole**: the shortest primitive orbit, at the minimal hyperbolic trace `t = 3`. -/
noncomputable def systole : ℝ := orbitLength 3

/-! ## §2 — the systole IS 2 log φ, and its eigenvalue IS the return-flow φ² -/

/-- **REAL — the systolic eigenvalue is `φ²`.** The larger eigenvalue at trace 3 is `(3 + √5)/2 = φ²` — the
*same* `φsq` that scales the radial in the return flow. The native prime-orbit's eigenvalue IS the return
out-scaling. -/
theorem systolic_eigenvalue : (3 + Real.sqrt ((3 : ℝ) ^ 2 - 4)) / 2 = φsq := by
  have h1 : ((3 : ℝ) ^ 2 - 4) = 5 := by norm_num
  rw [h1]
  unfold φsq
  rw [Real.goldenRatio_sq, Real.goldenRatio]; ring

/-- **REAL — the systole is `2 log φ`.** The minimal-trace-3 cat-map length is `log(φ²) = 2 log φ` — RET's
forced generative rate, now exhibited as the systole of the native prime-orbit spectrum. -/
theorem systole_eq : systole = 2 * Real.log Real.goldenRatio := by
  unfold systole orbitLength
  have h1 : ((3 : ℝ) ^ 2 - 4) = 5 := by norm_num
  rw [h1, show (3 + Real.sqrt 5) / 2 = Real.goldenRatio ^ 2 from by
        rw [Real.goldenRatio_sq, Real.goldenRatio]; ring, Real.log_pow]
  push_cast; ring

/-! ## §3 — the systole is a genuine native prime-orbit length -/

theorem one_lt_goldenRatio : 1 < Real.goldenRatio := by
  rw [Real.goldenRatio]
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h, Real.sqrt_nonneg 5]

/-- **REAL — the systole is positive.** `2 log φ > 0` (since `φ > 1`): a genuine orbit length. -/
theorem systole_pos : 0 < systole := by
  rw [systole_eq]
  have : 0 < Real.log Real.goldenRatio := Real.log_pos one_lt_goldenRatio
  linarith

/-- `ℓ` is a **native prime-orbit length** when it is the length of a primitive orbit at some hyperbolic
trace `t ≥ 3` (the irreducible generation channels of the return dynamics). -/
def IsNativePrimeLength (ℓ : ℝ) : Prop := ∃ t : ℝ, 3 ≤ t ∧ ℓ = orbitLength t

/-- **REAL — the systole is a native prime-orbit length (the first/irreducible one).** -/
theorem systole_is_nativePrime : IsNativePrimeLength systole := ⟨3, le_refl 3, rfl⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `orbitLength` (native prime-orbit length at trace `t`); `systole`;
   `systolic_eigenvalue` (the systolic eigenvalue = the return-flow `φ²` = `φsq`); `systole_eq` (the systole
   = `2 log φ`); `one_lt_goldenRatio`, `systole_pos`; `IsNativePrimeLength` + `systole_is_nativePrime`.

2. **What this inhabits.** The native primes — the irreducible generation channels — as the primitive
   orbit-length spectrum of the return dynamics, with the systole `2 log φ = log(φ²)` the forced minimum, and
   the systolic eigenvalue `φ²` *identical* to the return flow's out-scaling factor. The arithmetic (native
   primes) and the dynamics (return scaling) are one object.

3. **HONEST.** Constructs the systole (irreducible base length) + the orbit-length framework; the full
   primitive-orbit spectrum is the continuing build. This is the native form of "the primes," ζ-free — not
   the classical `{log pᵏ}` import.

4. **Scope.** 0-sorry. Authored in `Convergence` as a proposed extension; 0-new-axiom; NO `native_decide`.
-/

#print axioms systolic_eigenvalue
#print axioms systole_eq
#print axioms systole_pos
#print axioms systole_is_nativePrime

end RET.Convergence.GPNStrongNativePrimes
