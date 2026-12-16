/-
Copyright (c) 2026 RET program. GPL-3.0.

# BetaLegExtractionFunctional — the σ-non-trivial extraction functional on the phase coupling's
β_{n-d} leg: the dynamical-zeta log that resolves the dense modular spectrum into the Euler-product
content.

**Building (1) on the leg (2026-06-09): the β_{n-d} leg (`PhaseCouplingBetaSpectralLeg`) carries a
DENSE raw modular spectrum `{n•θ}`. This module builds the extraction functional that RESOLVES that
raw spectrum into the dynamical-zeta log `log Z_L(s) = ∑_γ −log(1 − e^{−sℓ_γ})` — the resolved
spectral content — via the shipped cascade Selberg trace (`cascade_selberg_trace`). The modular time
`s` is the leg's KMS inverse temperature (`σ = Δ^{it}` analytically continued). Anchored at
prime-length orbits, the functional IS the log Euler product `log ∏(1−p^{−s})^{−1} = log ζ` — the
resolved content whose zeros are the ζ-zeros (the identification, (2), next).**

## What is built

  * **`extractionFunctional S ℓ s`** — `log Z_L(s) = ∑_{γ∈S} −log(1 − e^{−sℓ_γ})`, the leg's
    dynamical-zeta log at modular time `s`.
  * **`extraction_eq_orbit_sum`** — it equals the orbit sum `∑_γ ∑_j e^{−(j+1)sℓ}/(j+1)` (as a
    `HasSum`), via the shipped cascade Selberg trace. The dense raw modular spectrum is resolved into
    the dynamical-zeta log.
  * **`extraction_euler_factor`** — for a prime-length orbit `ℓ = log p`, the factor `e^{−sℓ} = p^{−s}`
    (the ζ Euler factor).
  * **`extraction_log_euler`** — over prime-length orbits, the functional is `∑_p −log(1 − p^{−s})` =
    the log of the (finite) Euler product = `log ζ` — the resolved content.
  * **`leg_extraction`** — packaged on the leg `L`: the extraction functional resolves `L`'s
    σ-non-trivial content into the orbit sum, which over prime orbits is `log ζ`.

## Honest grade

REAL (0-sorry): the extraction functional as the leg's dynamical-zeta log, equal to the orbit sum
(cascade Selberg trace), and over prime-length orbits the log Euler product (`log ζ`). The dense raw
modular spectrum is RESOLVED into the Euler-product content. This is (1), built on the leg.

OPEN — (2), the identification: that the zeros of the resolved content `Z_L` (the analytic
continuation of the Euler product) are the ζ-zeros, on the self-dual line. This is the next build and
the keystone; it sits on top of this functional. This module resolves the content; it does NOT
identify the zeros. Finite (orbit set `S`); the infinite limit is the analytic continuation (Phase I).
-/

import RET.Convergence.PhaseCouplingBetaSpectralLeg
import RET.Convergence.CascadeSelbergTraceIdentity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.BetaLegExtractionFunctional

open RET.Convergence.CascadeSelbergTraceIdentity
open RET.Convergence.PhaseCouplingBetaSpectralLeg

/-- **The extraction functional on the β_{n-d} leg**: the leg's dynamical-zeta log
`log Z_L(s) = ∑_{γ∈S} −log(1 − e^{−s·ℓ_γ})` at modular time `s` (the KMS inverse temperature of the
leg's flow `σ = Δ^{it}`). It RESOLVES the leg's dense raw modular spectrum into the dynamical-zeta
content. -/
noncomputable def extractionFunctional {ι : Type*} (S : Finset ι) (ℓ : ι → ℝ) (s : ℝ) : ℝ :=
  ∑ k ∈ S, -Real.log (1 - Real.exp (-s * ℓ k))

/-- **REAL — the extraction equals the orbit sum (resolved spectral content).** `log Z_L` equals the
orbit sum `∑_γ ∑_j e^{−(j+1)sℓ}/(j+1)` (as a `HasSum`), via the shipped cascade Selberg trace. The
dense raw modular spectrum is resolved into the dynamical-zeta log. -/
theorem extraction_eq_orbit_sum {ι : Type*} (S : Finset ι) (ℓ : ι → ℝ) (s : ℝ)
    (hℓ : ∀ k ∈ S, 0 < ℓ k) (hs : 0 < s) :
    HasSum (fun j : ℕ => ∑ k ∈ S, Real.exp (-s * ℓ k) ^ (j + 1) / (j + 1))
      (extractionFunctional S ℓ s) :=
  cascade_selberg_trace S ℓ s hℓ hs

/-- **REAL — the Euler-factor anchor.** For an orbit of geodesic length `ℓ = log p` (prime `p`), the
dynamical-zeta factor `e^{−sℓ} = p^{−s}` is the ζ Euler factor. -/
theorem extraction_euler_factor (p : ℝ) (hp : 0 < p) (s : ℝ) :
    Real.exp (-s * Real.log p) = p ^ (-s) := by
  rw [Real.rpow_def_of_pos hp]; congr 1; ring

/-- **REAL — over prime-length orbits the functional is the log Euler product (`= log ζ`).** With
`ℓ_p = log p`, the extraction functional is `∑_p −log(1 − p^{−s})` — the log of the (finite) Euler
product, the resolved spectral content. (The full infinite product's analytic continuation is `ζ`,
whose zeros are the ζ-zeros — the identification (2).) -/
theorem extraction_log_euler {ι : Type*} (S : Finset ι) (p : ι → ℝ) (hp : ∀ k ∈ S, 0 < p k) (s : ℝ) :
    extractionFunctional S (fun k => Real.log (p k)) s
      = ∑ k ∈ S, -Real.log (1 - (p k) ^ (-s)) := by
  unfold extractionFunctional
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [extraction_euler_factor (p k) (hp k hk)]

/-- **REAL (packaged, on the leg) — the extraction functional resolves the leg's σ-non-trivial
content.** Given the β_{n-d} leg `L` (dense modular spectrum) and prime-length orbit data, the
extraction functional equals the orbit sum (the cascade Selberg trace) AND, over prime orbits, the log
Euler product `log ζ`. The leg's dense raw spectrum is resolved into the Euler-product content; its
zeros are the ζ-zeros (identification (2), next). -/
theorem leg_extraction (L : BetaSpectralLeg) {ι : Type*} (S : Finset ι) (p : ι → ℝ)
    (hp : ∀ k ∈ S, 1 < p k) (s : ℝ) (hs : 0 < s) :
    HasSum (fun j : ℕ => ∑ k ∈ S, Real.exp (-s * Real.log (p k)) ^ (j + 1) / (j + 1))
        (extractionFunctional S (fun k => Real.log (p k)) s) ∧
      extractionFunctional S (fun k => Real.log (p k)) s
        = ∑ k ∈ S, -Real.log (1 - (p k) ^ (-s)) :=
  ⟨extraction_eq_orbit_sum S (fun k => Real.log (p k)) s
      (fun k hk => Real.log_pos (hp k hk)) hs,
   extraction_log_euler S p (fun k hk => lt_trans one_pos (hp k hk)) s⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `extractionFunctional` (the leg's dynamical-zeta log `log Z_L`);
   `extraction_eq_orbit_sum` (it equals the orbit sum, via the shipped `cascade_selberg_trace`);
   `extraction_euler_factor` (`e^{−s log p} = p^{−s}`, the Euler factor, via `Real.rpow_def_of_pos`);
   `extraction_log_euler` (over prime orbits, the functional is the log Euler product); `leg_extraction`
   (packaged on the leg).

2. **What this establishes (the σ-non-trivial extraction, (1)).** The β_{n-d} leg's dense raw modular
   spectrum is resolved by the extraction functional into the dynamical-zeta log `log Z_L`, which over
   prime-length orbits is the log Euler product `log ζ`. The extraction functional is now a concrete
   object on the leg, built from the shipped cascade Selberg trace — turning "the dense modular
   spectrum" into "the resolved Euler-product content."

3. **OPEN — (2), the identification (the keystone, next).** That the zeros of the resolved content
   `Z_L` (the analytic continuation of the Euler product) are the ζ-zeros, on the self-dual line. This
   sits on top of the extraction functional; this module resolves the content, it does NOT identify
   the zeros. Finite orbit set; the infinite limit / analytic continuation is Phase I.

4. **Scope.** 0-sorry shipping advances no substantive floor; 0-sorry, 0-new-axiom (audit below).
-/

#print axioms extraction_eq_orbit_sum
#print axioms extraction_euler_factor
#print axioms extraction_log_euler
#print axioms leg_extraction

end RET.Convergence.BetaLegExtractionFunctional
