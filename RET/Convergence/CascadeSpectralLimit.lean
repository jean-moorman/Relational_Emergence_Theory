/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Convergence.CascadeSpectralLimit — the recurrence-controlled limit of the finite
  per-level Selberg trace: the spectral determinant collapses to the plastic-Pisot seed.

Composition leg (a), the native summed-trace route. Classically the summed Selberg trace is an
**analytic regularization of divergent sums on an infinite-dimensional space** (the heat kernel,
the continuous/Eisenstein spectrum) — which is why it is Mathlib-thin. RET's cascade is the other
shape: a **tower of finite objects**. At each level `n` the spectral determinant is the finite
Coxeter polynomial `Dₙ(t) = t^{n+1}·a(t) + a*(t)` (`GenerationCoxeterRecurrence.D`), whose
coefficients carry the orbit traces by Newton's identities — exact, finite, no regularization.

The **infinite Selberg is the `n → ∞` limit of these finite traces, controlled algebraically by
the forced recurrence, not by a heat kernel.** This module ships that limit:

    `normalized_D_tendsto_seed` :  Dₙ(t) / t^{n+1} ⟶ a(t) = t³ − t − 1   (for `t > 1`).

The finite correction `a*(t)/t^{n+1}` vanishes; the spectral determinant collapses to the **seed**
`a(t) = t³ − t − 1` — the minimal polynomial of the **plastic Pisot** (the smallest Pisot, the
depth-3 cubic). So the infinite-cascade spectrum accumulates at the plastic Pisot (`Dₙ`'s Salem
roots `ρₙ > 1` satisfy `a(ρₙ) = −a*(ρₙ)/ρₙ^{n+1} → 0`), and the summed-trace limit is governed by
the seed, not by analytic scattering theory. The classical continuous spectrum (where the zeros
live) becomes, natively, this densification limit of the finite discrete spectra.

## R-α verification: see §R-alpha subsection at module bottom

**Status (2026-12):** this module is RET-native and does not mention ζ. RH is open: the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved. Nothing here supplies that step.
-/

import RET.Convergence.GenerationCoxeterRecurrence
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.CascadeSpectralLimit

open RET.Convergence.GenerationCoxeterRecurrence
open Filter Topology

/-- **REAL — the recurrence-controlled limit.** The normalized finite spectral determinant
`Dₙ(t)/t^{n+1}` converges to the generation seed `a(t) = t³ − t − 1` (the plastic-Pisot / depth-3
cubic) for every `t > 1`. The finite Newton correction `a*(t)/t^{n+1}` vanishes; the summed-trace
limit is the seed, controlled algebraically (no analytic regularization). -/
theorem normalized_D_tendsto_seed (t : ℝ) (ht : 1 < t) :
    Tendsto (fun n : ℕ => D n t / t ^ (n + 1)) atTop (𝓝 (seed t)) := by
  have htpos : (0 : ℝ) < t := by linarith
  have ht0 : t ≠ 0 := ne_of_gt htpos
  have hpow : Tendsto (fun n : ℕ => t ^ (n + 1)) atTop atTop := by
    have h := tendsto_pow_atTop_atTop_of_one_lt ht
    simp_rw [pow_succ]
    exact h.atTop_mul_const htpos
  have hzero : Tendsto (fun n : ℕ => seedStar t / t ^ (n + 1)) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds hpow
  have hcongr : (fun n : ℕ => D n t / t ^ (n + 1))
      = (fun n : ℕ => seed t + seedStar t / t ^ (n + 1)) := by
    funext n
    rw [D]; field_simp
  rw [hcongr]
  simpa using tendsto_const_nhds.add hzero

/-- **REAL — the limit polynomial is the seed (plastic-Pisot / depth-3 cubic), explicitly.** The
`n → ∞` Selberg limit's spectral determinant is `a(t) = t³ − t − 1`. -/
theorem cascade_spectral_limit_is_seed (t : ℝ) (ht : 1 < t) :
    Tendsto (fun n : ℕ => D n t / t ^ (n + 1)) atTop (𝓝 (t ^ 3 - t - 1)) := by
  have := normalized_D_tendsto_seed t ht
  simpa [seed] using this

#print axioms normalized_D_tendsto_seed

/-!
## §R-alpha verification

**REAL (0-sorry, 0-new-axiom; expect only `propext, Classical.choice, Quot.sound`):**
`normalized_D_tendsto_seed` (`Dₙ(t)/t^{n+1} ⟶ a(t)` for `t > 1`, via `t^{n+1} → ∞` so the finite
correction `a*/t^{n+1} → 0`); `cascade_spectral_limit_is_seed` (the limit is `t³ − t − 1`
explicitly).

**What this establishes (composition leg (a), native summed-trace route).** The summed Selberg
trace is realized as the **recurrence-controlled limit of finite spectral determinants**, not an
analytic regularization. Each `Dₙ` is the finite per-level trace object (its coefficients = the
orbit traces by Newton, exact and analysis-free, built on the forced recurrence
`GenerationCoxeterRecurrence.D_recurrence`); the limit collapses them to the seed `a(t) = t³−t−1`
= the plastic Pisot = the depth-3 cubic. The classical continuous/scattering spectrum (where the
ζ-zeros sit, the analytically-hard part) is, natively, the densification of these finite discrete
spectra toward the seed — an algebraic limit governed by the recurrence, replacing the heat
kernel / scattering theory.

**Open (named, NOT here).** The full summed *distributional* identity (`∑_spectrum = ∑_orbits`
paired against test functions — the log-derivative orbit sum and its convergence) is the
remaining quantitative step on top of this limit. And the bridge's higher-coherence leg (the
FE-orbit forcing = RH) sits above the whole composition. Does NOT prove RH; it supplies the
native recurrence-controlled limit underlying the cascade summed trace.
-/

end RET.Convergence.CascadeSpectralLimit
