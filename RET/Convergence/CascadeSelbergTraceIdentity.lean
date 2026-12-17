/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Convergence.CascadeSelbergTraceIdentity — composition leg (a), the quantitative ∑=∑:
  the cascade dynamical zeta's log IS the orbit sum, exactly (as a `HasSum`).

The native route the maintainer named: the cascade dynamical zeta `Z(s) = ∏_γ (1 − e^{−s·ℓ_γ})⁻¹`
over the systole spectrum (orbit lengths `ℓ_γ = log ρ_γ`, `ρ_γ` the Salem radii), its **log = the
orbit sum** (the von Mangoldt / trace–log–det form), with the recurrence-controlled limit
(`CascadeSpectralLimit`) as the convergence control. Here is that identity, finite and exact —
**no analytic regularization**, just the log series summed over the (finite) orbit set:

    `cascade_selberg_trace` :
      HasSum (fun j => ∑_{γ∈S} e^{−(j+1)·s·ℓ_γ}/(j+1))  (∑_{γ∈S} −log(1 − e^{−s·ℓ_γ})).

The **left side** is the orbit sum — over primitive orbits `γ` and their iterates `j+1`, the
geodesic-length weights `e^{−(j+1)sℓ_γ}` (the geometric/orbit side). The **right side** is
`log Z(s)` — the log of the cascade dynamical zeta `∏_γ(1 − e^{−sℓ_γ})⁻¹` (the
spectral-determinant / zeta side). Their equality is the cascade Selberg trace identity (∑=∑),
proven from the log series (`hasSum_pow_div_log_of_abs_lt_one`) summed over orbits (`hasSum_sum`).

Anchored at the cat-map systole `ℓ₀ = 2 log φ` (`catmap_systole_pos`, the shipped generative-rate
geodesic, `ρ₀ = φ²`). The finite identity is exact; the infinite cascade is its limit, controlled
algebraically by the forced recurrence (`GenerationCoxeterRecurrence` / `CascadeSpectralLimit`),
NOT by a heat kernel — which is why this is native and not Mathlib-thin.

## R-α verification: see §R-alpha subsection at module bottom

**Status (2026-12):** this module is RET-native and does not mention ζ. RH is open: the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved. Nothing here supplies that step.
-/

import RET.Convergence.GL2ZMobiusOrbits
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.CascadeSelbergTraceIdentity

open RET.Convergence

/-- **REAL (the quantitative ∑=∑) — the cascade Selberg trace identity.** For a finite orbit set
`S` with positive geodesic lengths `ℓ` and `s > 0` (the dynamical-zeta convergence regime), the
**orbit sum** (left: over orbits and iterates) equals `log Z(s)` (right: the log of the dynamical
zeta `∏_γ (1 − e^{−sℓ_γ})⁻¹`), exactly, as a `HasSum`. The trace–log–det / von Mangoldt identity,
finite and analysis-free. -/
theorem cascade_selberg_trace {ι : Type*} (S : Finset ι) (ℓ : ι → ℝ) (s : ℝ)
    (hℓ : ∀ k ∈ S, 0 < ℓ k) (hs : 0 < s) :
    HasSum (fun j : ℕ => ∑ k ∈ S, Real.exp (-s * ℓ k) ^ (j + 1) / (j + 1))
      (∑ k ∈ S, -Real.log (1 - Real.exp (-s * ℓ k))) := by
  refine hasSum_sum (fun k hk => ?_)
  refine Real.hasSum_pow_div_log_of_abs_lt_one ?_
  rw [abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (by nlinarith [mul_pos hs (hℓ k hk)])

/-- **REAL (anchor) — the cat-map systole is a positive geodesic length.** `ℓ₀ = 2 log φ > 0`
(the shipped generative-rate systole, `ρ₀ = φ²`); the cascade Selberg trace applies to the
systole spectrum, whose level-0 length is this. -/
theorem catmap_systole_pos : 0 < 2 * Real.log GL2ZMobiusOrbits.phi := by
  have := Real.log_pos GL2ZMobiusOrbits.one_lt_phi; linarith

/-- **REAL (assembled) — composition leg (a) quantitative.** The cascade Selberg trace identity
(orbit sum = `log Z(s)`, exact `HasSum`) holds for every finite systole spectrum at `s > 0`, and
the cat-map seed length `2 log φ` is a valid (positive) orbit length. -/
theorem cascade_selberg_trace_anchored {ι : Type*} (S : Finset ι) (ℓ : ι → ℝ) (s : ℝ)
    (hℓ : ∀ k ∈ S, 0 < ℓ k) (hs : 0 < s) :
    (HasSum (fun j : ℕ => ∑ k ∈ S, Real.exp (-s * ℓ k) ^ (j + 1) / (j + 1))
        (∑ k ∈ S, -Real.log (1 - Real.exp (-s * ℓ k)))) ∧
      0 < 2 * Real.log GL2ZMobiusOrbits.phi :=
  ⟨cascade_selberg_trace S ℓ s hℓ hs, catmap_systole_pos⟩

#print axioms cascade_selberg_trace

/-!
## §R-alpha verification

**REAL (0-sorry, 0-new-axiom; expect only `propext, Classical.choice, Quot.sound`):**
`cascade_selberg_trace` (the finite cascade Selberg trace identity / trace–log–det: the orbit sum
`∑_γ ∑_j e^{−(j+1)sℓ_γ}/(j+1)` equals `log Z(s) = ∑_γ −log(1−e^{−sℓ_γ})`, as a `HasSum`, via the
log series `hasSum_pow_div_log_of_abs_lt_one` summed over orbits by `hasSum_sum`);
`catmap_systole_pos` (`2 log φ > 0`, the seed length); `cascade_selberg_trace_anchored`
(assembled).

**What this establishes (composition leg (a), quantitative ∑=∑).** The summed Selberg trace is
realized *exactly* as a `HasSum`: the geometric orbit sum (over the systole spectrum and orbit
iterates) equals the log of the cascade dynamical zeta. No heat kernel, no analytic
regularization — the log series summed over the finite orbit set. The dictionary
(`CascadeSelbergPairing`: `ℓ = log ρ`, `ρ+1/ρ = 2cosh ℓ`) gives the spectral↔orbit correspondence;
the forced recurrence (`GenerationCoxeterRecurrence`) gives the inter-level law; the
recurrence-controlled limit (`CascadeSpectralLimit`) gives the convergence as the orbit set → ∞.
Together these are the composition leg's middle (a): the discrete↔spectral pairing, made
quantitative.

**Open (named, NOT here).** The full *infinite* distributional trace (the orbit-set → ∞ limit of
this `HasSum`, and the eigenvalue-sum side of Selberg) is the limit of these finite identities,
controlled by `CascadeSpectralLimit` — the quantitative tail. And the bridge's higher-coherence
leg (the FE-orbit forcing = RH) sits above the whole composition. Does NOT prove RH; it supplies
the exact finite ∑=∑ that the cascade summed trace is the limit of.
-/

end RET.Convergence.CascadeSelbergTraceIdentity
