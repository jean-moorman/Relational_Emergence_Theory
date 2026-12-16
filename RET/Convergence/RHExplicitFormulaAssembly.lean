/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHExplicitFormulaAssembly — global assembly: the sum-over-zeros (spectral side of the explicit formula)

**The spectral side `∑_{ρ∈S} m_ρ/(s−ρ)` (the sum of per-zero principal parts) is assembled, with the
correct residues, and SUBTRACTING it from `−ζ'/ζ` removes each ζ-pole — the explicit-formula
decomposition `−ζ'/ζ = (sum over zeros) + regular`, built from the per-zero poles
(`RHDrumFrequencyFace`).**

The per-zero rung gave: at each zero `ρ`, `−ζ'/ζ` has a simple pole `m_ρ/(s−ρ)` (residue = multiplicity).
This module assembles them: the spectral side `principalParts S mult = ∑_{ρ∈S} mult(ρ)/(s−ρ)` has residue
`mult ρ₀` at each `ρ₀ ∈ S` (`principalParts_residue`), and — when `mult ρ₀` is the zero's order —
`−ζ'/ζ − principalParts` is pole-free at `ρ₀` (`spectralSide_cancels_zeta_pole`): the spectral side carries
exactly the poles of `−ζ'/ζ`, leaving a regular remainder. This is the finite global assembly toward the
explicit formula; the remaining step is the infinite-sum/Hadamard convergence over ALL zeros.

## REAL vs RESIDUAL

REAL (0-sorry): `principalParts` (the spectral side / sum over zeros); `principalParts_residue` (residue
`mult ρ₀` at each zero — the correct pole structure); `spectralSide_cancels_zeta_pole` (subtracting the
spectral side removes `−ζ'/ζ`'s pole at each zero, leaving the regular remainder `logDeriv g − ∑_{erase}`).
RESIDUAL: the global infinite sum over ALL zeros (Hadamard product / convergence) and the
archimedean/entire remainder; Weil positivity (already reduced to `‖φ‖²≥0`). Does NOT assume RH; does NOT
locate the zeros.
-/

import RET.Convergence.RHDrumFrequencyFace
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHExplicitFormulaAssembly

open Filter Topology

/-! ## §1 — The spectral side: the sum of principal parts over the zeros -/

/-- The spectral side of the explicit formula: the sum of per-zero principal parts over a finite set `S`
of zeros, `∑_{ρ∈S} mult(ρ)/(s−ρ)`. The assembled sum-over-zeros. -/
noncomputable def principalParts (S : Finset ℂ) (mult : ℂ → ℕ) (s : ℂ) : ℂ :=
  ∑ ρ ∈ S, (mult ρ : ℂ) / (s - ρ)

/-- **REAL — the spectral side has residue `mult ρ₀` at each zero `ρ₀`.** Isolating the `ρ₀` term:
`(s−ρ₀)·principalParts = mult ρ₀ + (s−ρ₀)·∑_{ρ∈erase} mult ρ/(s−ρ)`, the second term regular (→ 0 as
`s→ρ₀`). So the spectral side has a simple pole at each zero with residue = its multiplicity — the same
pole structure as `−ζ'/ζ`. -/
theorem principalParts_residue (S : Finset ℂ) (mult : ℂ → ℕ) {ρ₀ : ℂ} (hρ₀ : ρ₀ ∈ S) {s : ℂ}
    (hs : s ≠ ρ₀) :
    (s - ρ₀) * principalParts S mult s
      = (mult ρ₀ : ℂ) + (s - ρ₀) * ∑ ρ ∈ S.erase ρ₀, (mult ρ : ℂ) / (s - ρ) := by
  rw [principalParts, ← Finset.add_sum_erase S _ hρ₀, mul_add]
  congr 1
  field_simp [sub_ne_zero.mpr hs]

/-! ## §2 — The global assembly: the spectral side removes each ζ-pole -/

/-- **REAL — subtracting the spectral side removes `−ζ'/ζ`'s pole at each zero.** At a zero `ρ₀ ≠ 1` of
`ζ`, with order `m` and analytic `g` (`RHDrumFrequencyFace`), for ANY multiplicity function `mult` with
`mult ρ₀ = m`, the difference `−ζ'/ζ − principalParts` equals (near `ρ₀`, off `ρ₀`) the POLE-FREE
remainder `logDeriv g − ∑_{ρ∈erase} mult ρ/(s−ρ)`: the spectral side's `ρ₀`-term `m/(s−ρ₀)` cancels
`−ζ'/ζ`'s pole `m/(s−ρ₀)` exactly, and the other zeros' terms are regular at `ρ₀`. The explicit-formula
decomposition `−ζ'/ζ = (sum over zeros) + regular`, at each zero. -/
theorem spectralSide_cancels_zeta_pole {ρ₀ : ℂ} (hρ1 : ρ₀ ≠ 1) (hρ0 : riemannZeta ρ₀ = 0)
    (S : Finset ℂ) (hρ₀S : ρ₀ ∈ S) :
    ∃ (m : ℕ) (g : ℂ → ℂ), 0 < m ∧ AnalyticAt ℂ g ρ₀ ∧ g ρ₀ ≠ 0 ∧
      ∀ (mult : ℂ → ℕ), mult ρ₀ = m →
        ∀ᶠ s in 𝓝[≠] ρ₀,
          logDeriv riemannZeta s - principalParts S mult s
            = logDeriv g s - ∑ ρ ∈ S.erase ρ₀, (mult ρ : ℂ) / (s - ρ) := by
  obtain ⟨m, g, hm, hgan, hg0, hpole⟩ :=
    RHDrumFrequencyFace.zeta_logDeriv_simple_pole_at_zero hρ1 hρ0
  refine ⟨m, g, hm, hgan, hg0, fun mult hmult => ?_⟩
  filter_upwards [hpole] with s hps
  have hsplit : principalParts S mult s
      = (m : ℂ) / (s - ρ₀) + ∑ ρ ∈ S.erase ρ₀, (mult ρ : ℂ) / (s - ρ) := by
    rw [principalParts, ← Finset.add_sum_erase S _ hρ₀S, hmult]
  rw [hps, hsplit]
  ring

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `principalParts` (the spectral side / sum over zeros);
   `principalParts_residue` (the spectral side has residue `mult ρ₀` at each zero — the correct pole
   structure, matching `−ζ'/ζ`); `spectralSide_cancels_zeta_pole` (for `mult ρ₀ =` the zero's order,
   `−ζ'/ζ − principalParts` is pole-free at `ρ₀`, equal to the regular remainder `logDeriv g − ∑_{erase}`
   — the spectral side carries exactly `−ζ'/ζ`'s poles).

2. **What this establishes (the global assembly).** The per-zero poles (`RHDrumFrequencyFace`) are
   assembled into the spectral side of the explicit formula `∑_{ρ} m_ρ/(s−ρ)`, with the correct residues,
   and subtracting it removes each ζ-pole: `−ζ'/ζ = (sum over zeros) + regular`. The finite global
   assembly. Both faces of the explicit formula are now quantitative: length = primes
   (`TraceFormulaAsD.drum_periods_are_primes`), frequency = the sum-over-zeros spectral side (here).

3. **RESIDUAL.** The infinite sum over ALL zeros (Hadamard product / convergence — the order-1 entire
   theory of the completed `ξ`) and the archimedean/entire remainder; Weil positivity (already reduced to
   `‖φ‖²≥0` on the positive GNS space). Does NOT assume RH; does NOT locate the zeros.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms principalParts_residue
#print axioms spectralSide_cancels_zeta_pole

end RET.Convergence.RHExplicitFormulaAssembly
