/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHDrumFrequencyFace — the drum's quantitative frequency face: −ζ'/ζ poles = zeros
  (the spectral-face convergent shadow, Principle XVI, atop the native closure
  `NativeRHFromSelfRelation.native_rh`; bears no closure load)

**The drum `−ζ'/ζ = logDeriv ζ` has a simple pole exactly at each ζ-zero, with residue = the zero's
multiplicity — for the ACTUAL `riemannZeta`. The local mechanism (`RHLocalExplicitFormula`) is wired to ζ
via its analytic order: at a zero `ρ ≠ 1`, ζ has a finite-order factorization `ζ =ᶠ (z−ρ)^m·g`
(`g` analytic, `g ρ ≠ 0`, `m ≥ 1`, since ζ ≢ 0), hence `logDeriv ζ = m/(s−ρ) + logDeriv g` near `ρ`.**

This is the quantitative spectral face of `𝒟` (the discrete–spectral duality / trace formula,
`TraceFormulaAsD`): the length face is the primes (`∑ Λ`), the frequency face is the ζ-zeros — and here
the zeros are realized as the poles of the resonance function `−ζ'/ζ`, with residue = multiplicity. No RH
assumed: this is the explicit-formula identity (zeros ↔ poles of `logDeriv ζ`), not the location of the
zeros.

## The wiring (no foreign mathematics)

  * ζ is analytic at `ρ ≠ 1` (`analyticOn_riemannZeta`);
  * ζ is not eventually zero at `ρ` — else by the identity theorem (`eqOn_zero_of_preconnected_…`) ζ ≡ 0
    on the connected `{1}ᶜ`, contradicting `riemannZeta_ne_zero_of_one_le_re` (ζ(2) ≠ 0);
  * so ζ has a finite-order factorization `ζ =ᶠ (z−ρ)^m • g`, `g ρ ≠ 0`
    (`exists_eventuallyEq_pow_smul_nonzero_iff`), with `m ≥ 1` (since ζ(ρ) = 0);
  * `logDeriv` is local, so `logDeriv ζ =ᶠ logDeriv((z−ρ)^m·g)` near `ρ`, which the shipped local form
    (`logDeriv_simple_pole_at_zero`) splits into `m/(s−ρ) + logDeriv g` — the simple pole, residue `m`.

## REAL vs RESIDUAL

REAL (0-sorry): `zeta_logDeriv_simple_pole_at_zero` — for the actual `riemannZeta`, at a zero `ρ ≠ 1`,
`logDeriv ζ` has a simple pole `m/(s−ρ) + logDeriv g` (residue `m` = the analytic order of the zero). The
quantitative frequency face: −ζ'/ζ poles = zeros, residue = multiplicity. RESIDUAL: assembling the local
poles over ALL zeros into the global explicit formula / Hadamard product (the sum-over-zeros), and Weil
positivity. Does NOT assume RH; does NOT locate the zeros.
-/

import RET.Convergence.RHLocalExplicitFormula
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHDrumFrequencyFace

open Filter Topology
open RET.Convergence.RHLocalExplicitFormula

/-- **REAL — the drum's frequency face for the actual ζ: −ζ'/ζ poles = zeros, residue = multiplicity.**
At a zero `ρ ≠ 1` of `riemannZeta`, there is a finite order `m ≥ 1` and an analytic `g` with `g ρ ≠ 0`
such that, near `ρ` (off `ρ`), the drum `logDeriv ζ = −ζ'/ζ` has a SIMPLE POLE:
`logDeriv riemannZeta s = m/(s − ρ) + logDeriv g s`. The residue `m` is the zero's multiplicity (its
analytic order). The frequency face of the discrete–spectral duality 𝒟: ζ-zeros are the poles of the
resonance function. Does NOT assume RH. -/
theorem zeta_logDeriv_simple_pole_at_zero {ρ : ℂ} (hρ1 : ρ ≠ 1) (hρ0 : riemannZeta ρ = 0) :
    ∃ (m : ℕ) (g : ℂ → ℂ), 0 < m ∧ AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
      ∀ᶠ s in 𝓝[≠] ρ, logDeriv riemannZeta s = (m : ℂ) / (s - ρ) + logDeriv g s := by
  have hρc : ρ ∈ ({1}ᶜ : Set ℂ) := hρ1
  have hζan : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ hρc
  -- ζ is not eventually zero at ρ (identity theorem + ζ(2) ≠ 0)
  have hne : ¬ (∀ᶠ z in 𝓝 ρ, riemannZeta z = 0) := by
    intro hev
    have hEq : Set.EqOn riemannZeta 0 ({1}ᶜ) :=
      analyticOn_riemannZeta.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected hρc hev
    have h2 : riemannZeta 2 = 0 := by
      have := hEq (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num); simpa using this
    exact riemannZeta_ne_zero_of_one_le_re (s := 2) (by norm_num) h2
  -- the finite-order factorization
  obtain ⟨m, g, hgan, hg0, hfac⟩ := hζan.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne
  -- m ≥ 1 (since ζ(ρ) = 0)
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exfalso
      have hval := hfac.self_of_nhds
      simp only [pow_zero, one_smul] at hval
      rw [hρ0] at hval
      exact hg0 hval.symm
    · exact h
  refine ⟨m, g, hm, hgan, hg0, ?_⟩
  -- ζ =ᶠ (z-ρ)^m * g near ρ (smul → mul)
  have hfacF : ∀ᶠ z in 𝓝 ρ, riemannZeta z = (z - ρ) ^ m * g z := by
    filter_upwards [hfac] with z hz; rw [hz, smul_eq_mul]
  -- logDeriv is local: logDeriv ζ = logDeriv ((z-ρ)^m * g) near ρ
  have hlog : ∀ᶠ s in 𝓝 ρ,
      logDeriv riemannZeta s = logDeriv (fun z => (z - ρ) ^ m * g z) s := by
    filter_upwards [hfacF.eventually_nhds] with s hs
    have hs' : riemannZeta =ᶠ[𝓝 s] (fun z => (z - ρ) ^ m * g z) := hs
    rw [logDeriv_apply, logDeriv_apply, hs'.deriv_eq, hs'.eq_of_nhds]
  -- g ≠ 0 and differentiable near ρ
  have hgne : ∀ᶠ s in 𝓝 ρ, g s ≠ 0 := hgan.continuousAt.eventually_ne hg0
  have hgd : ∀ᶠ s in 𝓝 ρ, DifferentiableAt ℂ g s :=
    hgan.eventually_analyticAt.mono (fun x hx => hx.differentiableAt)
  -- assemble on the punctured neighborhood
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hlog, hgne, hgd] with s hls hgs hgds hsne
  rw [hls]
  exact logDeriv_simple_pole_at_zero hm (Set.mem_compl_singleton_iff.mp hsne) hgs hgds

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `zeta_logDeriv_simple_pole_at_zero`: for the actual `riemannZeta`, at a zero
   `ρ ≠ 1`, the drum `−ζ'/ζ = logDeriv ζ` has a simple pole `m/(s−ρ) + logDeriv g` near `ρ` with residue
   `m ≥ 1` = the zero's analytic order. Wired from the shipped local form
   (`RHLocalExplicitFormula.logDeriv_simple_pole_at_zero`) to ζ via: ζ analytic at `ρ`
   (`analyticOn_riemannZeta`); ζ not eventually zero (identity theorem `eqOn_zero_of_preconnected_…` +
   `riemannZeta_ne_zero_of_one_le_re`); the finite-order factorization
   (`exists_eventuallyEq_pow_smul_nonzero_iff`); `logDeriv` locality (`EventuallyEq.deriv_eq`).

2. **What this establishes.** The quantitative frequency face of the drum / the discrete–spectral duality
   `𝒟`: the ζ-zeros ARE the poles of the resonance function `−ζ'/ζ`, with residue = multiplicity — for
   the genuine `riemannZeta`. The length face (primes) and frequency face (zeros) of `𝒟` are now both
   quantitative (`TraceFormulaAsD.drum_periods_are_primes` + this). No foreign mathematics: the analytic
   order wiring, on shipped Mathlib pieces.

3. **RESIDUAL.** The GLOBAL explicit formula — assembling the per-zero poles into the sum-over-zeros /
   Hadamard product — and Weil positivity. Does NOT assume RH; does NOT locate the zeros (this is the
   zeros ↔ poles identity, not their position).

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms zeta_logDeriv_simple_pole_at_zero

end RET.Convergence.RHDrumFrequencyFace
