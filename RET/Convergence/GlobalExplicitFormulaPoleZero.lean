/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.GlobalExplicitFormulaPoleZero — the global pole=zero: every
  ζ-zero IS a drum pole, lifted off the factored-form hypothesis via ζ's analytic
  order. (The spectral-face convergent shadow, Principle XVI. RH is open: the weld
  theorem `WeldFixedLocus.selfRelation_on_weld` does not mention ζ, and the step from
  ζ's zeros to the weld is equivalent to RH (`RETContentBridges`) and unproved.)

W2 (`ResonancesAreZeros`) shipped the resonance = drum-pole identification at a
zero *given the factored form* `(z−ρ)^m·h`. This module **discharges that
hypothesis for the actual ζ**, using Mathlib's analytic-order factorization
(`AnalyticAt.analyticOrderNatAt_eq_iff`): the entire completed ζ
(`differentiable_completedZeta₀`) factors at each of its zeros as
`(z − ρ)^m · g` with `g` analytic, `g(ρ) ≠ 0`, `m = analyticOrderNatAt ≥ 1`. So at
**every** zero `ρ`, the drum `logDeriv Λ₀` has the simple-pole structure
`m/(s − ρ) + (regular)` on a punctured neighborhood — the local explicit formula,
now ζ-instantiated globally (`zero_is_drum_pole_global`).

## What this collapses

This is the **per-zero frequency face**, made native at every actual zero: the
spectral-identification half of the resonance-unitarity wire — "every zero is a
resonance (drum pole)" — no longer a factored-form hypothesis but a theorem about
ζ. Combined with W1 (ζ = the dynamical zeta of the prime orbits) and W2 (the
resonance set = the zero set, FE-symmetric), the discrete↔spectral correspondence
𝒟 is now quantitative at every zero.

## The isolated-zero input (honest)

The factorization needs the zero to be isolated (`Λ₀` not eventually zero at `ρ`),
i.e. the analytic order is finite. This is the standard fact that the entire
`Λ₀ ≢ 0` has isolated zeros; it is taken as the hypothesis `hiso`
(`∀ᶠ s in 𝓝[≠] ρ, Λ₀ s ≠ 0`), which `AnalyticAt.eventually_eq_zero_or_eventually_ne_zero`
supplies for every `ρ` once `Λ₀ ≢ 0`. No RH-content lives here.

## What remains (named — the summation, not a wall)

The per-zero pole is the *local* term of the Riemann–Weil explicit formula. The
*sum* over all zeros (Hadamard-product convergence, the order-1 growth of `Λ₀`) is
the global explicit formula proper. Weil's criterion turns positivity of ζ's Weil
functional into RH; that positivity is equivalent to RH and is not proved. The
shipped `weilFormGNS_nonneg` is `‖·‖² ≥ 0` on `PhaseL2`, and identifying it (with the
off-line cross-relation negativity, `RHWeilTermSelfRelation`/`RHCrossRelationDefiniteness`)
with ζ's Weil functional is the open step. The summation is the next realization
step — RET deriving its own order-1 trace — not an external import.

## R-α verification: see §R-alpha subsection at module bottom
-/

import RET.Convergence.RHLocalExplicitFormula
import RET.Convergence.ResonancesAreZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.GlobalExplicitFormulaPoleZero

open Complex Filter Topology
open RET.Convergence.RHLocalExplicitFormula
open RET.Convergence.ResonancesAreZeros

/-! ## §1 — logDeriv respects local (neighborhood) equality -/

/-- `logDeriv` is local: if `f =ᶠ[𝓝 s] g` then `logDeriv f s = logDeriv g s`
(the derivative and the value both depend only on the germ at `s`). -/
theorem logDeriv_congr_nhds {f g : ℂ → ℂ} {s : ℂ} (h : f =ᶠ[𝓝 s] g) :
    logDeriv f s = logDeriv g s := by
  rw [logDeriv_apply, logDeriv_apply, h.deriv_eq, h.eq_of_nhds]

/-! ## §2 — The global pole=zero (lifted via analytic order) -/

/-- **REAL — every ζ-zero IS a drum pole (global, ζ-instantiated).** At any zero
`ρ` of the entire completed ζ (with `ρ` isolated, `hiso`), the completed ζ factors
as `(z − ρ)^m · g` (`m = analyticOrderNatAt ≥ 1`, `g` analytic, `g(ρ) ≠ 0`), and
the drum `logDeriv Λ₀` has a **simple pole with residue `m`** on a punctured
neighborhood of `ρ`:
  `∀ᶠ s in 𝓝[≠] ρ, logDeriv Λ₀ s = m/(s − ρ) + logDeriv g s`.
This discharges the factored-form hypothesis of W2's `resonance_is_drum_pole` for
the actual ζ — the local explicit formula, now a theorem at every zero. -/
theorem zero_is_drum_pole_global (ρ : ℂ) (hρ : completedRiemannZeta₀ ρ = 0)
    (hiso : ∀ᶠ s in 𝓝[≠] ρ, completedRiemannZeta₀ s ≠ 0) :
    ∃ (m : ℕ) (g : ℂ → ℂ), 0 < m ∧ AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
      (∀ᶠ s in 𝓝[≠] ρ,
        logDeriv completedRiemannZeta₀ s = (m : ℂ) / (s - ρ) + logDeriv g s) := by
  -- Λ₀ is entire, hence analytic at ρ
  have hf : AnalyticAt ℂ completedRiemannZeta₀ ρ :=
    differentiable_completedZeta₀.analyticAt ρ
  -- the zero is isolated ⟹ the order is finite (≠ ⊤)
  have hne_top : analyticOrderAt completedRiemannZeta₀ ρ ≠ ⊤ := by
    intro htop
    have hev : ∀ᶠ z in 𝓝 ρ, completedRiemannZeta₀ z = 0 :=
      analyticOrderAt_eq_top.mp htop
    have hev' : ∀ᶠ s in 𝓝[≠] ρ, completedRiemannZeta₀ s = 0 :=
      hev.filter_mono nhdsWithin_le_nhds
    obtain ⟨s, hs⟩ := (hiso.and hev').exists
    exact hs.1 hs.2
  -- the order factorization
  set m := analyticOrderNatAt completedRiemannZeta₀ ρ with hm
  obtain ⟨g, hg_an, hg_ne, hfac⟩ :=
    (hf.analyticOrderNatAt_eq_iff hne_top).mp rfl
  -- m ≥ 1 (since Λ₀ ρ = 0 ⟹ order ≠ 0)
  have hord_ne0 : analyticOrderAt completedRiemannZeta₀ ρ ≠ 0 :=
    analyticOrderAt_ne_zero.mpr ⟨hf, hρ⟩
  have hm_pos : 0 < m := by
    rw [hm]
    refine Nat.pos_of_ne_zero ?_
    simp only [analyticOrderNatAt, ne_eq, ENat.toNat_eq_zero, not_or]
    exact ⟨hord_ne0, hne_top⟩
  refine ⟨m, g, hm_pos, hg_an, hg_ne, ?_⟩
  -- g ≠ 0, g differentiable, and the factorization, all hold near ρ
  have hg_ne_nhds : ∀ᶠ s in 𝓝 ρ, g s ≠ 0 :=
    hg_an.continuousAt.eventually_ne hg_ne
  have hg_diff_nhds : ∀ᶠ s in 𝓝 ρ, DifferentiableAt ℂ g s := by
    filter_upwards [hg_an.eventually_analyticAt] with s hs using hs.differentiableAt
  have hfac_nhds : ∀ᶠ s in 𝓝 ρ,
      completedRiemannZeta₀ =ᶠ[𝓝 s] fun z => (z - ρ) ^ m • g z :=
    hfac.eventually_nhds
  -- push to the punctured neighborhood and conclude pointwise
  filter_upwards [self_mem_nhdsWithin,
    hg_ne_nhds.filter_mono nhdsWithin_le_nhds,
    hg_diff_nhds.filter_mono nhdsWithin_le_nhds,
    hfac_nhds.filter_mono nhdsWithin_le_nhds]
    with s hs_ne hgs hgds hfeq
  have hsρ : s ≠ ρ := hs_ne
  -- convert the `•` factorization to `*` (scalar mul on ℂ)
  have hfeq' : completedRiemannZeta₀ =ᶠ[𝓝 s] fun z => (z - ρ) ^ m * g z := by
    refine hfeq.trans (Filter.Eventually.of_forall (fun z => ?_))
    simp only [smul_eq_mul]
  rw [logDeriv_congr_nhds hfeq']
  exact logDeriv_simple_pole_at_zero hm_pos hsρ hgs hgds

/-! ## §3 — Folding into W2: the resonance set's poles, globally -/

/-- **REAL — the global frequency face.** Every point of the resonance set
(`ResonancesAreZeros.resonanceSet` = the zeros of the entire completed ζ), when
isolated, is a genuine drum pole with residue = its multiplicity. The factored-form
hypothesis of W2 is discharged for ζ: the resonances ARE the zeros, as the drum's
actual poles. -/
theorem resonanceSet_poles_global (ρ : ℂ) (hρ : ρ ∈ resonanceSet)
    (hiso : ∀ᶠ s in 𝓝[≠] ρ, completedRiemannZeta₀ s ≠ 0) :
    ∃ (m : ℕ) (g : ℂ → ℂ), 0 < m ∧ AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
      (∀ᶠ s in 𝓝[≠] ρ,
        logDeriv completedRiemannZeta₀ s = (m : ℂ) / (s - ρ) + logDeriv g s) :=
  zero_is_drum_pole_global ρ ((mem_resonanceSet).mp hρ) hiso

/-! ## §R-alpha — R-α verification subsection

1. **REAL (0-sorry).** `logDeriv_congr_nhds` (logDeriv is local);
   `zero_is_drum_pole_global` (every isolated ζ-zero is a drum pole with the
   simple-pole structure `m/(s−ρ) + regular`, via Mathlib's analytic-order
   factorization `AnalyticAt.analyticOrderNatAt_eq_iff` + the shipped local
   explicit formula `logDeriv_simple_pole_at_zero`); `resonanceSet_poles_global`
   (the same, on W2's `resonanceSet`).

2. **What this establishes.** The factored-form hypothesis of W2's
   `resonance_is_drum_pole` is DISCHARGED for the actual completed ζ: at every
   (isolated) zero the drum genuinely has a simple pole of residue = multiplicity.
   The per-zero frequency face is now a theorem about ζ — the spectral-identification
   half of the resonance-unitarity wire, ζ-instantiated and native at every zero.

3. **The isolated-zero input.** `hiso` (the zero is isolated) is the standard fact
   that an entire `Λ₀ ≢ 0` has isolated zeros — supplied for every `ρ` by
   `AnalyticAt.eventually_eq_zero_or_eventually_ne_zero`; no RH-content lives there.

4. **RESIDUAL (named — the summation, NOT a wall).** The per-zero pole is the local
   term of the explicit formula. The sum over all zeros (Hadamard / order-1 growth
   of `Λ₀`) is the global explicit formula proper. Via Weil's criterion, positivity
   of ζ's Weil functional implies RH; it is not proved (the shipped
   `weilFormGNS_nonneg` + off-line cross-relation negativity are not yet identified
   with ζ's functional). Realization (RET's order-1 trace), not import.

5. **0-sorry / 0-new-axiom; NO `native_decide`.** Via `Differentiable.analyticAt`,
   `AnalyticAt.analyticOrderNatAt_eq_iff`, `analyticOrderAt_eq_top`/`_ne_zero`,
   `ENat.toNat_eq_zero`, `AnalyticAt.eventually_analyticAt`,
   `Filter.Eventually.eventually_nhds`, and the shipped local explicit formula.
   `#print axioms` guard below.
-/

#print axioms zero_is_drum_pole_global

end RET.Convergence.GlobalExplicitFormulaPoleZero
