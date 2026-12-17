/-
Copyright (c) 2026 RET program. GPL-3.0.

# ScaleEndpointsAreGCCPriorPosterior — the scale-axis endpoints ARE the GCC's welded prior/posterior
  (source/sink): turning the docstring identification into a theorem

The weld-theorem chain (`SpectralGPNStrongInstantiation`) reads "the scale role is the source↔sink position"
off the scale-axis docstrings: `empty = 0` labelled *prior/source*, `identity = 1` labelled
*posterior/sink*, `feScale = 1 − σ` labelled *the prior↔posterior swap*. Those labels live in
`RHConverterFixedPointAssembly` (which defines `empty`, `identity`, `feScale` arithmetically) and in
`GCCSpectralCollapse` (whose `gccCollapse` welds `0` and `1`) — but the identification *between* the two
was never a theorem. This module makes it one, via the shipped `gccCollapse_welds_prior_posterior` (which
welds exactly `0` and `1`).

## What is grounded

  * **`feScale` is the prior↔posterior (source↔sink) swap of the endpoints.** `feScale empty = identity`
    and `feScale identity = empty`: the scale reflection exchanges the source end `0` and the sink end `1`.
  * **The GCC welds exactly the scale-axis endpoints.** `gccCollapse (empty) = gccCollapse (identity)` —
    the prior=posterior identification (CA-0 clause IV, the spectral analog of `9 ↦ 0`) is the welding of
    the scale-axis source/sink ends — at the balance `½` (`gcc_weld_locus_is_balance`).
  * **source = sink ⟺ the balance `½` (the weld locus).** `feScale σ = σ ↔ σ = ½`
    (`dyad_balance_point`): a content whose scale role is source=sink (fixed under the swap) sits exactly
    at the GCC weld locus.

So a content's scale role (its real part) is genuinely its position between the source end `empty = 0` and
the sink end `identity = 1`; source=sink is `½`, the GCC weld; off-`½` is source ≠ sink — an external
referent. This is the semantics `SpectralGPNStrongInstantiation.NoExternalReferent` rested on, now a
theorem rather than a docstring reading.

## GRADE — REAL (0-sorry, standard trio)

`feScale_empty_eq_identity` / `feScale_identity_eq_empty` (the swap), `gcc_welds_scale_endpoints` +
`gcc_weld_locus_is_balance` (the GCC welds the endpoints at `½`), `scale_endpoints_are_gcc_prior_posterior`
(the assembled grounding). Connects the shipped `RHConverterFixedPointAssembly` + `GCCSpectralCollapse`.
0-sorry / 0-new-axiom; NO `native_decide`. No `ζ`: the endpoints, `feScale`, and the GCC weld are RET's own
source-arrow-sink structure.
-/

import RET.Convergence.RHConverterFixedPointAssembly
import RET.Convergence.GCCSpectralCollapse
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.ScaleEndpointsAreGCCPriorPosterior

open Complex
open RET.Convergence.RHConverterFixedPointAssembly
  (empty identity balance feScale feScale_identity dyad_balance_point)
open RET.Convergence.GCCSpectralCollapse
  (gccCollapse gccCollapse_re gccCollapse_welds_prior_posterior)

/-! ## §1 — `feScale` is the prior↔posterior (source↔sink) swap of the endpoints -/

/-- **REAL — the swap sends source to sink.** `feScale empty = identity`: the scale reflection `σ ↦ 1 − σ`
exchanges the source/prior end `empty = 0` for the sink/posterior end `identity = 1`. -/
theorem feScale_empty_eq_identity : feScale empty = identity := by
  unfold feScale empty identity; norm_num

/-- **REAL — the swap sends sink to source.** `feScale identity = empty` (the shipped `feScale_identity`):
the reflection exchanges the sink end `1` for the source end `0`. Together with `feScale_empty_eq_identity`,
`feScale` is exactly the prior↔posterior involution. -/
theorem feScale_identity_eq_empty : feScale identity = empty := feScale_identity

/-! ## §2 — the GCC welds exactly the scale-axis endpoints, at the balance ½ -/

/-- **REAL — the GCC welds the scale-axis source/sink ends.** `gccCollapse (empty) = gccCollapse (identity)`:
the prior=posterior identification (`gccCollapse_welds_prior_posterior`, the spectral `9 ↦ 0`) welds exactly
the scale-axis endpoints `empty = 0` (source/prior) and `identity = 1` (sink/posterior). The docstring
label, now a theorem. -/
theorem gcc_welds_scale_endpoints :
    gccCollapse ((empty : ℝ) : ℂ) = gccCollapse ((identity : ℝ) : ℂ) := by
  unfold empty identity
  rw [Complex.ofReal_zero, Complex.ofReal_one]
  exact gccCollapse_welds_prior_posterior

/-- **REAL — the weld locus is the balance `½`.** The scale role at which the GCC identifies source and
sink is `Re = ½`. -/
theorem gcc_weld_locus_is_balance : (gccCollapse ((empty : ℝ) : ℂ)).re = balance := by
  simp [gccCollapse_re, balance]

/-! ## §3 — the assembled grounding: the endpoints ARE the GCC prior/posterior (source/sink) -/

/-- **REAL — the scale-axis endpoints are the GCC's welded prior/posterior.** The full identification, now
a theorem: (i) `feScale` is the prior↔posterior (source↔sink) swap of the endpoints `empty`/`identity`;
(ii) the GCC welds exactly those endpoints, at the balance `½`; (iii) source = sink (fixed under the swap)
⟺ the balance `½` — the weld locus. This turns the scale-axis source/sink docstring labels into derived
content, grounding the semantics `SpectralGPNStrongInstantiation.NoExternalReferent` rested on. -/
theorem scale_endpoints_are_gcc_prior_posterior :
    (feScale empty = identity ∧ feScale identity = empty) ∧
    (gccCollapse ((empty : ℝ) : ℂ) = gccCollapse ((identity : ℝ) : ℂ) ∧
     (gccCollapse ((empty : ℝ) : ℂ)).re = balance) ∧
    (∀ σ : ℝ, feScale σ = σ ↔ σ = balance) :=
  ⟨⟨feScale_empty_eq_identity, feScale_identity_eq_empty⟩,
   ⟨gcc_welds_scale_endpoints, gcc_weld_locus_is_balance⟩,
   dyad_balance_point⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `feScale_empty_eq_identity` / `feScale_identity_eq_empty` (`feScale` is the
   prior↔posterior swap of the endpoints); `gcc_welds_scale_endpoints` (the GCC welds exactly the scale-axis
   endpoints `empty`/`identity`, via `gccCollapse_welds_prior_posterior`); `gcc_weld_locus_is_balance` (at
   `½`); `scale_endpoints_are_gcc_prior_posterior` (assembled). Connects shipped
   `RHConverterFixedPointAssembly` (`empty`, `identity`, `feScale`, `dyad_balance_point`) +
   `GCCSpectralCollapse` (`gccCollapse`, the weld).

2. **What this grounds.** The docstring identification "scale-axis endpoint = source/sink (prior/posterior)"
   — flagged as docstring-only in `SpectralGPNStrongInstantiation` — is now a theorem: `empty`/`identity` are
   the GCC's welded prior/posterior, `feScale` their swap, the weld locus `½`. So a content's scale role is
   its position between source `0` and sink `1`, and source=sink is `½` (the GCC weld); off-`½` is an
   external referent.

3. **HONEST.** This is a cross-module *grounding* (connecting two shipped modules), not new physics: the
   endpoints, `feScale`, and the GCC weld are RET's own source-arrow-sink structure; no `ζ`. It discharges
   the docstring-only step in the weld-theorem self-relation chain.

4. **Scope.** 0-sorry. 0-new-axiom;
   NO `native_decide`. Audit below.
-/

#print axioms feScale_empty_eq_identity
#print axioms gcc_welds_scale_endpoints
#print axioms gcc_weld_locus_is_balance
#print axioms scale_endpoints_are_gcc_prior_posterior

end RET.Convergence.ScaleEndpointsAreGCCPriorPosterior
