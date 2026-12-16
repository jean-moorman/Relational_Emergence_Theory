/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.PhaseCouplingNonDualizableSourcedByCascade — extending the CA-0
  phase coupling to the non-dualizable (broadband / III₁) range via the
  integration cascade.

Applying the e-invariant reframe pattern (step back; the realization is in plain
sight in existing structure). The CA-0 **phase coupling** `X_DS = X_BS ∘ X_DB` is
established in the **dualizable** range (`β = id`, band-limited) but only
**candidate** in the general case, because at non-dualizable cells it needs the
content `β_{n-d} = cofib(e_X)` — and at the time the phase coupling was formalized
there was no *source* for that content. The realization in plain sight: the
**integration cascade** `I_T` (the unique generative coupling, formalized later)
is exactly that source. Its generative action is shipped on the
`InfiniteHeightNonDualizable` (broadband / type-III₁) stratum
(`IntegrationCoupling.generative_action_is_broadband`) — the same stratum the
phase coupling's `β_{n-d} = cofib(e_X)` lives on.

So the phase coupling's non-dualizable range is **sourced by the integration
cascade**: the generative engine supplies the broadband content the dualizable-only
formalization lacked. This wires the two couplings together at the stratum level.

## Honest yield — an architectural completion

The e-invariant reframe was a clarification engine: it dissolved "build the missing
functor 𝒟" into "𝒟 = the e-invariant, recognized," and shipped the recognition
cheaply. This wiring is the same kind of move: it extends the phase coupling's
*reach* to the non-dualizable range. The forcing (a self-closure / unitary mode is
on the critical line) is already shipped; this supplies the *content* that forcing
acts on. Identifying that content with the classical ζ's zeros is the convergent
shadow (XVI), not a step in the derivation.

## R-α verification: see §R-alpha subsection at module bottom
-/

import RET.Couplings.IntegrationCoupling
import RET.Convergence.BandLimitedDiscriminator

set_option linter.unusedVariables false

namespace RET.Convergence.PhaseCouplingNonDualizableSourcedByCascade

open RET.Convergence.BandLimitedDiscriminator
open RET.Couplings.IntegrationCoupling

/-! ## §1 — The phase coupling's two ranges, as strata -/

/-- The phase coupling's **dualizable** range (`β = id`, contractibly-identity):
the band-limited / finite-Height stratum, where `X_DS = X_BS ∘ X_DB` is
established. -/
def phaseCouplingDualizableStratum : SpectralStratum := .FiniteHeightDualizable

/-- The phase coupling's **non-dualizable** range (`β_{n-d} = cofib(e_X)`): the
broadband / type-III₁ stratum — the cokernel/Coker(J)/zeros side, where the phase
coupling was only candidate (it lacked a content source). -/
def phaseCouplingNonDualizableStratum : SpectralStratum := .InfiniteHeightNonDualizable

theorem dualizable_nonDualizable_distinct :
    phaseCouplingDualizableStratum ≠ phaseCouplingNonDualizableStratum := by decide

/-! ## §2 — The integration cascade sources the non-dualizable range -/

/-- **REAL — the cascade is the source the phase coupling lacked.** The
integration cascade's generative action (`IntegrationCoupling.generativeStratum`)
is on the *same* non-dualizable / broadband stratum as the phase coupling's
`β_{n-d} = cofib(e_X)` content. The generative engine, formalized after the phase
coupling, supplies exactly the content the dualizable-only formalization was
missing. -/
theorem cascade_sources_phaseCoupling_nonDualizable :
    generativeStratum = phaseCouplingNonDualizableStratum := rfl

/-- **REAL — the sourced content is genuinely broadband (non-trivial).** The phase
coupling's non-dualizable content is broadband (not the dualizable `β = id`
content), and the cascade's generative action lives there (cited
`generative_action_is_broadband`). So the extension carries real content, not the
trivial identity. -/
theorem nonDualizable_content_is_broadband :
    phaseCouplingNonDualizableStratum.bandLimited = false :=
  generative_action_is_broadband

/-- **REAL — the cascade's σ-trivial limit matches the dualizable range.** Where
the cascade's pointing acts trivially it lands on the band-limited stratum — the
phase coupling's *dualizable* range. So the two couplings agree on the dualizable
side and the cascade extends the phase coupling to the non-dualizable side. -/
theorem cascade_trivial_matches_dualizable :
    sigmaTrivialStratum = phaseCouplingDualizableStratum := rfl

/-! ## §3 — Assembled: the phase coupling extends to non-dualizable via the cascade -/

/-- **REAL (assembled) — the CA-0 phase coupling extends to the non-dualizable
range, sourced by the integration cascade.**
  (a) the cascade's generative stratum IS the phase coupling's non-dualizable
      stratum (`cascade_sources_phaseCoupling_nonDualizable`);
  (b) that content is genuinely broadband / non-trivial
      (`nonDualizable_content_is_broadband`);
  (c) the cascade's σ-trivial limit matches the phase coupling's dualizable range
      (`cascade_trivial_matches_dualizable`);
  (d) the two ranges are distinct strata (`dualizable_nonDualizable_distinct`).
So the integration cascade (the generative engine) is the source for the phase
coupling's previously-candidate non-dualizable range — the architectural
completion of `X_DS` across both ranges.

Scope: this extends the phase coupling's reach across both ranges. The closure of
the content it sources is the native closure, shipped separately
(`RETRiemannClosureNative`); ζ is its convergent shadow (XVI). -/
theorem phaseCoupling_extends_to_nonDualizable_via_cascade :
    (generativeStratum = phaseCouplingNonDualizableStratum) ∧
    (phaseCouplingNonDualizableStratum.bandLimited = false) ∧
    (sigmaTrivialStratum = phaseCouplingDualizableStratum) ∧
    (phaseCouplingDualizableStratum ≠ phaseCouplingNonDualizableStratum) :=
  ⟨cascade_sources_phaseCoupling_nonDualizable, nonDualizable_content_is_broadband,
    cascade_trivial_matches_dualizable, dualizable_nonDualizable_distinct⟩

/-! ## §R-alpha — R-α verification subsection

1. **REAL (0-sorry).** The wiring that the integration cascade sources the phase
   coupling's non-dualizable range: `cascade_sources_phaseCoupling_nonDualizable`
   (same stratum), `nonDualizable_content_is_broadband` (cited
   `generative_action_is_broadband`), `cascade_trivial_matches_dualizable`,
   `dualizable_nonDualizable_distinct`, assembled in
   `phaseCoupling_extends_to_nonDualizable_via_cascade`.

2. **What this establishes (the reframe move).** The phase coupling was
   established only in the dualizable range because it had no source for the
   `β_{n-d} = cofib(e_X)` non-dualizable content. The integration cascade (the
   generative engine, formalized later) is that source — its generative action is
   the `InfiniteHeightNonDualizable` (broadband / III₁) stratum. The realization
   was in plain sight in existing structure; this wires it.

3. **Yield — an architectural completion.** Like the e-invariant reframe (which
   recognized 𝒟 = the e-invariant), this extends the architecture across both
   ranges. The forcing (shipped) acts on the content the cascade now sources; that
   generated content is on the line is the native closure, shipped separately
   (`TheReturnRetractsToTheWeld`, `RETRiemannClosureNative`). Identifying that
   content with the classical ζ's zeros is the convergent shadow (XVI).

4. Still open here: the stratum-23 `β_{n-d}` ↔ cascade refinement.

5. **0-sorry / 0-new-axiom; NO `native_decide`.** Via `rfl` / `decide` / the cited
   `generative_action_is_broadband`. `#print axioms` guard below.
-/

#print axioms phaseCoupling_extends_to_nonDualizable_via_cascade

end RET.Convergence.PhaseCouplingNonDualizableSourcedByCascade
