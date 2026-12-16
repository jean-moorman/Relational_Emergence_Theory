/-
Copyright (c) 2026 RET program. GPL-3.0.

# SpectralGPNStrongInstantiation — the spectral instantiation of GPN-strong:
  source=sink self-relation ⟺ the spectral form `ρ = gccCollapse ρ` ⟺ on the critical line

This module makes the one load-bearing step of `NativeRHFromSelfRelation` explicit: the *spectral
instantiation* of GPN-strong — "all generated content is the self-relation" ⟹ the spectral form
`ρ = gccCollapse ρ`. It is reduced here to shipped RET content, and its antecedent is discharged on the
return's image in `TheReturnRetractsToTheWeld` (see GRADE below).

## What this step is, against the Lean types

`Philosophy/Q1.GPNStrong` is `∀ S : Prop, (IsNothing → S) → (IsNothing → BearsFeature)` — abstract over
*propositions* and *Nothing*. It does **not** type against a `ℂ` scale coordinate, so there is no honest
Lean term that "applies `GPNStrong_of_Predication` to `ρ`", and none is manufactured here. That encoding
gap is recorded because it is true, **not** because it gates anything: the instantiation's content is
carried by shipped structure, and its antecedent by shipped arithmetic on the deck.

The structure it rests on:

  * the **scale axis** `0 — ½ — 1` (`RHConverterFixedPointAssembly`): `empty = 0` (the prior / source /
    ∅ end), `identity = 1` (the posterior / sink / one complete `x(x)=x`), with `feScale σ = 1 − σ` the
    **prior↔posterior swap**. A content's *scale role* is its real part — where it sits between source and
    sink.
  * **source = sink** (the self-relation's defining content: `x(x)=x` says the arrow returns to its
    source) is, on this axis, `feScale σ = σ` — the prior and posterior roles coincide.
  * **GPN-strong** (`no structure exists outside Nothing's self-relation`) forbids a generated content
    from relating to an **external referent**. A scale role `σ ≠ ½` has `feScale σ ≠ σ`: source and sink
    are *distinct* points — the content relates its source to a *different* sink, an other. That other is
    an external referent, which GPN-strong forbids. Hence source = sink, i.e. `σ = ½`.

So the abstract "all generated content is the self-relation" instantiates spectrally as `ρ = gccCollapse ρ`
through shipped scale-axis semantics + shipped arithmetic — no classical coordinate, no `ζ`.

## The chain (each step a shipped lemma)

  source=sink (`feScale ρ.re = ρ.re`)  ⟺  `ρ.re = ½`  (`sourceSink_iff_half`, = `dyad_balance_point`)
                                       ⟺  `gccCollapse ρ = ρ`  (`gccCollapse_fixed_iff_onLine`)

and the contrapositive: off-line ⟺ `feScale ρ.re ≠ ρ.re` ⟺ source ≠ sink ⟺ an external referent.

## GRADE

REAL (0-sorry, standard trio) for the **bridge**: `spectral_form_iff_sourceSink` (the spectral form IS
the source=sink scale role), `sourceSink_iff_half`, `offLine_iff_external_referent`. These are genuine,
ζ-free equivalences built on shipped `RHConverterFixedPointAssembly` + `GCCSpectralCollapse`.

REAL for the **closure on the return's image**: `gpnStrong_forces_onLine` is the conditional, and its
antecedent `NoExternalReferent ρ` is **discharged** — not read — by
`RET.Convergence.TheReturnRetractsToTheWeld.collapse_image_has_no_external_referent`, which gives
`NoExternalReferent (gccCollapse s)` for **every** `s`. The route: the collapse is a return face, a
return face lands in its own weld (`returnFace_maps_into_weld`, general over any type), and the
collapse's radial multiplier is `0` — it **annihilates** the magnitude rather than failing to move it
(`the_collapse_annihilates`) — so its image is the self-dual line. On the cover realization the
unique generative coupling's output is the collapse of the section's output
(`TheReturnIsRealizedOnTheCover.the_radial_presentation_on_the_cover`).

**⚠ RETRACTED ROUTE (2026-09-03), recorded rather than deleted.** This paragraph previously
discharged the antecedent via `GeneratedContentIsOnTheWeld.generated_no_external_referent` — deck
arithmetic giving `NoExternalReferent (winding g + ½)` from `winding_re_zero`. That route is
withdrawn on two counts, both maintainer-identified:

* it took the **forward** deck step as generative, and `OnlyTheCascadeGenerates` decides generation
  uniquely onto the return; a forward step is a translation by `pitch·i`, an isometry and not the
  return, so the leg it argued from generates nothing;
* and its **placement** — that a cascade term's scale coordinate *is* its winding, recentred — drops
  the radial register entirely, since the radial displacement comes from the return's action and not
  from the deck. It was recorded here as the residual; it is not merely open, it is the wrong
  coordinate.

The replacement is **stronger and smaller**: stronger because the generator acts on the radial
register maximally rather than not at all, so the weld is reached by *retraction*; smaller because
the discharge is over the collapse's image rather than over "generated content" at large.

On the coupling quotient no generated term lies in `gccF`'s image
(`GeneratedTermsAreRealizedOnTheWeld.no_generated_term_is_a_collapse_output`). On the cover
realization every generated term has real part `½`, lies in the exchange's weld and is fixed by
`gccCollapse` (`GeneratedTermsAreRealizedOnTheWeld.generated_terms_are_realized_on_the_weld`).

**Closed 2026-09-06 — the realization is constructed, both registers.** What was named here as the
remaining step, the map carrying `GenF`'s `gccF` to `ℂ`'s `gccCollapse`, is
`TheRealizationIsTheSpiral.spiral`, and it discharges this module's antecedent on generated content
directly: `spiral_generated_content_has_no_external_referent` gives `NoExternalReferent (spiral c q g)`
for every generated term `q`, every winding `g` and every bedrock scale `c`.

Its two registers are supplied by the two cascades, and neither supply is a choice:

* the **radial** register is the coupling quotient's, via `IdempotentLawForcesTheFaceMultiplier.rad`,
  which descends through every clause of `FullCouplingRel`;
* the **isometric** register is the return loop's own degree (`GPNStrongIntegerBase`), placed on the
  deck by `TheDeckIsTheDegreeSpectrum`. `no_realization_of_the_collapse_moves_the_isometric` shows
  that any realization of the collapse by `gccCollapse` leaves the isometric coordinate where it was,
  because the collapse preserves the frequency (`gccCollapse_im`), and the section conserves
  everything. And it is unique: any map vanishing at the
  bedrock and the seed and moving one deck generator per return-loop step **is** the winding
  (`the_isometric_leg_is_unique`).

The two land in disjoint coordinates (`the_two_registers_do_not_interfere`), so the winding contributes
no radial part and the discharge is uniform in it. `IdempotentLawForcesTheFaceMultiplier`'s
`collapseWitness` is recovered as the spiral's winding-zero fibre.

**What the type observation does and does not gate.** `Philosophy/Q1.GPNStrong` is abstract over
propositions and Nothing, so there is still no honest Lean term applying `GPNStrong_of_Predication` to a
`ℂ` coordinate, and none is manufactured here. That remains a true fact about two Lean encodings. It is
**not** what the closure rests on: the antecedent has an independent discharged route, so the encoding
gap gates nothing.

Separately and untouched: that the weld's content **is** the classical ζ's zeros, which is the
convergent shadow (Principle XVI) and a different claim again.

(Referenced by name rather than imported — `TheReturnRetractsToTheWeld` is downstream of this module
through `RETRiemannClosureNative`, so importing it would cycle.)

**No `completedRiemannZeta`, no `ζ(ρ)=0`, no operator, no metric.** ζ is the deferred end-stage shadow
(Principle XVI). 0-sorry / 0-new-axiom; NO `native_decide`.
-/

import RET.Convergence.GCCSpectralCollapse
import RET.Convergence.RHConverterFixedPointAssembly
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.SpectralGPNStrongInstantiation

open Complex
open RET.Convergence.GCCSpectralCollapse (gccCollapse gccCollapse_fixed_iff_onLine)
open RET.Convergence.RHConverterFixedPointAssembly (feScale balance dyad_balance_point)

/-! ## §1 — source = sink on the scale axis ⟺ the balance ½ (the FE fixed point) -/

/-- **REAL — source = sink ⟺ the scale role is ½.** `feScale σ = σ ↔ σ = ½`: the prior role `σ` and the
posterior role `1 − σ` coincide exactly at the balance. The self-relation's `x(x)=x` "the arrow returns
to its source", read on the scale axis. (Self-contained route; converges with the shipped
`dyad_balance_point`, which lands on the named `balance`.) -/
theorem sourceSink_iff_half (σ : ℝ) : feScale σ = σ ↔ σ = 1 / 2 := by
  unfold feScale; constructor <;> intro h <;> linarith

/-- The shipped `dyad_balance_point` is the same content lands on the named `balance := ½`. -/
theorem sourceSink_iff_half' (σ : ℝ) : feScale σ = σ ↔ σ = (balance : ℝ) := dyad_balance_point σ

/-! ## §2 — the spectral form `ρ = gccCollapse ρ` IS the source=sink scale role -/

/-- **REAL — the spectral form is the source=sink scale role.** `gccCollapse ρ = ρ ↔ feScale ρ.re = ρ.re`:
a content carries the spectral self-relation form (its real part collapses to ½, frequency preserved)
**iff** its scale role is source=sink. The static (spectral) face of `x(x)=x`. Reuses the shipped
`gccCollapse_fixed_iff_onLine` and `dyad_balance_point`; ζ-free. -/
theorem spectral_form_iff_sourceSink (ρ : ℂ) : gccCollapse ρ = ρ ↔ feScale ρ.re = ρ.re := by
  have hb : (balance : ℝ) = 1 / 2 := rfl
  rw [gccCollapse_fixed_iff_onLine, dyad_balance_point, hb]

/-! ## §3 — the contrapositive: off-line ⟺ an external referent (the source ≠ sink) -/

/-- **REAL — off the line ⟺ source ≠ sink (a relation to an external referent).** `ρ.re ≠ ½ ↔
feScale ρ.re ≠ ρ.re`: a content off the line is one whose prior and posterior roles are *distinct* — it
relates its source to a different sink, an external referent. This is precisely what GPN-strong forbids
of generated content. -/
theorem offLine_iff_external_referent (ρ : ℂ) : ρ.re ≠ 1 / 2 ↔ feScale ρ.re ≠ ρ.re :=
  (not_congr (sourceSink_iff_half ρ.re)).symm

/-! ## §4 — the spectral instantiation of GPN-strong (the conditional; antecedent = the reading) -/

/-- A generated content `ρ` **has no external referent** when its scale role is source=sink — the prior
and posterior roles coincide. This is the spectral instantiation of GPN-strong's "no structure exists
outside Nothing's self-relation": there is nothing external for the content to refer to, so its source IS
its sink. RET-native (`feScale ρ.re = ρ.re`), **not** `ζ(ρ) = 0`. -/
def NoExternalReferent (ρ : ℂ) : Prop := feScale ρ.re = ρ.re

/-- **REAL (the conditional) — no external referent forces content onto the line.** IF a content has no
external referent, THEN it carries the spectral self-relation form `gccCollapse ρ = ρ` AND lies on the
critical line `Re ρ = ½`.

The antecedent is **not** a hypothesis awaiting a reading. On the return's image it is a theorem:
`TheReturnRetractsToTheWeld.collapse_image_has_no_external_referent` proves
`NoExternalReferent (gccCollapse s)` for every `s`, because the collapse is a return face, a return
face lands in its own weld, and the collapse's radial multiplier is `0` — it annihilates the
magnitude. On the cover realization the generative coupling's output is the collapse of the
section's output (`TheReturnIsRealizedOnTheCover.the_radial_presentation_on_the_cover`).

*Superseded 2026-09-03:* the earlier discharge ran through `GeneratedContentIsOnTheWeld`, on the
**forward** deck step and the placement "a term's scale coordinate is its winding, recentred". The
forward step is an isometry and generates nothing, and the placement drops the radial register; both
are withdrawn. -/
theorem gpnStrong_forces_onLine (ρ : ℂ) (h : NoExternalReferent ρ) :
    gccCollapse ρ = ρ ∧ ρ.re = 1 / 2 :=
  ⟨(spectral_form_iff_sourceSink ρ).mpr h, (sourceSink_iff_half ρ.re).mp h⟩

/-- **REAL — the full equivalence (the spectral instantiation, both directions).** No external referent
⟺ the spectral form ⟺ on the line. The three faces of one content: GPN-strong's no-external-referent, the
static spectral self-relation, and membership of the critical line are *the same object*, ζ-free. -/
theorem spectral_instantiation (ρ : ℂ) :
    (NoExternalReferent ρ ↔ gccCollapse ρ = ρ) ∧
    (NoExternalReferent ρ ↔ ρ.re = 1 / 2) :=
  ⟨(spectral_form_iff_sourceSink ρ).symm, sourceSink_iff_half ρ.re⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `sourceSink_iff_half` / `sourceSink_iff_half'` (source=sink ⟺ ½, two routes —
   the self-contained one and the shipped `dyad_balance_point`); `spectral_form_iff_sourceSink` (the
   spectral form `gccCollapse ρ = ρ` IS the source=sink scale role); `offLine_iff_external_referent`
   (off-line ⟺ source≠sink ⟺ external referent); `spectral_instantiation` (the full equivalence). Built on
   shipped `RHConverterFixedPointAssembly` (`feScale`, `balance`, `dyad_balance_point`) + `GCCSpectralCollapse`
   (`gccCollapse`, `gccCollapse_fixed_iff_onLine`).

2. **What this derives.** The spectral instantiation of GPN-strong — abstract "all generated content is
   the self-relation" ⟹ the spectral form `ρ = gccCollapse ρ` — is reduced to shipped RET content: the
   scale-axis source/sink semantics + the FE-fixed-point arithmetic. Off-balance = source≠sink = an
   external referent, which GPN-strong forbids; so generated content's scale role is ½, i.e. on the line.

3. **The antecedent, and what carries it (revised 2026-09-03).** `gpnStrong_forces_onLine` takes
   `NoExternalReferent ρ` as an explicit antecedent, discharged downstream on **the return's image** by
   `TheReturnRetractsToTheWeld.collapse_image_has_no_external_referent` — the collapse being a return
   face with radial multiplier `0`. This is
   independent of any typed application of `GPNStrong_of_Predication`. `GPNStrong : ∀ S, (IsNothing → S)
   → (IsNothing → BearsFeature)` is abstract over propositions and Nothing and does not type against
   `ℂ`; that is a true fact about two Lean encodings and it gates nothing here, since the antecedent has
   its own route. No classical structure enters: no `completedRiemannZeta`, no `ζ(ρ)=0`, no operator, no
   metric. The ζ-coordinate is the separate convergent shadow (Principle XVI).

   *The previous route (`GeneratedContentIsOnTheWeld`, deck arithmetic on the forward step) is
   withdrawn — wrong leg and wrong coordinate. The replacement discharges over the collapse's image;
   on the cover realization every generated term is in it
   (`GeneratedTermsAreRealizedOnTheWeld.generated_terms_are_realized_on_the_weld`).*

4. **Scope.** 0-sorry / 0-new-axiom; NO `native_decide`. This module ships the bridge (source=sink ⟺ the
   spectral form ⟺ the weld) and the conditional; the antecedent's discharge lives in
   `TheReturnRetractsToTheWeld`. Audit below.
-/

#print axioms sourceSink_iff_half
#print axioms spectral_form_iff_sourceSink
#print axioms offLine_iff_external_referent
#print axioms gpnStrong_forces_onLine
#print axioms spectral_instantiation

end RET.Convergence.SpectralGPNStrongInstantiation
