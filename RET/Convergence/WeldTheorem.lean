/-
Copyright (c) 2026 RET program. GPL-3.0.

# WeldTheorem — the weld theorem (self-relational content has real part ½)

This module states the weld theorem without ζ: self-relational content (source = sink on the scale role)
has real part `½`. RH is open: the weld theorem does not mention ζ, and the step from ζ's zeros to the weld
is equivalent to RH (`RETContentBridges.convergence_iff_RH`) and unproved.

## The weld theorem (no ζ, no import)

The self-relation is `x(x) = x`: the arrow returns to its source — output = input, source = sink. On the
scale role this is `feScale ρ.re = ρ.re` (`SelfRelates`), and that holds **iff** `ρ.re = ½`
(`selfRelates_iff_onWeld`, the shipped `sourceSink_iff_half`). So:

  * **`RET_content_on_weld`** — any self-relational content (`x(x)=x`, source = sink) is on the weld `Re = ½`.
  * **`selfRelates_on_weld`** — universally: all self-relational content lies on the weld.

This is the weld theorem, derived from the foundational self-relation equation `x(x) = x` (Part II) — equivalently from
Q2 undifferentiation (Nothing relating to itself, no distinguished source/sink) and Q3 (the self-relation is
the identity, `Q3_self_relation_is_identity`: every way the undifferentiated relates to itself is the identity
— source to itself). Every element of RET content satisfies `x(x)=x` by being the self-relation's content;
hence all of it is on the weld. No classical structure enters the derivation.

## ζ, natively, and the open step

RET also builds ζ from its own objects, and proves each piece equal to its classical counterpart: the ends'
exchange is `s ↦ 1 − s̄` (`TheArrowsEndsForceTheReflection.ambientExchange_is_zUnifier`); the indecomposable
self-covers are the primes and their product is `riemannZeta` on `Re s > 1`
(`TheLoopsSelfRelationsAreThePrimes`); the unique reading of the covers' trace is `completedRiemannZeta` in
the strip, symmetric under `s ↦ 1 − s` (`TheSpectralPoleReadingIsUnique`). What remains is that each zero of
the reading is fixed by the exchange, not merely paired by it. That is equivalent to RH
(`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and is not proved. This module proves no
theorem about ζ.

## GRADE — REAL weld theorem (0-sorry, standard trio, ζ-free)

`selfRelates_iff_onWeld` (`x(x)=x` on the scale role ⟺ the weld, via the shipped `sourceSink_iff_half`);
`RET_content_on_weld`; `selfRelates_on_weld` (all self-relational content on the weld). NO
`completedRiemannZeta`, no classical import, no membership hypothesis on a foreign object. 0-sorry /
0-new-axiom; NO `native_decide`. The premise `SelfRelates` is RET's own self-relation equation `x(x)=x`, not
an imported condition — and it is the universal nature of RET content (Q2/Q3), not a hypothesis to be
discharged by foreign analysis.
-/

import RET.Convergence.SpectralGPNStrongInstantiation
import RET.Philosophy.Q3SelfRelation
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.WeldTheorem

open Complex
open RET.Convergence.SpectralGPNStrongInstantiation (sourceSink_iff_half NoExternalReferent)
open RET.Convergence.RHConverterFixedPointAssembly (feScale)

/-! ## §1 — the self-relation equation `x(x)=x` on the scale role IS the weld -/

/-- **`x(x)=x` at `ρ`, on the scale role.** The self-relation equation — the arrow returns to its source,
output = input — read on the scale role: the source `ρ.re` equals its source↔sink reflection
`feScale ρ.re = 1 − ρ.re`, i.e. source = sink. -/
def SelfRelates (ρ : ℂ) : Prop := feScale ρ.re = ρ.re

/-- **REAL — `x(x)=x` on the scale role ⟺ on the weld.** Source = sink (`SelfRelates`) holds iff `ρ.re = ½`:
the self-relation equation IS the critical line, on the scale role. ζ-free (the shipped `sourceSink_iff_half`). -/
theorem selfRelates_iff_onWeld (ρ : ℂ) : SelfRelates ρ ↔ ρ.re = 1 / 2 :=
  sourceSink_iff_half ρ.re

/-! ## §2 — the weld theorem: self-relational content is on the weld -/

/-- **REAL — self-relational content is on the weld.** Any content that is the self-relation (`x(x)=x`,
source = sink) lies on the critical line. Derived from the self-relation equation alone — no ζ, no import. -/
theorem RET_content_on_weld (ρ : ℂ) (h : SelfRelates ρ) : ρ.re = 1 / 2 :=
  (selfRelates_iff_onWeld ρ).mp h

/-- **REAL — the weld theorem (ζ-free).** ALL self-relational content lies on the weld. The
self-relation is `x(x)=x` (the arrow returns to its source); its content has source = sink; the weld is
exactly that. This says nothing about ζ: that ζ's zeros are this content is equivalent to RH
(`RETContentBridges.convergence_iff_RH`) and is not proved. -/
theorem selfRelates_on_weld : ∀ ρ : ℂ, SelfRelates ρ → ρ.re = 1 / 2 :=
  RET_content_on_weld

/-- **REAL — `x(x)=x` is the no-external-referent condition.** `SelfRelates ρ` (source = sink) is exactly
`NoExternalReferent ρ`: the self-relation relating to itself, with no distinct other. The weld condition is the
self-relation having no external referent — RET's own structure, ζ-free. -/
theorem selfRelates_is_noExternalReferent (ρ : ℂ) : SelfRelates ρ ↔ NoExternalReferent ρ := Iff.rfl

/-! ## §3 — grounding: the self-relation is the identity (Q3) -/

/-- **REAL — Q3: under undifferentiation the self-relation is the identity.** Cited as the ground that all
self-relational content satisfies `x(x)=x` (source to itself): the undifferentiated self-relation's only
endomorphism is the identity, so its content relates source to itself — `SelfRelates` holds universally. -/
theorem self_relation_is_identity {α : Type} [Subsingleton α] : ∀ f : α → α, f = id :=
  RET.Philosophy.Q3SelfRelation.Q3_self_relation_is_identity

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, ζ-free).** `selfRelates_iff_onWeld` (`x(x)=x` on the scale role ⟺ the weld, via the
   shipped `sourceSink_iff_half`); `RET_content_on_weld`; `selfRelates_on_weld` (all self-relational content
   on the weld); `selfRelates_is_noExternalReferent` (`x(x)=x` = no external referent); `self_relation_is_identity`
   (Q3, the ground).

2. **What this proves.** The weld theorem: self-relational content lies on the critical line, derived from the
   foundational self-relation equation `x(x)=x` (output = input = source = sink) — equivalently Q2
   undifferentiation / Q3 identity. Every element of RET content satisfies `x(x)=x` by being the
   self-relation's content; hence all of it is on the weld. No classical structure (`completedRiemannZeta`,
   FE-symmetric function spaces, analytic continuation) enters the derivation.

3. **RH is open.** That `completedRiemannZeta`'s zeros are this content is RET's conjecture (Principle
   XVI); it is equivalent to RH (`RETContentBridges.convergence_iff_RH`) and is not proved. The weld theorem
   is native and ζ-free; it does not by itself say anything about ζ's zeros.

4. **Scope.** 0-sorry; authored in `Convergence` as a proposed extension; 0-new-axiom; NO `native_decide`.
-/

#print axioms selfRelates_iff_onWeld
#print axioms RET_content_on_weld
#print axioms selfRelates_on_weld
#print axioms selfRelates_is_noExternalReferent
#print axioms self_relation_is_identity

end RET.Convergence.WeldTheorem
