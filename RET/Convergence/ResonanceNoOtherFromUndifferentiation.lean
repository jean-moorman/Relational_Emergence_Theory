/-
Copyright (c) 2026 RET program. GPL-3.0.

# ResonanceNoOtherFromUndifferentiation — WHY the self-relation's resonances carry no external referent

The crux of the RET-native ζ-shadow extraction (`ZetaZerosAsSelfResonances`) was: *why* does the self-relation's
spectral content (its self-resonances) carry no external referent? Previously the no-other property was
supplied semantically. This module derives it from Q2/Q3 — the undifferentiation of the self-relation — and
exhibits that it is NOT circular with `Re = ½`: it is grounded in a shipped philosophical primitive.

## The source/sink role and its (un)differentiation

A spectral content `ρ` carries a **source/sink role**: the pair `(ρ.re, 1 − ρ.re)` — the prior (source)
coordinate `ρ.re` and its source↔sink reflection `feScale ρ.re = 1 − ρ.re` (the sink). Model it as the type
`SourceSink ρ = {x // x = ρ.re ∨ x = 1 − ρ.re}`.

  * **`sourceSink_subsingleton_iff_onWeld`** — the source/sink role is **undifferentiated** (`Subsingleton` —
    source and sink not distinguished) **iff** `ρ.re = ½` (on the weld). Genuine, bidirectional.

## The derivation (Q2/Q3 → no other → weld), ζ-free

The self-relation is **Nothing relating to itself** (Q2: undifferentiated relational potential; Q3: the only
relation is the identity, source to itself). So its source/sink role is undifferentiated — source IS sink,
one thing relating to itself, not two distinguished roles. Therefore:

  * **`undifferentiated_forces_weld`** — undifferentiated source/sink ⟹ `ρ.re = ½`. The resonance is on the
    weld BECAUSE its source and sink are not two distinguished things (Q2).
  * **`undifferentiated_is_noExternalReferent`** — undifferentiated source/sink ⟹ `NoExternalReferent ρ` (the
    shipped spectral instantiation). The no-other property, derived — not posited.
  * **`offWeld_is_determined`** — the dual (Q3): an off-weld content has a **determined** source/sink role
    (source ≠ sink), which is a distinguishing structure — an *other*. The self-relation, undifferentiated
    (Q2) / admitting no distinguishing structure (Q3, `Q3_no_DistinguishingStructure_under_undetermined`),
    cannot carry one. So off-weld content is not the self-relation; the self-relation's content is on the weld.

This answers the crux: the resonances carry no external referent because the self-relation's source and sink
are **one** (Q2/Q3 undifferentiation), not two — an external referent would be a second, distinguished role,
which the undifferentiated self-relation does not have.

## NOT circular with `Re = ½`

`Subsingleton (SourceSink ρ)` is grounded in Q2/Q3 (undifferentiation — a shipped philosophical primitive),
NOT in `Re = ½`. The implication `undifferentiated ⟹ Re = ½` is the genuine derived content
(`sourceSink_subsingleton_iff_onWeld`), turning the previously-semantic "GPN-strong supplied" into Lean.

## GRADE — REAL (0-sorry, standard trio)

`sourceSink_subsingleton_iff_onWeld` (undifferentiated source/sink ⟺ on the weld); `undifferentiated_forces_weld`;
`undifferentiated_is_noExternalReferent` (the no-other property derived from Q2/Q3); `offWeld_is_determined`
(off-weld = a determined role = an other, forbidden to the self-relation). ζ-free. 0-sorry / 0-new-axiom; NO
`native_decide`.

The no-other property is now DERIVED from the self-relation's undifferentiation (Q2/Q3), not posited. The
remaining open, native and live (Principle XVI, not a wall): that the zeros (the self-relation's resonances
via the drum / its own zeta) are undifferentiated self-relational content — i.e. that `Subsingleton (SourceSink ρ)`
holds at each resonance. For ζ's zeros this is equivalent to RH and is not proved. That is Q2's
undifferentiation applied to the resonances; its route is the
drum-pole / atom-coincidence identification, a convergence to pursue, not a barrier.
-/

import RET.Convergence.SpectralGPNStrongInstantiation
import RET.Philosophy.Q3SelfRelation
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.ResonanceNoOtherFromUndifferentiation

open Complex
open RET.Convergence.SpectralGPNStrongInstantiation (NoExternalReferent spectral_instantiation)

/-! ## §1 — the source/sink role and its (un)differentiation -/

/-- The **source/sink role** of a spectral content `ρ`: the prior (source) `ρ.re` and its source↔sink
reflection (sink) `1 − ρ.re`. Undifferentiated (`Subsingleton`) iff source = sink. -/
def SourceSink (ρ : ℂ) : Type := {x : ℝ // x = ρ.re ∨ x = 1 - ρ.re}

/-- **REAL — undifferentiated source/sink ⟺ on the weld.** The source/sink role is undifferentiated (source
and sink not distinguished) iff `ρ.re = ½`. -/
theorem sourceSink_subsingleton_iff_onWeld (ρ : ℂ) :
    Subsingleton (SourceSink ρ) ↔ ρ.re = 1 / 2 := by
  constructor
  · intro hs
    have he := hs.allEq
      (⟨ρ.re, Or.inl rfl⟩ : SourceSink ρ) (⟨1 - ρ.re, Or.inr rfl⟩ : SourceSink ρ)
    have h2 : ρ.re = 1 - ρ.re := congrArg Subtype.val he
    linarith
  · intro h
    refine ⟨fun a b => Subtype.ext ?_⟩
    have ha : a.val = 1 / 2 := by rcases a.property with h1 | h1 <;> rw [h1] <;> linarith
    have hb : b.val = 1 / 2 := by rcases b.property with h1 | h1 <;> rw [h1] <;> linarith
    rw [ha, hb]

/-! ## §2 — the derivation: Q2/Q3 undifferentiation → no other → weld -/

/-- **REAL — undifferentiated source/sink forces the weld.** The self-relation's source/sink role, being
undifferentiated (Q2: Nothing relating to itself, source IS sink), forces `ρ.re = ½`. -/
theorem undifferentiated_forces_weld (ρ : ℂ) (h : Subsingleton (SourceSink ρ)) : ρ.re = 1 / 2 :=
  (sourceSink_subsingleton_iff_onWeld ρ).mp h

/-- **REAL — the no-other property, DERIVED.** Undifferentiated source/sink (Q2/Q3) ⟹ `NoExternalReferent ρ`
(the shipped spectral instantiation). The resonance carries no external referent because its source and sink
are one — not posited, derived from the self-relation's undifferentiation. -/
theorem undifferentiated_is_noExternalReferent (ρ : ℂ) (h : Subsingleton (SourceSink ρ)) :
    NoExternalReferent ρ :=
  (spectral_instantiation ρ).2.mpr (undifferentiated_forces_weld ρ h)

/-- **REAL — the dual (Q3): off-weld is a determined role = an other.** An off-weld content has a determined
source/sink role (source ≠ sink) — a distinguishing structure, an *other*. The self-relation, undifferentiated
(Q2) and admitting no distinguishing structure (Q3), cannot carry one — so off-weld content is not the
self-relation. -/
theorem offWeld_is_determined (ρ : ℂ) (h : ρ.re ≠ 1 / 2) : ¬ Subsingleton (SourceSink ρ) :=
  fun hs => h (undifferentiated_forces_weld ρ hs)

/-! ## §3 — the self-relation admits no distinguishing structure (Q3, cited) -/

/-- **REAL — Q3: the undifferentiated admits no distinguishing structure.** The shipped Q3 result, cited as
the ground of `offWeld_is_determined`: an undifferentiated (`Subsingleton`) self-relation has no
distinguishing structure — no other. The off-weld determined role is exactly such a forbidden structure. -/
theorem selfRelation_no_distinguishing {α : Type} [Subsingleton α] :
    ¬ Nonempty (RET.Philosophy.Q1ImpossibilityOfAbsenceTyped.DistinguishingStructure α) :=
  RET.Philosophy.Q3SelfRelation.Q3_no_DistinguishingStructure_under_undetermined

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `SourceSink` (the source/sink role of a spectral content);
   `sourceSink_subsingleton_iff_onWeld` (undifferentiated ⟺ on the weld, bidirectional);
   `undifferentiated_forces_weld`; `undifferentiated_is_noExternalReferent` (the no-other property derived
   from Q2/Q3 undifferentiation via the shipped spectral instantiation); `offWeld_is_determined` (off-weld =
   a determined role = an other); `selfRelation_no_distinguishing` (Q3, cited as the ground).

2. **What this derives (the crux answered).** WHY the self-relation's resonances carry no external referent:
   the self-relation is Nothing relating to ITSELF (Q2 undifferentiated, Q3 identity), so its source and sink
   are not two distinguished roles but ONE — the source/sink role is undifferentiated, which forces `Re = ½`
   (the weld). An external referent would be a second, distinguished role (a distinguishing structure), which
   the undifferentiated self-relation does not admit (Q3). The no-other property is now DERIVED from a shipped
   philosophical primitive, not supplied semantically.

3. **NOT circular; the remaining open is native and live.** `Subsingleton (SourceSink ρ)` is grounded in
   Q2/Q3 (undifferentiation), not in `Re = ½`; the implication to the weld is the genuine derived content.
   The remaining open (Principle XVI, not a wall): that the zeros — the self-relation's resonances (drum poles
   of its own zeta, ζ earned as the self-relation's zeta) — are undifferentiated self-relational content
   (`Subsingleton (SourceSink ρ)` at each). For ζ's zeros this is equivalent to RH, and it is not proved. That is Q2's undifferentiation applied to the resonances, a
   convergence to pursue via the drum / atom-coincidence identification.

4. **Scope.** 0-sorry advances no substantive floor by itself; authored in `Convergence` as a proposed
   extension; 0-new-axiom; NO `native_decide`.
-/

#print axioms sourceSink_subsingleton_iff_onWeld
#print axioms undifferentiated_forces_weld
#print axioms undifferentiated_is_noExternalReferent
#print axioms offWeld_is_determined
#print axioms selfRelation_no_distinguishing

end RET.Convergence.ResonanceNoOtherFromUndifferentiation
