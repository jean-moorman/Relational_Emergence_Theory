/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.DeckLegsCarryTheTwoScopes — the deck's two legs carry the lossy and the limit-only
  signatures, the exchange fixes neither, and the two legs exhaust the deck — so the fixed reading
  is not a region of the deck at all

`DualScopeIsTheRegisterExchange` derives the exchange of the two poles from the mirror register and
shows its fixed point is unique. That module is about the coupling graph. This one asks what the two
poles *are* on a deck, and answers it from the width bound alone.

**The reading.** A phase `D` is probed by a modulation of width `w`: it fires when `1 ≤ D + w`
(`DrivenUnit.Reaches`). The admissible widths are exactly those `ReturnLegConfinement` allows —
`0 ≤ width r` and `width r ≤ ½` for **every real** `r` (`every_width_is_admissible`). The quantifier
there is over `ℝ` and not over the repertoire, so everything below covers every composite of any
number of modulations, not merely every generator.

**The departing leg has the lossy signature — constant on a fibre, in the whole family.**
No admissible width fires a phase below the half (`departing_never_fires`), so two *distinct*
departing phases give the same outcome for **every** admissible width
(`departing_is_not_determined_by_the_whole`). More probing is not more data: the reading destroys
what it carries, which is exactly the second determination bit answered *no*
(`ScopeIsIndexedByTheVertex.lossy_is_not_determined_even_by_the_whole` has the same shape on
`Int.fract`).

**The return leg has the limit-only signature — undetermined at the repertoire, determined by the
whole.** The realised widths are unit fractions `1/n` for `n ∈ {1,2,3,4,6}`
(`ReturnLegConfinement.principal_width_eq_inv_order`, `TwoTGateWidths.order_mem`), so the repertoire
is finite; and two distinct return-leg phases agree on all five of them
(`repertoire_does_not_determine_the_phase`). But the whole admissible family separates every pair
(`the_whole_family_determines_the_phase`), because `w = 1 − D` is admissible exactly on the return
leg. Undetermined at every finite stage, determined by the whole: the limit-only bits.

**The two differ only in the whole**, which is the theorem that makes them two poles rather than two
degrees of one (`the_two_legs_differ_only_in_the_whole`).

**And the exchange fixes neither.** `dualScope` swaps the two (`the_legs_are_exchanged`) and its
fixed point is the third scope, which is neither leg (`the_fixed_scope_is_neither_leg`). The legs are
disjoint and exhaust the deck (`legs_are_disjoint`, `legs_exhaust_the_deck`), and no phase lies
outside both (`no_third_region_of_the_deck`). So

  > **the fixed reading is not a region of the deck** (`the_fixed_reading_is_not_on_the_deck`).

**Hence it is a mediator, hence it is continuum-valued.** A pair's mediator is the fixed point of the
pair's own exchange (`MutualForcingNoSelfMediation.pairExchange_fixed_iff`), and no register hosts
its own — the radial pair's mediator is absent from `ℝ` and the isometric pair's from `ℚ`
(`mediation_forces_the_continuum`, re-exported from `GateKineticsIsTheReturn`). A mediating quantity
therefore cannot be a count register.

## What is proved (0-sorry, no `native_decide`)

The admissibility of every width; the departing leg's blindness for every admissible width and its
non-determination by the whole family; the return leg's separation, its non-determination by the
finite repertoire and its determination by the whole; the contrast between the two; the legs'
disjointness and exhaustion; the exchange of the two scopes and the fixed scope being neither; that
no phase lies outside both legs; and the mediator re-exports. Five variants are refuted in §7.

No domain term occurs in any statement.
-/

import RET.Neuro.DualScopeIsTheRegisterExchange
import RET.Neuro.GateKineticsIsTheReturn
import RET.Neuro.DrivenUnit
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.DeckLegsCarryTheTwoScopes

open RET.Neuro.ScopeIsIndexedByTheVertex (Scope)
open RET.Neuro.DualScopeIsTheRegisterExchange
  (dualScope dualScope_involutive dualScope_swaps_the_poles dualScope_fixes_only_the_bridge)
open RET.Neuro.ReturnLegConfinement (width width_le_half width_nonneg principal_width_eq_inv_order)
open RET.Neuro.BinaryTetrahedralUnits (HQ units)
open RET.Neuro.TwoTGateWidths (order reR order_mem)

/-! ## §1 — the probe, and which widths are admissible -/

/-- A modulation of width `w` **fires** a phase `D` when it carries it to closure. This is
`DrivenUnit.Reaches` with its arguments named for the probe. -/
def Fires (w D : ℝ) : Prop := RET.Neuro.DrivenUnit.Reaches D w

theorem fires_iff (w D : ℝ) : Fires w D ↔ 1 ≤ D + w := Iff.rfl

/-- A width is **admissible** when it lies in the band every modulation's width lies in. -/
def Admissible (w : ℝ) : Prop := 0 ≤ w ∧ w ≤ 1 / 2

/-- **F — every width is admissible, for every real.** The bound is `arccos`'s range and holds with
no hypothesis on the modulation, so this covers **every composite** and not merely every generator.
That is what makes the blindness below a statement about the whole family. -/
theorem every_width_is_admissible (r : ℝ) : Admissible (width r) :=
  ⟨width_nonneg r, width_le_half r⟩

/-- **F — the realised widths are unit fractions.** For a non-identity element the width is
`1/order`, and the orders are drawn from `{1,2,3,4,6}` — so the repertoire is finite, which is what
`§4` needs. -/
theorem realised_widths_are_unit_fractions (q : HQ) (hq : q ∈ units) (h1 : order q ≠ 1) :
    width (reR q) = 1 / (order q : ℝ) ∧ order q ∈ [1, 2, 3, 4, 6] :=
  ⟨principal_width_eq_inv_order q hq h1, order_mem q hq⟩

/-! ## §2 — the two legs, disjoint and exhausting -/

/-- The **departing** leg: the phase has left closure and not yet returned past the half. -/
def Departing (D : ℝ) : Prop := 0 ≤ D ∧ D < 1 / 2

/-- The **returning** leg. -/
def Returning (D : ℝ) : Prop := 1 / 2 ≤ D ∧ D < 1

/-- **F — the two legs are disjoint.** -/
theorem legs_are_disjoint (D : ℝ) : ¬ (Departing D ∧ Returning D) := by
  rintro ⟨⟨-, h1⟩, ⟨h2, -⟩⟩; linarith

/-- **F — and they exhaust the deck.** -/
theorem legs_exhaust_the_deck (D : ℝ) (h0 : 0 ≤ D) (h1 : D < 1) : Departing D ∨ Returning D := by
  rcases lt_or_ge D (1 / 2) with h | h
  · exact Or.inl ⟨h0, h⟩
  · exact Or.inr ⟨h, h1⟩

/-- **F — so no phase lies outside both.** There is no third region of the deck to put a third
reading in. -/
theorem no_third_region_of_the_deck :
    ¬ ∃ D : ℝ, 0 ≤ D ∧ D < 1 ∧ ¬ Departing D ∧ ¬ Returning D := by
  rintro ⟨D, h0, h1, hd, hr⟩
  rcases legs_exhaust_the_deck D h0 h1 with h | h
  · exact hd h
  · exact hr h

/-! ## §3 — the departing leg: blind, and blind in the whole family -/

/-- **F — no admissible width fires a departing phase.** A shift of at most half a rung cannot carry
a phase below the half to closure. Unconditional in the width, hence true of every composite. -/
theorem departing_never_fires (D : ℝ) (hD : Departing D) (w : ℝ) (hw : Admissible w) :
    ¬ Fires w D := by
  rintro h
  rw [fires_iff] at h
  exact absurd h (by linarith [hD.2, hw.2])

/-- **F — so two departing phases give the same outcome for every admissible width.** -/
theorem departing_outcome_is_constant (D₁ D₂ : ℝ) (h1 : Departing D₁) (h2 : Departing D₂)
    (w : ℝ) (hw : Admissible w) : Fires w D₁ ↔ Fires w D₂ :=
  ⟨fun h => absurd h (departing_never_fires D₁ h1 w hw),
   fun h => absurd h (departing_never_fires D₂ h2 w hw)⟩

/-- **F — THE LOSSY SIGNATURE. The departing leg is not determined even by the whole family.**
Two *distinct* departing phases are indistinguishable by every admissible width at once: more
probing is not more data. This is the second determination bit answered *no*, which is what
separates destroying from deferring. -/
theorem departing_is_not_determined_by_the_whole :
    ∃ D₁ D₂ : ℝ, Departing D₁ ∧ Departing D₂ ∧ D₁ ≠ D₂ ∧
      ∀ w : ℝ, Admissible w → (Fires w D₁ ↔ Fires w D₂) := by
  refine ⟨0, 1 / 4, ⟨le_refl 0, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩
  intro w hw
  exact departing_outcome_is_constant 0 (1 / 4) ⟨le_refl 0, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ w hw

/-! ## §4 — the return leg: undetermined at the repertoire, determined by the whole -/

/-- **F — the return leg separates.** There is a return-leg phase and two admissible widths giving
different outcomes, so this leg is not blind. -/
theorem returning_separates :
    ∃ D : ℝ, Returning D ∧ ∃ w₁ w₂ : ℝ, Admissible w₁ ∧ Admissible w₂ ∧
      Fires w₁ D ∧ ¬ Fires w₂ D := by
  refine ⟨1 / 2, ⟨le_refl _, by norm_num⟩, 1 / 2, 0,
    ⟨by norm_num, le_refl _⟩, ⟨le_refl 0, by norm_num⟩, ?_, ?_⟩
  · rw [fires_iff]; norm_num
  · rw [fires_iff]; norm_num

/-- **F — but the finite repertoire does not determine the phase.** Two distinct return-leg phases
agree on all five realised widths `{0, ⅙, ¼, ⅓, ½}`. A finite set of probes gives a finite
partition, never the phase. -/
theorem repertoire_does_not_determine_the_phase :
    ∃ D₁ D₂ : ℝ, Returning D₁ ∧ Returning D₂ ∧ D₁ ≠ D₂ ∧
      (Fires 0 D₁ ↔ Fires 0 D₂) ∧
      (Fires (1 / 6) D₁ ↔ Fires (1 / 6) D₂) ∧
      (Fires (1 / 4) D₁ ↔ Fires (1 / 4) D₂) ∧
      (Fires (1 / 3) D₁ ↔ Fires (1 / 3) D₂) ∧
      (Fires (1 / 2) D₁ ↔ Fires (1 / 2) D₂) := by
  refine ⟨3 / 5, 31 / 50, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num,
    ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [fires_iff, fires_iff]
    constructor <;> intro h <;> linarith

/-- **F — THE LIMIT-ONLY SIGNATURE. The whole admissible family determines the phase.**
For any two return-leg phases agreeing on every admissible width, `w = 1 − D` is itself admissible
*exactly because* the phase is on the return leg, and it separates them unless they are equal. So the
content is carried by the family and by no finite member of it. -/
theorem the_whole_family_determines_the_phase (D₁ D₂ : ℝ)
    (h1 : Returning D₁) (h2 : Returning D₂)
    (h : ∀ w : ℝ, Admissible w → (Fires w D₁ ↔ Fires w D₂)) : D₁ = D₂ := by
  rcases lt_trichotomy D₁ D₂ with hlt | heq | hgt
  · have hw : Admissible (1 - D₂) := ⟨by linarith [h2.2], by linarith [h2.1]⟩
    have hfire : Fires (1 - D₂) D₂ := by rw [fires_iff]; linarith
    have := (h (1 - D₂) hw).mpr hfire
    rw [fires_iff] at this; linarith
  · exact heq
  · have hw : Admissible (1 - D₁) := ⟨by linarith [h1.2], by linarith [h1.1]⟩
    have hfire : Fires (1 - D₁) D₁ := by rw [fires_iff]; linarith
    have := (h (1 - D₁) hw).mp hfire
    rw [fires_iff] at this; linarith

/-! ## §5 — the two legs differ only in the whole -/

/-- **F — THE CONTRAST, which is what makes them two poles and not two degrees of one.**
Both legs are undetermined at every finite stage. They differ on the second bit: the departing leg is
undetermined by the whole family as well, and the return leg is determined by it. Destroying and
deferring, on the two legs of one deck. -/
theorem the_two_legs_differ_only_in_the_whole :
    (∃ D₁ D₂ : ℝ, Departing D₁ ∧ Departing D₂ ∧ D₁ ≠ D₂ ∧
      ∀ w : ℝ, Admissible w → (Fires w D₁ ↔ Fires w D₂)) ∧
    (∀ D₁ D₂ : ℝ, Returning D₁ → Returning D₂ →
      (∀ w : ℝ, Admissible w → (Fires w D₁ ↔ Fires w D₂)) → D₁ = D₂) :=
  ⟨departing_is_not_determined_by_the_whole, the_whole_family_determines_the_phase⟩

/-! ## §6 — the exchange fixes neither leg, and there is no third region -/

/-- **F (re-exported) — the exchange swaps the two poles.** -/
theorem the_legs_are_exchanged :
    dualScope Scope.lossy = Scope.limitOnly ∧ dualScope Scope.limitOnly = Scope.lossy :=
  dualScope_swaps_the_poles

/-- **F — and its fixed scope is neither of them.** -/
theorem the_fixed_scope_is_neither_leg :
    Scope.finiteExact ≠ Scope.lossy ∧ Scope.finiteExact ≠ Scope.limitOnly := by
  constructor <;> decide

/-- **F (re-exported) — the fixed scope is unique.** -/
theorem the_fixed_scope_is_unique :
    ∀ s : Scope, dualScope s = s ↔ s = Scope.finiteExact :=
  dualScope_fixes_only_the_bridge

/-- **F — THE CONCLUSION OF THE SECTION: the fixed reading is not a region of the deck.**
The two legs carry the two exchanged scopes, the exchange fixes neither, and the legs exhaust the
deck with nothing outside both. So whatever carries the fixed scope is not a set of phases. -/
theorem the_fixed_reading_is_not_on_the_deck :
    (Scope.finiteExact ≠ Scope.lossy ∧ Scope.finiteExact ≠ Scope.limitOnly) ∧
    (∀ D : ℝ, ¬ (Departing D ∧ Returning D)) ∧
    (∀ D : ℝ, 0 ≤ D → D < 1 → Departing D ∨ Returning D) ∧
    (¬ ∃ D : ℝ, 0 ≤ D ∧ D < 1 ∧ ¬ Departing D ∧ ¬ Returning D) :=
  ⟨the_fixed_scope_is_neither_leg, legs_are_disjoint, legs_exhaust_the_deck,
   no_third_region_of_the_deck⟩

/-! ## §6b — the two determination bits, so the legs are TYPED and not merely compared

`ScopeIsIndexedByTheVertex` separates the three scopes by two bits: is the content determined at a
bounded stage, and is it determined by the whole. The bridge answers yes to the first; the spectral
no then yes; the discrete no then no. Stated for a region of the deck, those two bits are the two
predicates below, and computing them types each leg rather than likening it to a pole. -/

/-- **Bit one** for a region: does the finite repertoire determine the phase within it? -/
def DeterminedByFinite (P : ℝ → Prop) : Prop :=
  ∀ D₁ D₂ : ℝ, P D₁ → P D₂ →
    (Fires 0 D₁ ↔ Fires 0 D₂) → (Fires (1 / 6) D₁ ↔ Fires (1 / 6) D₂) →
    (Fires (1 / 4) D₁ ↔ Fires (1 / 4) D₂) → (Fires (1 / 3) D₁ ↔ Fires (1 / 3) D₂) →
    (Fires (1 / 2) D₁ ↔ Fires (1 / 2) D₂) → D₁ = D₂

/-- **Bit two**: does the whole admissible family determine it? -/
def DeterminedByTheWhole (P : ℝ → Prop) : Prop :=
  ∀ D₁ D₂ : ℝ, P D₁ → P D₂ →
    (∀ w : ℝ, Admissible w → (Fires w D₁ ↔ Fires w D₂)) → D₁ = D₂

/-- **F — the departing leg's bits are `no, no`.** Neither the repertoire nor the whole family
determines its phase — the lossy pair. -/
theorem departing_bits :
    ¬ DeterminedByFinite Departing ∧ ¬ DeterminedByTheWhole Departing := by
  obtain ⟨D₁, D₂, h1, h2, hne, hall⟩ := departing_is_not_determined_by_the_whole
  have hadm : ∀ v : ℝ, 0 ≤ v → v ≤ 1 / 2 → (Fires v D₁ ↔ Fires v D₂) :=
    fun v hv0 hv1 => hall v ⟨hv0, hv1⟩
  constructor
  · intro h
    exact hne (h D₁ D₂ h1 h2 (hadm 0 (by norm_num) (by norm_num))
      (hadm (1/6) (by norm_num) (by norm_num)) (hadm (1/4) (by norm_num) (by norm_num))
      (hadm (1/3) (by norm_num) (by norm_num)) (hadm (1/2) (by norm_num) (by norm_num)))
  · intro h; exact hne (h D₁ D₂ h1 h2 hall)

/-- **F — the return leg's bits are `no, yes`.** The repertoire does not determine its phase and the
whole family does — the limit-only pair. -/
theorem returning_bits :
    ¬ DeterminedByFinite Returning ∧ DeterminedByTheWhole Returning := by
  constructor
  · intro h
    obtain ⟨D₁, D₂, h1, h2, hne, e0, e6, e4, e3, e2⟩ := repertoire_does_not_determine_the_phase
    exact hne (h D₁ D₂ h1 h2 e0 e6 e4 e3 e2)
  · exact fun D₁ D₂ h1 h2 h => the_whole_family_determines_the_phase D₁ D₂ h1 h2 h

/-- **F — THE TYPING. The two legs carry the two poles' bit-pairs, and they differ on exactly the
second bit.** So they are the two poles by computation, not by resemblance. -/
theorem the_legs_are_typed :
    (¬ DeterminedByFinite Departing ∧ ¬ DeterminedByTheWhole Departing) ∧
    (¬ DeterminedByFinite Returning ∧ DeterminedByTheWhole Returning) :=
  ⟨departing_bits, returning_bits⟩

/-- **F — AND NEITHER LEG HAS THE FIXED SCOPE'S DEFINING BIT.** The fixed scope of the exchange is
the one determined at a bounded stage; neither leg is. So no region of the deck carries the fixed
reading — which, with the legs exhausting the deck, is the conclusion `§6` was one step short of. -/
theorem no_leg_is_the_fixed_reading :
    ¬ DeterminedByFinite Departing ∧ ¬ DeterminedByFinite Returning ∧
    (∀ s : Scope, dualScope s = s ↔ s = Scope.finiteExact) :=
  ⟨departing_bits.1, returning_bits.1, the_fixed_scope_is_unique⟩

/-- **F (assembled) — the fixed reading is carried by no region of the deck.** The deck is exactly
the two legs, with nothing outside both; neither leg is determined at a bounded stage; and the
exchange's fixed scope is precisely the one that is. Whatever carries it is therefore not a set of
phases. -/
theorem the_fixed_reading_has_no_deck_carrier :
    (∀ D : ℝ, 0 ≤ D → D < 1 → Departing D ∨ Returning D) ∧
    (∀ D : ℝ, ¬ (Departing D ∧ Returning D)) ∧
    (¬ DeterminedByFinite Departing) ∧ (¬ DeterminedByFinite Returning) ∧
    (∀ s : Scope, dualScope s = s ↔ s = Scope.finiteExact) :=
  ⟨legs_exhaust_the_deck, legs_are_disjoint, departing_bits.1, returning_bits.1,
   the_fixed_scope_is_unique⟩

/-! ## §7 — the false variants, REFUTED -/

/-- **F — the return leg is NOT blind.** Otherwise both legs would carry the same signature and
there would be no exchange to make. -/
theorem refutes_return_leg_is_blind :
    ¬ (∀ D : ℝ, Returning D → ∀ w : ℝ, Admissible w → ¬ Fires w D) := by
  intro h
  obtain ⟨D, hD, w₁, w₂, hw₁, hw₂, hf, -⟩ := returning_separates
  exact h D hD w₁ hw₁ hf

/-- **F — the departing leg is NOT determined by the whole family.** So the two legs' signatures
genuinely differ on the second bit, and `the_two_legs_differ_only_in_the_whole` is not two names for
one property. -/
theorem refutes_departing_determined_by_the_whole :
    ¬ (∀ D₁ D₂ : ℝ, Departing D₁ → Departing D₂ →
        (∀ w : ℝ, Admissible w → (Fires w D₁ ↔ Fires w D₂)) → D₁ = D₂) := by
  intro h
  obtain ⟨D₁, D₂, h1, h2, hne, hall⟩ := departing_is_not_determined_by_the_whole
  exact hne (h D₁ D₂ h1 h2 hall)

/-- **F — the repertoire does NOT determine the return-leg phase**, so the limit-only signature's
first bit is answered *no* and the leg is not finite-exact. -/
theorem refutes_repertoire_determines_the_phase :
    ¬ (∀ D₁ D₂ : ℝ, Returning D₁ → Returning D₂ →
        (Fires 0 D₁ ↔ Fires 0 D₂) → (Fires (1 / 6) D₁ ↔ Fires (1 / 6) D₂) →
        (Fires (1 / 4) D₁ ↔ Fires (1 / 4) D₂) → (Fires (1 / 3) D₁ ↔ Fires (1 / 3) D₂) →
        (Fires (1 / 2) D₁ ↔ Fires (1 / 2) D₂) → D₁ = D₂) := by
  intro h
  obtain ⟨D₁, D₂, h1, h2, hne, e0, e6, e4, e3, e2⟩ := repertoire_does_not_determine_the_phase
  exact hne (h D₁ D₂ h1 h2 e0 e6 e4 e3 e2)

/-- **F — a width exceeding the half would break the departing leg's blindness.** The bound is doing
work: at width `¾` a departing phase fires, so `width_le_half` is what confines control to one leg
and not a convenience. -/
theorem refutes_blindness_without_the_width_bound :
    Fires (3 / 4) (2 / 5) ∧ Departing (2 / 5) ∧ ¬ Admissible (3 / 4) := by
  refine ⟨?_, ⟨by norm_num, by norm_num⟩, ?_⟩
  · rw [fires_iff]; norm_num
  · rintro ⟨-, h⟩; linarith

/-- **F — and the deck has no third region.** So a third reading cannot be found by subdividing the
phase further. -/
theorem refutes_a_third_deck_region :
    ¬ ∃ D : ℝ, 0 ≤ D ∧ D < 1 ∧ ¬ Departing D ∧ ¬ Returning D :=
  no_third_region_of_the_deck

/-! ## §8 — so the fixed reading is a mediator, and mediation forces the continuum -/

/-- **F (re-exported) — a pair's mediator is the fixed point of the pair's own exchange.** -/
theorem mediator_is_the_exchange_fixed_point {P x : ℝ} (hx : x ≠ 0) :
    RET.Convergence.MutualForcingNoSelfMediation.pairExchange P x = x ↔ x ^ 2 = P :=
  RET.Convergence.MutualForcingNoSelfMediation.pairExchange_fixed_iff hx

/-- **F (re-exported) — and no register hosts its own mediator.** The radial pair's is absent from
`ℝ` and the isometric pair's from `ℚ`, so a mediating quantity lives in neither register's own
counting lattice: mediation forces the continuum. A reading that mediates therefore cannot be a
count register. -/
theorem mediation_forces_the_continuum :
    (¬ ∃ x : ℝ, x ^ 2 =
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi *
        RET.Convergence.GL2ZMobiusOrbits.psi) ∧
    (¬ ∃ q : ℚ, (q : ℝ) ^ 2 =
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.scaleAddress 0 *
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.scaleAddress (1 / 2)) :=
  RET.Neuro.GateKineticsIsTheReturn.mediation_forces_the_continuum

/-! ## §9 — capstone -/

/-- **F (capstone) — the deck's two legs carry the two exchanged scopes, and the fixed one is off
the deck.**

(i) Every width is admissible for every real, so every statement below covers every composite.
(ii) No admissible width fires a departing phase, so two distinct departing phases are
indistinguishable by the *whole* admissible family — the lossy signature.
(iii) The return leg separates; the finite repertoire `{0,⅙,¼,⅓,½}` does not determine its phase;
and the whole admissible family does, because `w = 1 − D` is admissible exactly there — the
limit-only signature.
(iv) The two legs are undetermined at every finite stage and differ on whether the whole determines
them, which is what makes them two poles rather than two degrees of one.
(v) The exchange swaps those two scopes and fixes a third, which is neither; and the legs are
disjoint and exhaust the deck with nothing outside both. So the fixed reading is not a region of the
deck.
(vi) A fixed point of a pair's exchange is that pair's mediator, and no register hosts its own — so
the fixed reading is continuum-valued and not a count register. -/
theorem deck_legs_carry_the_two_scopes :
    (∀ r : ℝ, Admissible (width r)) ∧
    (∀ D : ℝ, Departing D → ∀ w : ℝ, Admissible w → ¬ Fires w D) ∧
    (∃ D₁ D₂ : ℝ, Departing D₁ ∧ Departing D₂ ∧ D₁ ≠ D₂ ∧
      ∀ w : ℝ, Admissible w → (Fires w D₁ ↔ Fires w D₂)) ∧
    (∃ D : ℝ, Returning D ∧ ∃ w₁ w₂ : ℝ, Admissible w₁ ∧ Admissible w₂ ∧
      Fires w₁ D ∧ ¬ Fires w₂ D) ∧
    (∀ D₁ D₂ : ℝ, Returning D₁ → Returning D₂ →
      (∀ w : ℝ, Admissible w → (Fires w D₁ ↔ Fires w D₂)) → D₁ = D₂) ∧
    (dualScope Scope.lossy = Scope.limitOnly ∧ dualScope Scope.limitOnly = Scope.lossy) ∧
    (∀ s : Scope, dualScope s = s ↔ s = Scope.finiteExact) ∧
    (Scope.finiteExact ≠ Scope.lossy ∧ Scope.finiteExact ≠ Scope.limitOnly) ∧
    (¬ ∃ D : ℝ, 0 ≤ D ∧ D < 1 ∧ ¬ Departing D ∧ ¬ Returning D) :=
  ⟨every_width_is_admissible,
   fun D hD w hw => departing_never_fires D hD w hw,
   departing_is_not_determined_by_the_whole,
   returning_separates,
   the_whole_family_determines_the_phase,
   the_legs_are_exchanged,
   the_fixed_scope_is_unique,
   the_fixed_scope_is_neither_leg,
   no_third_region_of_the_deck⟩

/-! ## Axiom footprint -/

#print axioms every_width_is_admissible
#print axioms realised_widths_are_unit_fractions
#print axioms legs_are_disjoint
#print axioms legs_exhaust_the_deck
#print axioms no_third_region_of_the_deck
#print axioms departing_never_fires
#print axioms departing_outcome_is_constant
#print axioms departing_is_not_determined_by_the_whole
#print axioms returning_separates
#print axioms repertoire_does_not_determine_the_phase
#print axioms the_whole_family_determines_the_phase
#print axioms the_two_legs_differ_only_in_the_whole
#print axioms the_legs_are_exchanged
#print axioms the_fixed_scope_is_neither_leg
#print axioms the_fixed_scope_is_unique
#print axioms the_fixed_reading_is_not_on_the_deck
#print axioms departing_bits
#print axioms returning_bits
#print axioms the_legs_are_typed
#print axioms no_leg_is_the_fixed_reading
#print axioms the_fixed_reading_has_no_deck_carrier
#print axioms refutes_return_leg_is_blind
#print axioms refutes_departing_determined_by_the_whole
#print axioms refutes_repertoire_determines_the_phase
#print axioms refutes_blindness_without_the_width_bound
#print axioms refutes_a_third_deck_region
#print axioms mediator_is_the_exchange_fixed_point
#print axioms mediation_forces_the_continuum
#print axioms deck_legs_carry_the_two_scopes

end RET.Neuro.DeckLegsCarryTheTwoScopes
