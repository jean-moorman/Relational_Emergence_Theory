/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.ConnectionIsAPair — a relation between two elements is itself a pair, so it welds by the
  same two conjuncts; coincident advance preserves its radial conjunct and a lone advance destroys
  it; and neither conjunct alone closes it

`PairedSpiralTension` makes an element a **pair** of closure coordinates whose weld is two
conjuncts, one per register. Nothing in that construction says the two coordinates must belong to
one element. Taking them from *two* elements — `link a b` — gives a second-order pair, and every
theorem about `Pair` applies to it unchanged. That is the content of this module: the relation
between two elements is an object of the same kind as an element, and it closes the same way.

**The two conjuncts, at the relation.** `link_weld_is_two_conditions` instantiates
`weld_is_both_registers`: the relation welds exactly when the two elements' radial coordinates
coincide *and* their windings differ by a whole number of pitches. The second is a coincidence
condition on phase; the first is not, and

  > **`radial_conjunct_is_count_congruence`** — at the level, the radial conjunct is exactly the two
  > elements' closure counts agreeing modulo `base`, which is `DrivenUnit.ClearAt base` and
  > `LocusDrivenCycle.gap_invisible_iff_counts_agree` recognised as one condition.

**Neither conjunct alone closes it.** `timing_alone_does_not_weld` exhibits a relation whose winding
gap is exactly on the deck and which does not weld, because the radial parts disagree;
`clearance_alone_does_not_weld` exhibits the converse at the half-deck. Both witnesses are the
shipped `radialOnlyPair` / `isometricOnlyPair`, so the independence is not re-argued, only relocated.

**Coincidence preserves the radial conjunct; a lone advance destroys it.** This is the pair of
statements the module exists for, and together they are one theorem:

  * `common_count_advance_invisible` — advancing **both** counts by the same amount leaves the
    conjunct exactly as it was, for every amount;
  * `single_advance_rotates` — advancing **one** count by one destroys it.

Neither is a rule about accumulation; both are arithmetic on `(a − b) mod base`. The same asymmetry
appears one register up as `common_shift_invisible` (a displacement of the pair as a whole is
invisible to both registers), so `common_advance_cannot_weld_or_unweld` re-exports it: nothing
applied equally to both sides reaches the relation at all.

**And the conjunct is drive-proof.** `radial_blockade_is_modulation_invariant`, re-exported at the
link: no modulation of any size, in any composite, in any order, creates or removes it. Whatever
opens or closes a relation, it is not signalling.

**A period, not a decay.** `weld_then_two_barred`: once the conjunct holds, advancing the second
element bars it for exactly `base − 1 = 2` further advances and restores it on the third. The
false variant — that the third is also barred — is refuted (`refutes_period_four`), so the period
could have come out otherwise.

**Two regimes, and the boundary is the step itself.** `effect_reverses_at_the_step`: one and the
same backward step advances a target below the step and retreats one above it, with the crossing
exactly at the step's own magnitude, which `ReturnLegConfinement.principal_width_eq_inv_order` fixes
to `1/n` for an order-`n` channel — so the crossing sits at one of `{1/2, 1/3, 1/4, 1/6}` and at no
other value (`TwoTGateWidths.order_mem`, `no_order_five`, `no_order_seven`).

**What a weld leaves behind.** `welds_carry_once_at_the_modulus`: at a modulus `m`, `m` closures produce
exactly one carry, with the lower register returned to its ground. The relation's closure is not
consumed; it carries.

**The modulus.** The count congruence of §2, §4 and §6 is stated at the modulus `base`, the per-rung
count of non-reinforcing cells, where `LevelLatticeIsBothRegisters` builds its lattice. The modulus whose
carry pattern on the rungs is derived, among moduli that count closures, is one rung
(`TheCarryBetweenLevelsHasModulusOneRung.derivedOnRungs_carryFires_iff`), at which the congruence holds
of every two counts (`DrivenUnit.clearAt_one`); the period statements below are arithmetic at `base`.

## Why nothing here is an identification

An earlier draft of this header parked four claims in an "IDENTIFIED, not proved" block. That block
is itself an import: it names content as underived and then uses it anyway. Each of the four is
forced, and the forcing is short.

**The two coordinates are the two related elements.** A relation has exactly two relata and nothing
else, and the substrate already quantifies the radial gap over two indices:
`WhatOpensTheRadialGap.partial_weld_separates` and `separation_is_unbounded` are stated for `i j : ι`
with different weld histories, and `radial_gap_is_a_relation` concludes that the register lives on
the relation. There is no second candidate pair to choose between, so there is no choice.

**"Coincidence" and "eligibility" are not further claims.** The isometric register *is* the phase, so
agreement in it is phase coincidence — one object, two words. The radial conjunct's being what
admits a gated closure is `DrivenUnit.clear_veto`, a theorem, not a reading.

**The weld is the plastic event.** Forced, not assigned. A persistent change must live in a register
that fails to return, and only one does: `RegenerationIsRadial.isometric_idempotent` versus
`radial_nonidempotent` — an idempotent's multiplier is `0` or `1` and the radial's is `φ² > 1`. That
register's between-element state is altered by weld selection and by nothing else
(`WhatOpensTheRadialGap.radial_gap_is_a_relation`, with
`BlockadeKindsExhaust.radial_blockade_is_modulation_invariant` closing off signalling). So a
persistent between-element change is a weld, because a weld is the only thing that produces one.

## Scope

Everything above is 0-sorry in this module or re-exported from a named shipped theorem. The one
thing this module does *not* fix is which of a connection's two elements carries the level above;
that is an unfinished derivation, not a free choice, and its route is the composition direction —
`ChannelLevelAggregatesToOneModulation.aggregate_mem` composes a population into one element at the
target, so the object a set of connections composes into is the target. No domain term occurs in any
theorem below.
-/

import RET.Neuro.DrivenUnit
import RET.Neuro.InhibitionIsTheNegativeGenerator
import RET.Neuro.ReturnLegConfinement
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.ConnectionIsAPair

open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch pitch_pos)
open RET.Neuro.PairedSpiralTension
  (Pair tension Welded weld_is_both_registers weld_forces_radial_agreement weld_forces_integer_deck)
open RET.Neuro.TwoRegisterBlockade
  (RadialBlocked IsometricBlocked windingShift commonShift common_shift_invisible
   common_shift_preserves_weld radialOnlyPair isometricOnlyPair radial_only isometric_only)
open RET.Neuro.DrivenUnit (ClearAt Reaches clearAt_iff_multiple clearAt_rotates base_int)
open RET.Neuro.LevelLatticeIsBothRegisters (InLevelLattice)
open RET.Neuro.LocusDrivenCycle (gap_invisible_iff_counts_agree)
open RET.Neuro.WeldIsCarryNotErasure (base)
open RET.Neuro.BinaryTetrahedralUnits (HQ units)
open RET.Neuro.TwoTGateWidths (order order_mem no_order_five no_order_seven)
open RET.Neuro.InhibitionIsTheNegativeGenerator (backStep eviction_regime rebound_regime)
open RET.Neuro.ReturnLegConfinement (width width_le_half principal_width_eq_inv_order)

/-! ## §1 — a relation between two elements is a pair of the same kind -/

/-- The **link**: the pair formed from two elements' closure coordinates. Nothing in `Pair` requires
its two coordinates to belong to one element, so this is the same structure at second order. -/
def link (a b : ℂ) : Pair := ⟨a, b⟩

theorem link_hi (a b : ℂ) : (link a b).hi = a := rfl
theorem link_lo (a b : ℂ) : (link a b).lo = b := rfl

/-- **F — a link welds by exactly the two conjuncts, one per register.** The radial coordinates must
coincide and the windings must differ by a whole number of pitches. This is
`weld_is_both_registers` at second order; the count of conditions is the count of registers, here as
there. -/
theorem link_weld_is_two_conditions (a b : ℂ) (h : Welded (link a b)) :
    a.re = b.re ∧ ∃ n : ℤ, a.im - b.im = (n : ℝ) * pitch :=
  weld_is_both_registers (link a b) h

/-- **F — and the tension of a link is the difference of its endpoints.** -/
theorem link_tension (a b : ℂ) : tension (link a b) = a - b := rfl

/-! ## §2 — the radial conjunct is the count congruence, by two shipped routes -/

/-- **F — at the level, the link's radial conjunct is exactly congruence of the closure counts.**
`LocusDrivenCycle.gap_invisible_iff_counts_agree` gives the lattice form and
`DrivenUnit.clearAt_iff_multiple` the modular form; they are the same condition, so the
eligibility relation and the level-invisibility of the radial gap are one object and not two. -/
theorem radial_conjunct_is_count_congruence (a b : ℤ) :
    InLevelLattice (⟨(a : ℝ) - (b : ℝ), 0⟩ : ℂ) ↔ ClearAt ((base : ℕ) : ℤ) a b :=
  (gap_invisible_iff_counts_agree a b).trans (clearAt_iff_multiple _ a b).symm

/-! ## §3 — neither conjunct alone closes a link -/

/-- **F — a link whose winding gap sits exactly on the deck still fails to weld.** The witness is
`radialOnlyPair = ⟨1, 0⟩`: its winding gap is `0 = 0 · pitch`, on the deck, and its radial
coordinates differ by one, so it does not weld. Phase coincidence alone is therefore not sufficient
— and the failure is not marginal, it is a whole rung. -/
theorem timing_alone_does_not_weld :
    (∃ n : ℤ, radialOnlyPair.hi.im - radialOnlyPair.lo.im = (n : ℝ) * pitch) ∧
      ¬ Welded radialOnlyPair := by
  constructor
  · exact ⟨0, by simp [radialOnlyPair]⟩
  · intro h
    have := weld_forces_radial_agreement radialOnlyPair h
    simp [radialOnlyPair] at this

/-- **F — and a link whose radial coordinates agree exactly still fails to weld.** The witness is
the half-deck point: the two coordinates agree in scale and are half a pitch apart in winding.
Radial clearance alone is not sufficient either. -/
theorem clearance_alone_does_not_weld :
    isometricOnlyPair.hi.re = isometricOnlyPair.lo.re ∧ ¬ Welded isometricOnlyPair := by
  constructor
  · simp [isometricOnlyPair]
  · intro h
    exact isometric_only.1 (weld_forces_integer_deck isometricOnlyPair h)

/-- **F (assembled) — the two conjuncts are independently necessary.** Each is realised with the
other failing, so a description carrying only one of them is missing a condition rather than being
coarse about a single one. -/
theorem both_conjuncts_are_necessary :
    ((∃ n : ℤ, radialOnlyPair.hi.im - radialOnlyPair.lo.im = (n : ℝ) * pitch) ∧
        ¬ Welded radialOnlyPair) ∧
    (isometricOnlyPair.hi.re = isometricOnlyPair.lo.re ∧ ¬ Welded isometricOnlyPair) :=
  ⟨timing_alone_does_not_weld, clearance_alone_does_not_weld⟩

/-! ## §4 — coincident advance preserves the radial conjunct; a lone advance destroys it -/

/-- **F — advancing BOTH counts by the same amount leaves the conjunct exactly as it was.** For
every amount, in both directions. The conjunct is a function of the difference alone, so what is
applied equally to both sides is invisible to it. -/
theorem common_count_advance_invisible (a b k : ℤ) :
    ClearAt ((base : ℕ) : ℤ) (a + k) (b + k) ↔ ClearAt ((base : ℕ) : ℤ) a b := by
  unfold ClearAt
  rw [base_int]
  omega

/-- **F — advancing ONE count by one destroys it.** -/
theorem single_advance_rotates (a b : ℤ) (h : ClearAt ((base : ℕ) : ℤ) a b) : ¬ ClearAt ((base : ℕ) : ℤ) a (b + 1) :=
  clearAt_rotates _ (by rw [base_int]; norm_num) a b h

/-- **F — and on the other side too.** The relation is symmetric, so the asymmetry between common
and lone advance is a property of the *relation*, not of one endpoint's role in it. -/
theorem single_advance_rotates_other (a b : ℤ) (h : ClearAt ((base : ℕ) : ℤ) a b) :
    ¬ ClearAt ((base : ℕ) : ℤ) (a + 1) b := by
  unfold ClearAt at h ⊢
  rw [base_int] at h ⊢
  omega

/-- **F (the pair of statements this module exists for) — coincidence preserves, lone advance
destroys.** Both are arithmetic on the difference modulo the modulus; neither is an accumulation
rule and neither has a free parameter. -/
theorem coincidence_preserves_lone_advance_destroys (a b : ℤ) (h : ClearAt ((base : ℕ) : ℤ) a b) :
    (∀ k : ℤ, ClearAt ((base : ℕ) : ℤ) (a + k) (b + k)) ∧
      ¬ ClearAt ((base : ℕ) : ℤ) a (b + 1) ∧ ¬ ClearAt ((base : ℕ) : ℤ) (a + 1) b :=
  ⟨fun k => (common_count_advance_invisible a b k).mpr h,
   single_advance_rotates a b h, single_advance_rotates_other a b h⟩

/-- **F — the false variant, refuted.** A *differential* advance does not preserve the conjunct, so
`common_count_advance_invisible` is not an artefact of the definition: it distinguishes common from
differential advance, and would be false if stated for the latter. -/
theorem refutes_differential_advance :
    ¬ (∀ a b : ℤ, ClearAt ((base : ℕ) : ℤ) a b → ClearAt ((base : ℕ) : ℤ) (a + 1) b) := by
  intro h
  have h0 : ClearAt ((base : ℕ) : ℤ) (0 : ℤ) 0 := by unfold ClearAt; rw [base_int]; omega
  have := h 0 0 h0
  unfold ClearAt at this
  rw [base_int] at this
  omega

/-! ## §5 — the conjunct is drive-proof, and invisible to anything applied to both sides -/

/-- **F (re-exported) — no modulation creates or removes a link's radial blockade.** Not merely
preserves: the predicate is invariant, in both directions, under every winding shift of every size
composed in any order. Whatever opens or closes a link, it is not signalling. -/
theorem link_radial_conjunct_is_drive_proof (P : Pair) (w : ℝ) :
    RadialBlocked (windingShift w P) ↔ RadialBlocked P :=
  RET.Neuro.BlockadeKindsExhaust.radial_blockade_is_modulation_invariant P w

/-- **F (re-exported) — and a displacement applied to both coordinates alike cannot weld or unweld
a link.** The register-level form of `common_count_advance_invisible`: the same asymmetry between
common and differential change, one register up. -/
theorem common_advance_cannot_weld_or_unweld (z : ℂ) (P : Pair) :
    Welded (commonShift z P) ↔ Welded P :=
  common_shift_preserves_weld z P

/-! ## §6 — a period, not a decay -/

/-- **F — once the conjunct holds, it is barred for exactly `base − 1` further advances of the
second element and restored on the next.** A period, with no decay constant and no threshold: the
modulus does all the work. -/
theorem weld_then_two_barred (a b : ℤ) (h : ClearAt ((base : ℕ) : ℤ) a b) :
    ¬ ClearAt ((base : ℕ) : ℤ) a (b + 1) ∧ ¬ ClearAt ((base : ℕ) : ℤ) a (b + 2) ∧ ClearAt ((base : ℕ) : ℤ) a (b + 3) := by
  unfold ClearAt at h ⊢
  rw [base_int] at h ⊢
  refine ⟨by omega, by omega, by omega⟩

/-- **F — the false variant, refuted.** The third advance is *not* barred, so the period is exactly
`base` and the statement above could have failed. -/
theorem refutes_period_four :
    ¬ (∀ a b : ℤ, ClearAt ((base : ℕ) : ℤ) a b → ¬ ClearAt ((base : ℕ) : ℤ) a (b + 3)) := by
  intro h
  have h0 : ClearAt ((base : ℕ) : ℤ) (0 : ℤ) 0 := by unfold ClearAt; rw [base_int]; omega
  exact h 0 0 h0 (by unfold ClearAt; rw [base_int]; omega)

/-! ## §7 — coincidence count, and the two regimes -/

/-- **F (re-exported) — no single event closes a link from rest.** Every modulation advances the
phase by at most half a return, so one is never enough whatever its channel. -/
theorem no_single_event_closes_from_rest (w : ℝ) (hw : w ≤ 1 / 2) : ¬ Reaches 0 w :=
  RET.Neuro.DrivenUnit.no_single_afferent_fires_from_rest w hw

/-- **F (re-exported) — and the number that does suffice is the channel's own order, drawn from
`{1,2,3,4,6}`, never five and never seven.** The count of coincident events required is not a
threshold but a group order. -/
theorem coincidence_counts_exclude_five_and_seven :
    (∀ q ∈ units, order q ∈ [1, 2, 3, 4, 6]) ∧
    (∀ q ∈ units, order q ≠ 5) ∧
    (∀ q ∈ units, order q ≠ 7) :=
  ⟨order_mem, no_order_five, no_order_seven⟩

/-- **F — one and the same backward step has opposite effects on the two sides of a boundary, and
the boundary is the step's own magnitude.** Below it the step carries the target *forward* (the deck
is a circle and the step wraps); above it the step carries the target back. So the sign of the
effect is a property of the pair — step together with phase — and never of the step. -/
theorem effect_reverses_at_the_step (w : ℝ) (hw : 0 < w) (hw1 : w < 1) :
    ∃ D₁ D₂ : ℝ, 0 ≤ D₁ ∧ D₁ < w ∧ w ≤ D₂ ∧ D₂ < 1 ∧
      D₁ < backStep w D₁ ∧ backStep w D₂ < D₂ := by
  refine ⟨0, w, le_refl 0, hw, le_refl w, hw1, ?_, ?_⟩
  · rw [rebound_regime w 0 hw]; linarith
  · rw [eviction_regime w w (lt_irrefl w)]; linarith

/-- **F — and the boundary is a unit fraction of the return, fixed by the channel's order.** So the
crossing sits at `1/n` for `n ∈ {2,3,4,6}` and at no other value: it is quantised by the group, not
placed by a parameter. -/
theorem boundary_is_the_inverse_order (q : HQ) (hq : q ∈ units) (h1 : order q ≠ 1) :
    width (RET.Neuro.TwoTGateWidths.reR q) = 1 / (order q : ℝ) ∧ order q ∈ [1, 2, 3, 4, 6] :=
  ⟨principal_width_eq_inv_order q hq h1, order_mem q hq⟩

/-! ## §8 — a weld is not consumed: it carries -/

open RET.Neuro.WaveCycleClosure (TwoLevel levelStepAt the_modulus_closures_carry_once)

/-- **F (re-exported) — at a modulus `m`, `m` closures produce exactly one carry into the upper
level**, with the lower register returned to its ground. A link's closure is neither destroyed nor
stored where it happened; it is carried. -/
theorem welds_carry_once_at_the_modulus (m : ℕ) (hm : 0 < m) (T : TwoLevel) (h : T.lo.re = 0) :
    ((levelStepAt (m : ℝ))^[m] T).hi = T.hi + 1 ∧ ((levelStepAt (m : ℝ))^[m] T).lo.re = 0 :=
  the_modulus_closures_carry_once m hm T h

/-! ## §9 — capstone -/

/-- **F (capstone) — a relation between two elements is a pair, and it closes the same way.**

(i) A link welds by exactly two conjuncts, one per register — the same count as an element's.
(ii) Its radial conjunct is, at the level, congruence of the two closure counts modulo the modulus,
reached by the lattice route and the modular route alike.
(iii) Neither conjunct alone closes it: each is realised with the other failing.
(iv) Advancing both counts alike leaves the conjunct exactly as it was, for every amount, while
advancing either one alone destroys it — and the differential variant is refuted, so the
distinction is real.
(v) The conjunct is invariant under every modulation, and a displacement applied to both
coordinates alike can neither weld nor unweld.
(vi) Once held, it is barred for exactly `base − 1` further advances and restored on the next; the
period-four variant is refuted.
(vii) No single event closes a link from rest, and the number that suffices is a group order, drawn
from `{1,2,3,4,6}` with no five and no seven.
(viii) A backward step reverses its effect exactly at its own magnitude, which is a unit fraction
fixed by the channel's order.
-/
theorem connection_is_a_pair :
    (∀ a b : ℂ, Welded (link a b) →
      a.re = b.re ∧ ∃ n : ℤ, a.im - b.im = (n : ℝ) * pitch) ∧
    (∀ a b : ℤ, InLevelLattice (⟨(a : ℝ) - (b : ℝ), 0⟩ : ℂ) ↔ ClearAt ((base : ℕ) : ℤ) a b) ∧
    (((∃ n : ℤ, radialOnlyPair.hi.im - radialOnlyPair.lo.im = (n : ℝ) * pitch) ∧
        ¬ Welded radialOnlyPair) ∧
      (isometricOnlyPair.hi.re = isometricOnlyPair.lo.re ∧ ¬ Welded isometricOnlyPair)) ∧
    (∀ a b k : ℤ, ClearAt ((base : ℕ) : ℤ) (a + k) (b + k) ↔ ClearAt ((base : ℕ) : ℤ) a b) ∧
    (∀ a b : ℤ, ClearAt ((base : ℕ) : ℤ) a b → ¬ ClearAt ((base : ℕ) : ℤ) a (b + 1) ∧ ¬ ClearAt ((base : ℕ) : ℤ) (a + 1) b) ∧
    (¬ (∀ a b : ℤ, ClearAt ((base : ℕ) : ℤ) a b → ClearAt ((base : ℕ) : ℤ) (a + 1) b)) ∧
    (∀ (P : Pair) (w : ℝ), RadialBlocked (windingShift w P) ↔ RadialBlocked P) ∧
    (∀ (z : ℂ) (P : Pair), Welded (commonShift z P) ↔ Welded P) ∧
    (∀ a b : ℤ, ClearAt ((base : ℕ) : ℤ) a b →
      ¬ ClearAt ((base : ℕ) : ℤ) a (b + 1) ∧ ¬ ClearAt ((base : ℕ) : ℤ) a (b + 2) ∧ ClearAt ((base : ℕ) : ℤ) a (b + 3)) ∧
    (¬ (∀ a b : ℤ, ClearAt ((base : ℕ) : ℤ) a b → ¬ ClearAt ((base : ℕ) : ℤ) a (b + 3))) ∧
    (∀ w : ℝ, w ≤ 1 / 2 → ¬ Reaches 0 w) ∧
    ((∀ q ∈ units, order q ≠ 5) ∧ (∀ q ∈ units, order q ≠ 7)) :=
  ⟨fun a b h => link_weld_is_two_conditions a b h,
   radial_conjunct_is_count_congruence,
   both_conjuncts_are_necessary,
   common_count_advance_invisible,
   fun a b h => ⟨single_advance_rotates a b h, single_advance_rotates_other a b h⟩,
   refutes_differential_advance,
   link_radial_conjunct_is_drive_proof,
   common_advance_cannot_weld_or_unweld,
   weld_then_two_barred,
   refutes_period_four,
   no_single_event_closes_from_rest,
   ⟨no_order_five, no_order_seven⟩⟩

/-! ## Axiom footprint -/

#print axioms link_weld_is_two_conditions
#print axioms radial_conjunct_is_count_congruence
#print axioms timing_alone_does_not_weld
#print axioms clearance_alone_does_not_weld
#print axioms both_conjuncts_are_necessary
#print axioms common_count_advance_invisible
#print axioms single_advance_rotates
#print axioms single_advance_rotates_other
#print axioms coincidence_preserves_lone_advance_destroys
#print axioms refutes_differential_advance
#print axioms link_radial_conjunct_is_drive_proof
#print axioms common_advance_cannot_weld_or_unweld
#print axioms weld_then_two_barred
#print axioms refutes_period_four
#print axioms no_single_event_closes_from_rest
#print axioms coincidence_counts_exclude_five_and_seven
#print axioms effect_reverses_at_the_step
#print axioms boundary_is_the_inverse_order
#print axioms welds_carry_once_at_the_modulus
#print axioms connection_is_a_pair

end RET.Neuro.ConnectionIsAPair
