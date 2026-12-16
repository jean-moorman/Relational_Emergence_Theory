/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.IsolatedUnitSelfModulates — an isolated unit is not unmodulated but self-modulated, so
  it closes after exactly `order` self-applications, and its intrinsic period is quantised to
  `{1,2,3,4,6}` ticks with no `5` and no `7`

**There is no unmodulated unit.** Removing the other does not remove the relation: by Q3 the only
candidate relatum left is the unit itself, so isolation *forces* self-relation rather than
abolishing it — the same move that puts self-relational content on the weld with no external
referent (`RETRiemannClosureNative`). An isolated unit is therefore the **purest** case of
modulation, not a case with none. Whatever the gate machinery says, it says it hardest here.

**What it says.** A unit carries its own group element. That element shifts the deck by exactly
`1/n`, where `n` is its order (`TwoTGateWidths.gate_width_cos`), and `n` applications of it return
to the unit (`self_closes_at_order`) with no earlier return (`no_earlier_closure` — the order is
minimal, decided). So `n` self-applications advance the deck by exactly one full turn
(`order_applications_close_the_deck`): **the unit closes after `n` of its own steps, and `n` is its
own type.**

**Hence the intrinsic period is quantised, and quantised to a set missing two integers.**
`n ∈ {1,2,3,4,6}` (`intrinsic_period_mem`), never `5` (`no_five_tick_period`) and never `7`
(`no_seven_tick_period`) — excluded twice over, being absent from the group's orders *and* not
`3`-smooth (`TwoRhythmFamilies.five_and_seven_excluded_twice`).

**Two nested periodicities, and they are independent.** Within one closure, `n` self-applications
(the unit's type). Across closures, the weld returns the level depth to ground every `base = 3`
(`IsolatedUnitSpikeTrain`). So the full interval is

  > `isi = n · T_tick · φ^{2·(k mod base)}`

whose within-burst ratio is still `φ²` — the type factors out entirely
(`type_does_not_change_the_burst_ratio`) — while the *absolute* period scales with the unit's own
order. So the burst ratio is a cross-type invariant and the period is a type signature; those are
different observables and the model separates them.

## Honest scope

F (0-sorry, this module): the self-closure count and its minimality; the deck advance per
self-application; that `n` applications close exactly one turn; the quantisation and the two
exclusions; the interval law with the type factor and the invariance of the burst ratio under it.

IDENTIFIED (the reading, not proved here): that the unit's self-relation is realised as repeated
application of its *own* element — Q3 forces self-relation and the unit's element is what it has to
relate by, but the identification of "one self-application" with "one tick of a common clock" is a
reading, and it is what makes `n` a *period* rather than merely a count. The interval law inherits
`IsolatedUnitSpikeTrain`'s own identification (duration proportional to scale). No ion is named in
any theorem.
-/

import RET.Neuro.IsolatedUnitSpikeTrain
import RET.Neuro.AxisGateGroupIsCyclic
import RET.Neuro.TwoRhythmFamilies
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.IsolatedUnitSelfModulates

open RET.Neuro.BinaryTetrahedralUnits
open RET.Neuro.TwoTGateWidths (order reR gate_width_cos order_mem no_order_five no_order_seven)
open RET.Neuro.AxisGateGroupIsCyclic (npow)
open RET.Neuro.IsolatedUnitSpikeTrain (levelDepth levelDepth_values isi)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi one_lt_phi)
open RET.Neuro.WeldIsCarryNotErasure (base)

/-! ## §1 — the unit closes after exactly `order` self-applications -/

/-- **F — `n` self-applications return the unit to the identity.** The unit's own element, applied
to itself `order` times, closes. -/
theorem self_closes_at_order : ∀ q ∈ units, npow (order q) q = one := by decide

/-- **F — and no fewer do.** For every positive `m` strictly below the order, the `m`-th
self-application has not closed: the order is the *minimal* self-closure count, so the intrinsic
period is `n` and not a multiple or divisor of it. -/
theorem no_earlier_closure :
    ∀ q ∈ units, ∀ m ∈ [1, 2, 3, 4, 5], m < order q → npow m q ≠ one := by decide

/-- **F (re-exported) — each self-application shifts the deck by `1/n`.** -/
theorem deck_advance_per_application :
    ∀ q ∈ units, Real.cos (2 * Real.pi * (1 / (order q : ℝ))) = reR q := gate_width_cos

/-- **F — `n` applications advance the deck by exactly one full turn.** `n · (1/n) = 1`: the
self-modulation closes the deck precisely, neither over- nor under-shooting. -/
theorem order_applications_close_the_deck (q : HQ) (hq : q ∈ units) :
    (order q : ℝ) * (1 / (order q : ℝ)) = 1 := by
  have h := order_mem q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  have hne : order q ≠ 0 := by rcases h with h | h | h | h | h <;> rw [h] <;> norm_num
  have : ((order q : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr hne
  field_simp

/-! ## §2 — the intrinsic period is quantised, and two integers are missing -/

/-- The **intrinsic period** of an isolated unit, in self-applications: its own order. -/
def intrinsicPeriod (q : HQ) : ℕ := order q

/-- **F — the intrinsic period lies in `{1,2,3,4,6}`.** -/
theorem intrinsic_period_mem : ∀ q ∈ units, intrinsicPeriod q ∈ [1, 2, 3, 4, 6] := order_mem

/-- **F — no isolated unit has a five-tick intrinsic period.** -/
theorem no_five_tick_period : ∀ q ∈ units, intrinsicPeriod q ≠ 5 := no_order_five

/-- **F — and none has a seven-tick one.** -/
theorem no_seven_tick_period : ∀ q ∈ units, intrinsicPeriod q ≠ 7 := no_order_seven

/-- **F — every realisable intrinsic period is attained.** The five values are not an upper
envelope; each occurs. -/
theorem intrinsic_periods_attained :
    ∀ n ∈ [1, 2, 3, 4, 6], ∃ q ∈ units, intrinsicPeriod q = n :=
  RET.Neuro.TwoTGateWidths.orders_attained

/-- **F — the intrinsic period is `3`-smooth.** So the exclusions of `5` and `7` hold twice over:
absent from the group's orders, and absent from the smooth family
(`TwoRhythmFamilies.five_and_seven_excluded_twice`). -/
theorem intrinsic_period_smooth3 :
    ∀ q ∈ units, RET.Neuro.TwoRhythmFamilies.Smooth3 (intrinsicPeriod q) :=
  RET.Neuro.TwoRhythmFamilies.order_is_smooth3

/-! ## §3 — the two nested periodicities -/

/-- The **full interval** of an isolated unit: its own period in ticks, times the tick, times the
scale it has reached — the type factor and the weld factor, nested. -/
noncomputable def isiTyped (T_tick : ℝ) (q : HQ) (k : ℕ) : ℝ :=
  (intrinsicPeriod q : ℝ) * isi T_tick k

/-- **F — the type factors out of the burst ratio entirely.** Whatever the unit's order, successive
intervals within a burst still stand in the ratio `φ²`. So the burst ratio is a **cross-type
invariant** and cannot be used to read the type. -/
theorem type_does_not_change_the_burst_ratio (T_tick : ℝ) (q : HQ) :
    isiTyped T_tick q 1 = phi ^ 2 * isiTyped T_tick q 0 ∧
    isiTyped T_tick q 2 = phi ^ 2 * isiTyped T_tick q 1 := by
  unfold isiTyped
  obtain ⟨h1, h2⟩ := RET.Neuro.IsolatedUnitSpikeTrain.isi_ratio_within_burst T_tick
  constructor
  · rw [h1]; ring
  · rw [h2]; ring

/-- **F — and the burst is still periodic with period `base`.** -/
theorem isiTyped_periodic (T_tick : ℝ) (q : HQ) (k : ℕ) :
    isiTyped T_tick q (k + base) = isiTyped T_tick q k := by
  unfold isiTyped
  rw [RET.Neuro.IsolatedUnitSpikeTrain.isi_periodic]

/-- **F — while the absolute period IS the type.** Two units of different order have intervals in
the ratio of their orders, so the *period* is a type signature exactly where the *ratio* is not. -/
theorem absolute_period_is_the_type (T_tick : ℝ) (q r : HQ) (k : ℕ)
    (h : isi T_tick k ≠ 0) :
    isiTyped T_tick q k / isiTyped T_tick r k
      = (intrinsicPeriod q : ℝ) / (intrinsicPeriod r : ℝ) := by
  unfold isiTyped
  field_simp

/-- **F — so the period ratios between types are drawn from `{1,2,3,4,6}` and never involve `5` or
`7`.** A falsifiable statement about a population of isolated cells: the intrinsic-period ratios
form a rational lattice with no factor of five and no factor of seven. -/
theorem period_ratios_avoid_five_and_seven :
    ∀ q ∈ units, ∀ r ∈ units,
      intrinsicPeriod q ∈ [1, 2, 3, 4, 6] ∧ intrinsicPeriod r ∈ [1, 2, 3, 4, 6] ∧
      intrinsicPeriod q ≠ 5 ∧ intrinsicPeriod q ≠ 7 := by
  intro q hq r hr
  exact ⟨intrinsic_period_mem q hq, intrinsic_period_mem r hr,
    no_five_tick_period q hq, no_seven_tick_period q hq⟩

/-! ## §4 — capstone -/

/-- **F (capstone) — the isolated unit self-modulates, and that fixes its period.**

(i) The unit's own element closes after exactly `order` self-applications, and no fewer.
(ii) Each self-application shifts the deck by `1/n`, and `n` of them advance it by exactly one
turn.
(iii) So the intrinsic period is quantised to `{1,2,3,4,6}` ticks — attained at each value, never
`5`, never `7`, and `3`-smooth.
(iv) Nested with the weld's period-`base` burst, the type factors out of the burst ratio (which
stays `φ²`, a cross-type invariant) while setting the absolute period (a type signature). -/
theorem isolated_unit_self_modulates :
    (∀ q ∈ units, npow (order q) q = one) ∧
    (∀ q ∈ units, ∀ m ∈ [1, 2, 3, 4, 5], m < order q → npow m q ≠ one) ∧
    (∀ q ∈ units, intrinsicPeriod q ∈ [1, 2, 3, 4, 6]) ∧
    (∀ q ∈ units, intrinsicPeriod q ≠ 5 ∧ intrinsicPeriod q ≠ 7) ∧
    (∀ n ∈ [1, 2, 3, 4, 6], ∃ q ∈ units, intrinsicPeriod q = n) ∧
    (∀ (T_tick : ℝ) (q : HQ),
      isiTyped T_tick q 1 = phi ^ 2 * isiTyped T_tick q 0 ∧
      isiTyped T_tick q 2 = phi ^ 2 * isiTyped T_tick q 1) :=
  ⟨self_closes_at_order, no_earlier_closure, intrinsic_period_mem,
   fun q hq => ⟨no_five_tick_period q hq, no_seven_tick_period q hq⟩,
   intrinsic_periods_attained, type_does_not_change_the_burst_ratio⟩

/-! ## Axiom footprint -/

#print axioms self_closes_at_order
#print axioms no_earlier_closure
#print axioms deck_advance_per_application
#print axioms order_applications_close_the_deck
#print axioms intrinsic_period_mem
#print axioms no_five_tick_period
#print axioms no_seven_tick_period
#print axioms intrinsic_periods_attained
#print axioms intrinsic_period_smooth3
#print axioms type_does_not_change_the_burst_ratio
#print axioms isiTyped_periodic
#print axioms absolute_period_is_the_type
#print axioms isolated_unit_self_modulates

end RET.Neuro.IsolatedUnitSelfModulates
