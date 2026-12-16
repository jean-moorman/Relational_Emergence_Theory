/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.ChannelLevelAggregatesToOneModulation — a population one level down composes to a
  single modulation of the *same* group, and that composite does not report how many gates its
  constituents had

The gate structure of `AxisGateGroupIsCyclic` / `GateCountIsTheCycleFactorCount` belongs to an
axis. If the gate-carrying object sits one level below the unit, then what the unit sees is not
an axis but the **ordered composite** of a population of them. This module states exactly what
survives that composition and what does not, so that no theorem about the lower level is used
as a theorem about the upper one — the level confusion this tree has already made once.

**What survives — self-similarity.** The composite of any population of units is a unit
(`aggregate_mem`), by closure alone. So the level below does not enlarge the repertoire: the
unit's modulation group is the *same* `2T` its channels draw on. This is what "each cap is the
next bedrock" requires, and it is why the axis vocabulary can be re-used one level up without
being re-derived.

**What does not survive — the gate count.** The composition is not merely lossy but
*directionally* lossy:

  * **every** four-fold modulation is the composite of two three-fold ones
    (`threes_generate_every_four`) — a population living entirely on the body-diagonal axes can
    present, one level up, as a coordinate-axis modulation, and not just in special cases;
  * two four-fold modulations **never** compose to a three-fold one
    (`fours_never_make_a_three`) — the order-4 sector composes within `{1,2,4}`.

So the same reading at the unit can come from a purely three-fold population or a purely
four-fold one (`same_reading_two_populations`, with explicit witnesses), and the unit cannot
tell which. Reading a four-fold composite and concluding "the channels are four-fold" is
exactly the inference the asymmetry forbids; the converse inference is excluded by a theorem
rather than by caution.

**The guard.** `aggregate_not_injective` exhibits two distinct populations *of the same size*
with the same composite, so the fibre of the reading is not a singleton and the composite
cannot be run backwards. Nothing in this module licenses a channel-level conclusion from a
unit-level observation.

## What is proved (0-sorry, no `native_decide`)

`foldl_mem`, `aggregate_mem`, `aggregate_nil`, `aggregate_singleton`, `threeFold_card`,
`fourFold_card`, `four_from_two_threes`, `threes_generate_every_four`,
`fours_never_make_a_three`, `same_reading_two_populations`, `aggregate_not_injective`,
`aggregate_hides_the_gate_count`.
-/

import RET.Neuro.GateCountIsTheCycleFactorCount
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.ChannelLevelAggregatesToOneModulation

open RET.Neuro.BinaryTetrahedralUnits
open RET.Neuro.TwoTAxisCount (canonAxis axes coordAxes)
open RET.Neuro.TwoTGateWidths (order)
open RET.Neuro.AxisGateGroupIsCyclic (gateGroup diagAxes)

/-! ## §1 — the composite of a population -/

/-- The **aggregate** of a population: the ordered composite of its modulations. Order matters
(`BinaryTetrahedralUnits.not_commutative`), which is why this is a fold and not a product over a
multiset. -/
def aggregate (L : List HQ) : HQ := L.foldl mul one

theorem aggregate_nil : aggregate [] = one := rfl

theorem aggregate_singleton : ∀ x ∈ units, aggregate [x] = x := by decide

/-- The fold stays inside the group from any starting point in it. -/
theorem foldl_mem : ∀ (L : List HQ) (acc : HQ), acc ∈ units → (∀ x ∈ L, x ∈ units) →
    L.foldl mul acc ∈ units := by
  intro L
  induction L with
  | nil => intro acc hacc _; simpa using hacc
  | cons a t ih =>
      intro acc hacc hall
      rw [List.foldl_cons]
      refine ih (mul acc a) (mul_closed acc hacc a (hall a (by simp))) ?_
      intro x hx
      exact hall x (by simp [hx])

/-- **REAL — the level below does not enlarge the repertoire.** Any population of modulations
composes to a single modulation of the same group. The unit's `2T` is its channels' `2T`; the
recursion is self-similar, and that is what lets the axis vocabulary be reused one level up
without re-derivation. -/
theorem aggregate_mem (L : List HQ) (h : ∀ x ∈ L, x ∈ units) : aggregate L ∈ units :=
  foldl_mem L one one_mem h

/-! ## §2 — the two sectors -/

/-- The three-fold sector: the order-3 elements, which live only on body-diagonal axes
(`AxisGateGroupIsCyclic.order_three_only_on_diag`). -/
def threeFold : List HQ := units.filter (fun x => decide (order x = 3))

/-- The four-fold sector: the order-4 elements, which live only on coordinate axes. -/
def fourFold : List HQ := units.filter (fun x => decide (order x = 4))

theorem threeFold_card : threeFold.length = 8 := by decide

theorem fourFold_card : fourFold.length = 6 := by decide

/-- **REAL — the three-fold sector sits on the body-diagonal axes.** -/
theorem threeFold_on_diag : ∀ x ∈ threeFold, canonAxis x ∈ diagAxes := by decide

/-- **REAL — the four-fold sector sits on the coordinate axes.** -/
theorem fourFold_on_coord : ∀ x ∈ fourFold, canonAxis x ∈ coordAxes := by decide

/-! ## §3 — the composition is directionally lossy -/

/-- **REAL — two three-fold modulations can compose to a four-fold one.** -/
theorem four_from_two_threes :
    ∃ x ∈ threeFold, ∃ y ∈ threeFold, mul x y ∈ fourFold := by decide

/-- **REAL — EVERY four-fold modulation is the composite of two three-fold ones.** Not a
special case: the whole coordinate sector is reachable from the body-diagonal sector, so a
four-fold reading at the level above carries no evidence at all about its constituents. -/
theorem threes_generate_every_four :
    ∀ z ∈ fourFold, ∃ x ∈ threeFold, ∃ y ∈ threeFold, mul x y = z := by decide

/-- **REAL — two four-fold modulations NEVER compose to a three-fold one.** The order-4 sector
composes within itself and the centre: the coordinate axes are closed. So the loss runs one way
only. -/
theorem fours_never_make_a_three :
    ∀ x ∈ fourFold, ∀ y ∈ fourFold, mul x y ∉ threeFold := by decide

/-- **REAL — the orders a four-fold pair can produce are exactly `{1,2,4}`.** -/
theorem fours_compose_within :
    ∀ x ∈ fourFold, ∀ y ∈ fourFold, order (mul x y) ∈ [1, 2, 4] := by decide

/-! ## §4 — explicit witnesses, and what the level above cannot recover -/

/-- An order-3 modulation on a body-diagonal axis. -/
def a₃ : HQ := ⟨-1, 1, 1, 1⟩
/-- Another. -/
def b₃ : HQ := ⟨-1, 1, 1, -1⟩
/-- An order-4 modulation on a coordinate axis. -/
def c₄ : HQ := ⟨0, 0, 2, 0⟩
/-- Another. -/
def d₄ : HQ := ⟨0, 0, 0, -2⟩

theorem witnesses_mem : a₃ ∈ units ∧ b₃ ∈ units ∧ c₄ ∈ units ∧ d₄ ∈ units := by decide

theorem witness_orders :
    order a₃ = 3 ∧ order b₃ = 3 ∧ order c₄ = 4 ∧ order d₄ = 4 := by decide

/-- **REAL — one reading, two populations of different gate structure.** The three-fold pair
and the four-fold pair have the same composite. -/
theorem same_reading_two_populations : mul a₃ b₃ = mul c₄ d₄ := by decide

theorem witness_same_aggregate : aggregate [a₃, b₃] = aggregate [c₄, d₄] := by decide

theorem witness_lists_distinct : ([a₃, b₃] : List HQ) ≠ [c₄, d₄] := by decide

/-- **REAL — the aggregate is not injective, even at fixed population size.** Two distinct
two-element populations share a composite, so the fibre of the reading is not a singleton and
the composite cannot be run backwards. -/
theorem aggregate_not_injective :
    ∃ L₁ : List HQ, ∃ L₂ : List HQ,
      L₁ ≠ L₂ ∧ L₁.length = L₂.length ∧
      (∀ x ∈ L₁, x ∈ units) ∧ (∀ x ∈ L₂, x ∈ units) ∧
      aggregate L₁ = aggregate L₂ :=
  ⟨[a₃, b₃], [c₄, d₄], witness_lists_distinct, rfl, by decide, by decide,
   witness_same_aggregate⟩

/-- **REAL (assembled) — the composite hides the gate count.** The reading at the level above
is a single modulation of the same group; every four-fold reading is compatible with a purely
three-fold population; a four-fold population can never yield a three-fold reading; and two
same-size populations of different gate structure share a composite. So "the composite has
order `n`" does not license "the constituents have order `n`". -/
theorem aggregate_hides_the_gate_count :
    (∀ L : List HQ, (∀ x ∈ L, x ∈ units) → aggregate L ∈ units) ∧
    (∀ z ∈ fourFold, ∃ x ∈ threeFold, ∃ y ∈ threeFold, mul x y = z) ∧
    (∀ x ∈ fourFold, ∀ y ∈ fourFold, mul x y ∉ threeFold) ∧
    (aggregate [a₃, b₃] = aggregate [c₄, d₄] ∧ ([a₃, b₃] : List HQ) ≠ [c₄, d₄]) :=
  ⟨fun L h => aggregate_mem L h, threes_generate_every_four, fours_never_make_a_three,
   ⟨witness_same_aggregate, witness_lists_distinct⟩⟩

/-! ## Axiom footprint -/

#print axioms aggregate_singleton
#print axioms foldl_mem
#print axioms aggregate_mem
#print axioms threeFold_card
#print axioms fourFold_card
#print axioms threeFold_on_diag
#print axioms fourFold_on_coord
#print axioms four_from_two_threes
#print axioms threes_generate_every_four
#print axioms fours_never_make_a_three
#print axioms fours_compose_within
#print axioms same_reading_two_populations
#print axioms aggregate_not_injective
#print axioms aggregate_hides_the_gate_count

end RET.Neuro.ChannelLevelAggregatesToOneModulation
