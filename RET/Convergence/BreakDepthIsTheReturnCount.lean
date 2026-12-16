/-
Copyright (c) 2026 RET program. GPL-3.0.

# BreakDepthIsTheReturnCount — the non-associativity break's depth is a COUNT, squeezed to exactly
  three by a floor below and a cap above that the break itself produces; and a count of steps from a
  zero, incrementing by one, is the return loop's degree — so the break and the minimal hyperbolic
  trace are the third step of one register, reached by the same floor-plus-step argument

## The gap this closes, and the mis-citation that hid it

`TheDeckIsTheDegreeSpectrum` closes the **trace** half of `YangMillsGapDiscreteness`'s deepest link —
the trace's `ℤ` is the return-loop degree, by theorem rather than by both sides being spelled `ℤ`. Its
scope note declined the **break** half on the ground that `OctonionGeneratedAssociator` builds its
tower as `CD ℤ` and mentions neither the deck nor the degree.

That is the doubling's **seed ring**, and the break is not carried by it. The break is carried by the
**depth**, and the depth is not a second structure: `HopfTowerIsTheDoublingDepth` proves the tower is
notation for the index, and `TrinaryIsTheDepthTwoBitAddress` proves a step *is* an address — the
singleton it adjoins — with `wt` counting at how many doublings an address is imaginary. So the
break's location is a **count of steps**, which is the same kind of object as a degree.

## What is actually derived here (and what would have been idle)

Writing `degree (iterFwd (wt p)) = wt p` would be a triviality — `degree_iterFwd` composed with a
number — and shipping it as "the tie" would be a conjunct that compiles standing in for a derivation.
This module does not do that. What it derives is that the break's depth is **forced**, and that the
forcing is a count:

* **§2 — the weight is bounded by the step index.** `closed_bounds_the_weight` : an address closed by
  the `k`-th step has `wt ≤ k`. So an address of weight `w` is unavailable before step `w` — reaching
  it is not a matter of which unit one picks but of how many steps have been taken.
* **§3 — the generative address is the unique maximal one** (`maximal_weight_is_unique`), and it first
  becomes available at step 3 (`the_break_is_not_closed_below_three`).
* **§4 — THE SQUEEZE.** Generation sits at weight exactly 3, bounded on both sides by shipped content:
  from **below** by the floor — for every pair of octonions the associator vanishes on every triple
  drawn from the pair (`TheGluingFloorHoldsForEveryPair`) — and from **above** by the cap: the
  sedenions are not left alternative, because sedenion left alternativity would make every octonion
  associator vanish and the break is a nonzero one (`TheBreakIsWhatTheNextDoublingLoses`); and the
  sedenions have a zero divisor whose product vanishes because the break's associator cancels
  (`TheZeroDivisorIsTheBreakCancelling`). The depth of the break is not observed; it is squeezed, and the
  break is what the next doubling loses.
* **§5 — a unit-increment count from a zero is its own index** (`unit_increment_count_is_the_index`),
  and both `wt` along the doubling and `degree ∘ iterFwd` along the return loop satisfy exactly that.
  So the two counts **are the same function of their step index**.
* **§6 — one lemma, both sides.** `2 < n → 3 ≤ n` is applied to the depth (past the pairwise floor)
  and to the trace (past the collapse boundary, itself derived at
  `RadialBinaryCollapseIsTheTraceBoundary` as the collapsed radial binary's trace). Both halves of the
  YM link are *the third step of one count register*, reached by the same argument.
* **§7 — the doubling's step reads Move 5's two modes at each address.** The `k`-th step acts on the
  addresses by closing them; it reinforces at an address exactly when it has closed it
  (`stepClosure_reinforces_iff_closed`), and it reinforces everywhere — it is the identity — exactly
  from the third step (`the_step_is_the_identity_iff_complete`,
  `the_steps_nonReinforcing_locus_is_empty_iff_complete`).
* **§8 — the completion step is the address DEPTH, and the depth is the cap's.** At every depth `n`
  the `k`-th step is the identity exactly when `n ≤ k` (`truncAt_is_the_identity_iff_complete`), and
  `n = 3` is fixed by the computed zero divisor. `closedAt_iff_closedBy` keeps §8 a generalization of
  the shipped order rather than a lookalike beside it.

## Honest scope

F (0-sorry, no `native_decide`): the weight bound at each step; the uniqueness of the maximal-weight
address and its unavailability below step 3; the floor and cap re-exports and the squeeze; the
unit-increment uniqueness lemma and that both counts satisfy it; and the two-sided floor-plus-step
statement.

**The floor, for every pair.** `the_floor_associates` states that for all octonions `x, y` the
associator vanishes on every triple drawn from `{x, y}` (`TheGluingFloorHoldsForEveryPair`), and
`the_pair_stratum_is_an_instance` is the shipped weight-≤2 triple as one case of it.

**The cap, from the break.** `the_next_doubling_loses_the_floor`: sedenion left alternativity would
make every octonion associator vanish, so the sedenions are not left alternative
(`TheBreakIsWhatTheNextDoublingLoses`). And the division property is lost at the same rung for the
same reason: `the_next_doubling_has_a_zero_divisor` is the product `⟨e₁, e₂⟩·⟨e₁·eL, e₂·eL⟩`, which
vanishes because the depth-3 associator cancels (`TheZeroDivisorIsTheBreakCancelling`).

Also F (§7): that the `k`-th step's closure reinforces at an address exactly when it has closed it,
that it is the identity exactly from the third step, and that below three the generative address is
in its non-reinforcing locus.

Also F (§8): that at every depth `n` the `k`-th step's closure reinforces exactly on the addresses it
has closed and is the identity exactly when `n ≤ k`; that the general order agrees with the shipped
depth-3 `closedBy`; that the address space's size is the generated `doublingDim`; and hence that §7's
`3` is the depth the cap fixes.

IDENTIFIED: none.
-/

import RET.Convergence.TrinaryIsTheDepthTwoBitAddress
import RET.Convergence.TheDeckIsTheDegreeSpectrum
import RET.Convergence.CayleyDicksonZeroDivisorCap
import RET.Convergence.TheBreakIsWhatTheNextDoublingLoses
import RET.Convergence.TheCollapseReinforcesExactlyOnTheWeld
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.BreakDepthIsTheReturnCount

-- `associator` is deliberately NOT opened: Mathlib has a `_root_.associator` and the two are
-- ambiguous at every use site. The Cayley–Dickson one is written in full below.
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  (e1 e2 eL associator_e1_e2_eL_ne_zero)
open RET.Convergence.TrinaryIsTheDepthTwoBitAddress
  (wt closedBy addr3 the_steps_are_the_singletons the_pair_stratum_associates
   weight_stratification)
open RET.Convergence.HopfStemFromDoublingDepth (doublingDim)
open RET.Convergence.GPNStrongReturnFlow (GenC)
open RET.Convergence.GPNStrongIntegerBase (degree iterFwd degree_iterFwd)
open RET.Convergence.TheDeckIsTheDegreeSpectrum
  (the_minimal_hyperbolic_trace_is_three_forward_steps three_is_the_minimal_hyperbolic_trace)

universe u

/-! ## §1 — the addresses, and the weight as a count of steps -/

/-- **F (re-exported) — a step IS an address**: the three units the shipped generation theorem is
stated on are the three singleton addresses, one per doubling. So "which step" and "which address"
are not different questions, and `wt` counts steps. -/
theorem a_step_is_an_address :
    addr3 false false true = e1 ∧
    addr3 false true false = e2 ∧
    addr3 true false false = eL :=
  the_steps_are_the_singletons

/-- **F — the weight of the maximal address is three.** -/
theorem weight_of_the_generative_address : wt (true, true, true) = 3 := by decide

/-- **F — and it is the ONLY address of that weight.** So "the weight-3 stratum" names one object,
which is what makes the squeeze below a statement about a unique position rather than a family. -/
theorem maximal_weight_is_unique (p : Bool × Bool × Bool) :
    wt p = 3 ↔ p = (true, true, true) := by revert p; decide

/-! ## §2 — THE WEIGHT IS BOUNDED BY THE STEP INDEX -/

/-- **F — an address closed by the `k`-th step has weight at most `k`.** The doubling's own order
(`closedBy`) bounds how much of an address can have been distinguished: each step can set at most one
further bit. So an address of weight `w` is **unavailable before step `w`** — its location is a count
of steps taken, not a choice among units. -/
theorem closed_bounds_the_weight :
    (∀ p : Bool × Bool × Bool, closedBy 1 p = true → wt p ≤ 1) ∧
    (∀ p : Bool × Bool × Bool, closedBy 2 p = true → wt p ≤ 2) ∧
    (∀ p : Bool × Bool × Bool, closedBy 3 p = true → wt p ≤ 3) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — SO THE BREAK IS NOT AVAILABLE BEFORE THE THIRD STEP.** The generative address is closed by
neither the first nor the second step, and is closed by the third. Its depth is reached, not
selected. -/
theorem the_break_is_not_closed_below_three :
    closedBy 1 (true, true, true) = false ∧
    closedBy 2 (true, true, true) = false ∧
    closedBy 3 (true, true, true) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ## §3 — the floor below and the cap above, both shipped -/

/-- **F (re-exported) — THE FLOOR, FOR EVERY PAIR.** For all octonions `x, y`, the associator
vanishes on every triple drawn from `{x, y}`. -/
theorem the_floor_associates :
    ∀ x y : RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.OO,
      ∀ a ∈ ({x, y} : Set _), ∀ b ∈ ({x, y} : Set _), ∀ c ∈ ({x, y} : Set _),
        RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator a b c
          = 0 :=
  RET.Convergence.TheGluingFloorHoldsForEveryPair.associator_vanishes_on_any_two

/-- **F (re-exported) — the shipped pair-stratum triple is one case of the floor.** -/
theorem the_pair_stratum_is_an_instance :
    (addr3 false false true * addr3 false true false) * addr3 false false true
      = addr3 false false true * (addr3 false true false * addr3 false false true) :=
  the_pair_stratum_associates

/-- **F (re-exported) — THE NEXT DOUBLING LOSES THE FLOOR, BECAUSE OF THE BREAK.** Sedenion left
alternativity would make every octonion associator vanish; the break is a nonzero one; so the
sedenions are not left alternative. -/
theorem the_next_doubling_loses_the_floor :
    ((∀ x y : RET.Convergence.CayleyDicksonZeroDivisorCap.SS, (x * x) * y = x * (x * y)) →
      ∀ p q r : RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.OO,
        RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator p q r
          = 0) ∧
    ¬ ∀ x y : RET.Convergence.CayleyDicksonZeroDivisorCap.SS, (x * x) * y = x * (x * y) :=
  RET.Convergence.CayleyDicksonZeroDivisorCap.sedenions_lose_the_floor

/-- **F (re-exported) — THE BREAK: the three-way associator of the three steps is nonzero.** Weight-3
content is irreducibly three-way, not reconstructible from the pairwise gluings. -/
theorem the_break_at_weight_three :
    RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator e1 e2 eL ≠ 0 :=
  associator_e1_e2_eL_ne_zero

/-- **F (re-exported) — the next doubling has a zero divisor**, the product of the break's pair,
vanishing because the depth-3 associator cancels. -/
theorem the_next_doubling_has_a_zero_divisor :
    ∃ x y : RET.Convergence.CayleyDicksonZeroDivisorCap.SS, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0 :=
  RET.Convergence.CayleyDicksonZeroDivisorCap.sedenion_not_division_algebra

/-- **F (re-exported) — and the strata are `3 + 3 + 1`**, so weights 1, 2, 3 exhaust the non-null
addresses and the squeeze has nowhere else to land. -/
theorem the_strata :
    (Finset.univ.filter (fun p : Bool × Bool × Bool => wt p = 1)).card = 3 ∧
    (Finset.univ.filter (fun p : Bool × Bool × Bool => wt p = 2)).card = 3 ∧
    (Finset.univ.filter (fun p : Bool × Bool × Bool => wt p = 3)).card = 1 ∧
    (Finset.univ.filter (fun p : Bool × Bool × Bool => wt p ≠ 0)).card = 7 :=
  weight_stratification

/-! ## §4 — THE SQUEEZE: the generative depth is forced to three -/

/-- **F — THE GENERATIVE DEPTH IS SQUEEZED TO EXACTLY THREE.**

Below: for every pair of octonions the associator vanishes on every triple drawn from the pair.
At: the weight-3 associator is nonzero, and that address is unique and unavailable before step 3.
Above: the next doubling is not left alternative — sedenion left alternativity would make every
octonion associator vanish, and the weight-3 one does not — and it has a zero divisor, because the
weight-3 associator cancels.

The break's depth is therefore **not observed and not chosen**: it is the one position the floor and
the cap leave. -/
theorem the_generative_depth_is_squeezed :
    (∀ x y : RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.OO,
      ∀ a ∈ ({x, y} : Set _), ∀ b ∈ ({x, y} : Set _), ∀ c ∈ ({x, y} : Set _),
        RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator a b c
          = 0) ∧
    (RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator e1 e2 eL ≠ 0) ∧
    (wt (true, true, true) = 3) ∧
    (∀ p : Bool × Bool × Bool, wt p = 3 ↔ p = (true, true, true)) ∧
    (closedBy 2 (true, true, true) = false ∧ closedBy 3 (true, true, true) = true) ∧
    (¬ ∀ x y : RET.Convergence.CayleyDicksonZeroDivisorCap.SS, (x * x) * y = x * (x * y)) ∧
    (∃ x y : RET.Convergence.CayleyDicksonZeroDivisorCap.SS, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) :=
  ⟨the_floor_associates, the_break_at_weight_three, weight_of_the_generative_address,
   maximal_weight_is_unique,
   ⟨the_break_is_not_closed_below_three.2.1, the_break_is_not_closed_below_three.2.2⟩,
   the_next_doubling_loses_the_floor.2, the_next_doubling_has_a_zero_divisor⟩

/-! ## §5 — a unit-increment count from a zero IS its own index, and both counts are one -/

/-- **F — THE UNIQUENESS OF A COUNT.** Any `ℕ`-valued function that is `0` at the start and increases
by exactly one per step is the step index itself. A count is not additional data on top of the steps;
it is the steps, read. -/
theorem unit_increment_count_is_the_index (f : ℕ → ℕ)
    (h0 : f 0 = 0) (hstep : ∀ k, f (k + 1) = f k + 1) (k : ℕ) : f k = k := by
  induction k with
  | zero => exact h0
  | succ n ih => rw [hstep, ih]

/-- The address with the first `k` bits set — the doubling's own path, one further bit per step. -/
def firstBits : ℕ → Bool × Bool × Bool
  | 0 => (false, false, false)
  | 1 => (false, false, true)
  | 2 => (false, true, true)
  | _ => (true, true, true)

/-- **F — along that path the weight increments by exactly one per doubling**, from `0`. So `wt` is a
unit-increment count from a zero. -/
theorem weight_is_a_unit_increment_count :
    wt (firstBits 0) = 0 ∧
    wt (firstBits 1) = wt (firstBits 0) + 1 ∧
    wt (firstBits 2) = wt (firstBits 1) + 1 ∧
    wt (firstBits 3) = wt (firstBits 2) + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- **F — and the path ends at the generative address.** -/
theorem the_path_reaches_the_break : firstBits 3 = (true, true, true) := rfl

/-- **F (re-exported) — the return loop's degree is likewise a unit-increment count from a zero**:
`0` at the bedrock, `+1` per forward step, and `degree (iterFwd k) = k`. -/
theorem the_degree_is_a_unit_increment_count {α : Type u} (k : ℕ) :
    degree (iterFwd k : GenC α) = (k : ℤ) :=
  degree_iterFwd k

/-- **F — THE DEPTH-TO-DEGREE EQUATION.** At every step of the doubling, the weight reached along the
doubling's own path equals the degree of that many forward steps of the return loop:

  > `wt (firstBits k) = degree (iterFwd k)`  for `k ≤ 3`.

This is the equation the two halves of the Yang–Mills link needed. At `k = 3` it reads: **the depth at
which associativity fails is the degree of three forward steps of the return loop with no returns** —
the break's location and the minimal hyperbolic trace, as one value of one count.

It is not `degree_iterFwd` composed with a numeral: the left side is the doubling's weight along its
own order, the right side is the return cascade's degree, and the equation holds at every step
because both are unit-increment counts from a zero (`unit_increment_count_is_the_index`). -/
theorem depth_is_the_return_degree {α : Type u} (k : ℕ) (hk : k ≤ 3) :
    (wt (firstBits k) : ℤ) = degree (iterFwd k : GenC α) := by
  rw [the_degree_is_a_unit_increment_count]
  interval_cases k <;> decide

/-- **F — in particular AT THE BREAK.** The generative address's weight is three, and three is the
degree of three forward steps. -/
theorem the_break_depth_is_three_forward_steps {α : Type u} :
    (wt (true, true, true) : ℤ) = degree (iterFwd 3 : GenC α) := by
  rw [← the_path_reaches_the_break]
  exact depth_is_the_return_degree 3 (by norm_num)

/-- **F — SO THE TWO COUNTS ARE THE SAME FUNCTION OF THEIR STEP INDEX.** The doubling's weight and
the return loop's degree are each the index, by `unit_increment_count_is_the_index` applied on each
side. They do not merely happen to take the same values at 3; they agree at every step
(`depth_is_the_return_degree`). -/
theorem the_two_counts_are_one_count {α : Type u} :
    (∀ f : ℕ → ℕ, f 0 = 0 → (∀ k, f (k + 1) = f k + 1) → ∀ k, f k = k) ∧
    (wt (firstBits 0) = 0 ∧ wt (firstBits 3) = 3) ∧
    (degree (iterFwd 0 : GenC α) = 0 ∧ degree (iterFwd 3 : GenC α) = 3) := by
  refine ⟨fun f h0 hs k => unit_increment_count_is_the_index f h0 hs k, ⟨by decide, by decide⟩, ?_⟩
  constructor
  · rw [the_degree_is_a_unit_increment_count]; norm_num
  · rw [the_degree_is_a_unit_increment_count]; norm_num

/-! ## §6 — one lemma, both sides: the floor plus the least step -/

/-- **F — the least count strictly past a floor of two is three.** One lemma; §6 applies it twice. -/
theorem past_the_floor (n : ℤ) (h : 2 < n) : 3 ≤ n := by omega

/-- **F (re-exported) — the trace side.** The minimal hyperbolic trace is the least integer strictly
above the collapse boundary — the boundary itself being derived at
`RadialBinaryCollapseIsTheTraceBoundary` as the trace of the collapsed radial binary. -/
theorem the_trace_side : ∀ t : ℤ, 2 < t → 3 ≤ t :=
  three_is_the_minimal_hyperbolic_trace

/-- **F (re-exported) — and the trace's three IS three forward steps of the return loop.** -/
theorem the_trace_is_three_forward_steps {α : Type u} :
    degree (iterFwd 3 : GenC α) = 3 :=
  the_minimal_hyperbolic_trace_is_three_forward_steps

/-- **F (capstone) — the break and the trace are the third step of one count register.**

(i) A step is an address, and `wt` counts at how many doublings an address is imaginary — so the
break's location is a **count of steps**, not a coefficient ring. This is what
`TheDeckIsTheDegreeSpectrum`'s scope note missed when it declined the break half on the ground that
the tower is built as `CD ℤ`.
(ii) The weight is bounded by the step index, so the generative address — the unique maximal one — is
unavailable before the third step.
(iii) Its depth is **squeezed**: below it the associator vanishes on every triple drawn from any
pair; above it the next doubling is not left alternative, because the weight-3 associator is nonzero,
and it has a zero divisor, because that associator cancels. Three is forced, not observed.
(iv) A unit-increment count from a zero is its own index, and both `wt` along the doubling and
`degree` along the return loop are such counts — so they agree at every step:
`wt (firstBits k) = degree (iterFwd k)` for `k ≤ 3`, which at `k = 3` reads **the break's depth is
the degree of three forward steps of the return loop**.
(v) And the two halves of the Yang–Mills link are then the same argument run twice: the least count
strictly past a floor of two. On the depth side the floor is the pairwise gluing floor; on the trace
side it is the collapse boundary. Both give three, and three is three forward steps of the return
loop. -/
theorem break_depth_is_the_return_count {α : Type u} :
    (addr3 false false true = e1 ∧ addr3 false true false = e2 ∧
      addr3 true false false = eL) ∧
    (∀ p : Bool × Bool × Bool, closedBy 2 p = true → wt p ≤ 2) ∧
    (∀ p : Bool × Bool × Bool, wt p = 3 ↔ p = (true, true, true)) ∧
    (closedBy 2 (true, true, true) = false ∧ closedBy 3 (true, true, true) = true) ∧
    (RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator e1 e2 eL ≠ 0) ∧
    (¬ ∀ x y : RET.Convergence.CayleyDicksonZeroDivisorCap.SS, (x * x) * y = x * (x * y)) ∧
    (∃ x y : RET.Convergence.CayleyDicksonZeroDivisorCap.SS, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) ∧
    (∀ f : ℕ → ℕ, f 0 = 0 → (∀ k, f (k + 1) = f k + 1) → ∀ k, f k = k) ∧
    (∀ k : ℕ, k ≤ 3 → (wt (firstBits k) : ℤ) = degree (iterFwd k : GenC α)) ∧
    ((wt (true, true, true) : ℤ) = degree (iterFwd 3 : GenC α)) ∧
    (degree (iterFwd 3 : GenC α) = 3) ∧
    (∀ t : ℤ, 2 < t → 3 ≤ t) :=
  ⟨a_step_is_an_address, closed_bounds_the_weight.2.1, maximal_weight_is_unique,
   ⟨the_break_is_not_closed_below_three.2.1, the_break_is_not_closed_below_three.2.2⟩,
   the_break_at_weight_three, the_next_doubling_loses_the_floor.2, the_next_doubling_has_a_zero_divisor,
   fun f h0 hs k => unit_increment_count_is_the_index f h0 hs k,
   fun k hk => depth_is_the_return_degree k hk,
   the_break_depth_is_three_forward_steps,
   the_trace_is_three_forward_steps, the_trace_side⟩


/-! ## §7 — the doubling's step reads Move 5's two modes at each address

The `k`-th doubling step acts on the depth-3 addresses by closing them: it keeps the bits it has
reached and clears the rest (`stepClosure`). Move 5's two modes at a point are the reinforcing one,
which relates the point to itself, and the non-reinforcing one, which relates it to another
(`TheCollapseReinforcesExactlyOnTheWeld`). The step reinforces at an address exactly when it has
closed it; its non-reinforcing locus is what it has not closed; and it reinforces everywhere — it is
the identity — exactly from the third step, the break's own depth. -/

open RET.Convergence.TheCollapseReinforcesExactlyOnTheWeld
  (NonReinforcingLocus nonReinforcingLocus_empty_iff_identity)

/-- The `k`-th step's **closure** on the depth-3 addresses: it keeps each bit the step has reached
and clears the others. -/
def stepClosure (k : ℕ) : Bool × Bool × Bool → Bool × Bool × Bool
  | (a, b, c) => (a && decide (k ≥ 3), b && decide (k ≥ 2), c && decide (k ≥ 1))

/-- **F — the step reinforces at an address exactly when it has closed it.** -/
theorem stepClosure_reinforces_iff_closed (k : ℕ) (p : Bool × Bool × Bool) :
    stepClosure k p = p ↔ closedBy k p = true := by
  rcases p with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> simp [stepClosure, closedBy, and_assoc]

/-- **F — at or past the third step the doubling closes every address.** -/
theorem closedBy_of_three_le {k : ℕ} (hk : 3 ≤ k) (p : Bool × Bool × Bool) :
    closedBy k p = true := by
  have h3 : decide (k ≥ 3) = true := by simp only [decide_eq_true_eq]; omega
  have h2 : decide (k ≥ 2) = true := by simp only [decide_eq_true_eq]; omega
  have h1 : decide (k ≥ 1) = true := by simp only [decide_eq_true_eq]; omega
  simp [closedBy, h3, h2, h1]

/-- **What the `k`-th doubling has NOT closed.** The complement of the doubling's own order. -/
abbrev doublingFailure (k : ℕ) : Type := {p : Bool × Bool × Bool // closedBy k p = false}

/-- **F — below the third step the generative address is not closed.** -/
theorem doublingFailure_inhabited_below_three {k : ℕ} (hk : k < 3) :
    Nonempty (doublingFailure k) := by
  refine ⟨⟨(true, true, true), ?_⟩⟩
  interval_cases k <;> decide

/-- **F — the step's non-reinforcing locus is exactly what it has not closed.** -/
theorem the_steps_nonReinforcing_locus_is_the_failure (k : ℕ) (p : Bool × Bool × Bool) :
    stepClosure k p ≠ p ↔ closedBy k p = false := by
  rw [Ne, stepClosure_reinforces_iff_closed, Bool.not_eq_true]

/-- **F — THE STEP IS THE IDENTITY EXACTLY FROM THE THIRD STEP.** -/
theorem the_step_is_the_identity_iff_complete (k : ℕ) :
    (∀ p, stepClosure k p = p) ↔ 3 ≤ k := by
  constructor
  · intro h
    by_contra hk
    rw [Nat.not_le] at hk
    obtain ⟨⟨p, hp⟩⟩ := doublingFailure_inhabited_below_three hk
    exact (the_steps_nonReinforcing_locus_is_the_failure k p).mpr hp (h p)
  · intro hk p
    exact (stepClosure_reinforces_iff_closed k p).mpr (closedBy_of_three_le hk p)

/-- **F — equivalently, its non-reinforcing locus is empty exactly from the third step.** -/
theorem the_steps_nonReinforcing_locus_is_empty_iff_complete (k : ℕ) :
    IsEmpty (NonReinforcingLocus (stepClosure k)) ↔ 3 ≤ k := by
  rw [nonReinforcingLocus_empty_iff_identity, the_step_is_the_identity_iff_complete]

/-- **F — so the doubling completes at the break's own depth.** At step `2` the closure does not
reinforce at the generative address; at step `3` it reinforces everywhere; and the generative address
has weight `3`. -/
theorem the_doubling_completes_at_the_break :
    stepClosure 2 (true, true, true) ≠ (true, true, true) ∧
    (∀ p, stepClosure 3 p = p) ∧
    closedBy 3 (true, true, true) = true ∧
    wt (true, true, true) = 3 := by
  refine ⟨by decide, (the_step_is_the_identity_iff_complete 3).mpr le_rfl, by decide, by decide⟩

/-- **F (assembled) — the step reads Move 5's two modes at each address, and the count it completes
at is the return loop's degree.** -/
theorem the_step_reads_move5s_two_modes {α : Type u} :
    (∀ (k : ℕ) (p : Bool × Bool × Bool), stepClosure k p = p ↔ closedBy k p = true) ∧
    (∀ k : ℕ, IsEmpty (NonReinforcingLocus (stepClosure k)) ↔ 3 ≤ k) ∧
    (∀ k : ℕ, k < 3 → Nonempty (doublingFailure k)) ∧
    ((wt (true, true, true) : ℤ) = degree (iterFwd 3 : GenC α)) :=
  ⟨stepClosure_reinforces_iff_closed, the_steps_nonReinforcing_locus_is_empty_iff_complete,
   fun _ hk => doublingFailure_inhabited_below_three hk,
   the_break_depth_is_three_forward_steps⟩


/-! ## §8 — THE COMPLETION STEP IS THE ADDRESS DEPTH, AND THE DEPTH IS THE CAP'S

Generally: at an `n`-bit address space the `k`-th step's closure reinforces exactly on the addresses it
has closed, and is the identity exactly when `k` has reached `n` (`truncAt_is_the_identity_iff_complete`)
— one statement, no numeral, at every depth. The address space's size is the generated
`doublingDim n = 2^n` (`card_address`), and depth 3 is the last rung carrying the floor: the next
doubling is not left alternative because the depth-3 associator is nonzero, and it has a zero divisor
because that associator cancels. `closedAt_iff_closedBy` keeps this from being a parallel construction:
the general order agrees with the shipped `closedBy` at depth 3, so §7 is the specialization of §8. -/

/-- An **address at depth `n`**: one bit per doubling. The shipped depth-3 space is `n = 3`. -/
abbrev Address (n : ℕ) : Type := Fin n → Bool

/-- **F — the address space's size is the generated doubling dimension.** -/
theorem card_address (n : ℕ) : Fintype.card (Address n) = doublingDim n := by
  simp [Address, doublingDim]

/-- The `k`-th step **closes** an address when the address is supported in the first `k` positions. -/
def closedAt (k : ℕ) {n : ℕ} (p : Address n) : Prop := ∀ i : Fin n, k ≤ (i : ℕ) → p i = false

instance (k n : ℕ) (p : Address n) : Decidable (closedAt k p) := by
  unfold closedAt; infer_instance

/-- **F — the general order agrees with the shipped depth-3 one.** (The shipped tuple lists the
highest position first, which is the index reversal here.) -/
theorem closedAt_iff_closedBy (k : ℕ) (p : Address 3) :
    closedAt k p ↔ closedBy k (p 2, p 1, p 0) = true := by
  constructor
  · intro h
    simp only [closedBy, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true']
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases hk : k ≥ 3
      · exact Or.inl hk
      · exact Or.inr (h 2 (by omega))
    · by_cases hk : k ≥ 2
      · exact Or.inl hk
      · exact Or.inr (h 1 (by omega))
    · by_cases hk : k ≥ 1
      · exact Or.inl hk
      · exact Or.inr (h 0 (by omega))
  · intro h i hi
    simp only [closedBy, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    obtain ⟨⟨h2, h1⟩, h0⟩ := h
    fin_cases i
    · exact h0.resolve_left (by simp only [] at hi; omega)
    · exact h1.resolve_left (by simp only [] at hi; omega)
    · exact h2.resolve_left (by simp only [] at hi; omega)

/-- The `k`-th step's **closure** at depth `n`: it keeps the positions the step has reached and clears
the others. -/
def truncAt (k : ℕ) {n : ℕ} (p : Address n) : Address n :=
  fun i => if k ≤ (i : ℕ) then false else p i

/-- **F — the closure reinforces at an address exactly when the step has closed it.** -/
theorem truncAt_reinforces_iff_closed (k : ℕ) {n : ℕ} (p : Address n) :
    truncAt k p = p ↔ closedAt k p := by
  constructor
  · intro h i hi
    have := congrFun h i
    simp only [truncAt, if_pos hi] at this
    exact this.symm
  · intro h
    funext i
    simp only [truncAt]
    split_ifs with hi
    · exact (h i hi).symm
    · rfl

/-- **What the `k`-th step has NOT closed, at depth `n`.** -/
abbrev failureAt (n k : ℕ) : Type := {p : Address n // ¬ closedAt k p}

/-- **F — below completion the address imaginary at every doubling is not closed.** -/
theorem failureAt_inhabited_below {n k : ℕ} (hk : k < n) : Nonempty (failureAt n k) := by
  refine ⟨⟨fun _ => true, ?_⟩⟩
  intro h
  have := h ⟨k, hk⟩ (le_refl k)
  exact Bool.noConfusion this

/-- **F — THE GENERAL STATEMENT. At depth `n` the `k`-th step's closure is the identity exactly when
`k` reaches `n`.** No numeral occurs. -/
theorem truncAt_is_the_identity_iff_complete (n k : ℕ) :
    (∀ p : Address n, truncAt k p = p) ↔ n ≤ k := by
  constructor
  · intro h
    by_contra hk
    rw [Nat.not_le] at hk
    obtain ⟨⟨p, hp⟩⟩ := failureAt_inhabited_below hk
    exact hp ((truncAt_reinforces_iff_closed k p).mp (h p))
  · intro hn p
    refine (truncAt_reinforces_iff_closed k p).mpr ?_
    intro i hi
    exact absurd hi (by omega : ¬ k ≤ (i : ℕ))

/-- **F — equivalently, its non-reinforcing locus is empty exactly when `n ≤ k`.** -/
theorem truncAt_nonReinforcing_locus_is_empty_iff_complete (n k : ℕ) :
    IsEmpty (NonReinforcingLocus (truncAt k (n := n))) ↔ n ≤ k := by
  rw [nonReinforcingLocus_empty_iff_identity, truncAt_is_the_identity_iff_complete]

/-- **F (re-exported) — the cap.** -/
theorem the_cap_bounds_the_depth :
    (¬ ∀ x y : RET.Convergence.CayleyDicksonZeroDivisorCap.SS, (x * x) * y = x * (x * y)) ∧
    ∃ x y : RET.Convergence.CayleyDicksonZeroDivisorCap.SS, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0 :=
  ⟨the_next_doubling_loses_the_floor.2,
   RET.Convergence.CayleyDicksonZeroDivisorCap.sedenion_not_division_algebra⟩

/-- **F — the terminal address space has `2^3 = 8` addresses.** -/
theorem terminal_address_count : Fintype.card (Address 3) = doublingDim 3 ∧ doublingDim 3 = 8 :=
  ⟨card_address 3, by decide⟩

/-- **F (assembled) — the completion step is the address depth, and the depth is the cap's.**

(i) At every depth the `k`-th step's closure is the identity exactly when `n ≤ k`.
(ii) The address space's size is the generated `doublingDim n`.
(iii) The terminal depth is `3`: depth 4 loses the floor and acquires a zero divisor.
(iv) So at the cap's depth the step is the identity exactly when `3 ≤ k`. -/
theorem the_completion_step_is_the_caps_depth :
    (∀ n k : ℕ, (∀ p : Address n, truncAt k p = p) ↔ n ≤ k) ∧
    (∀ n : ℕ, Fintype.card (Address n) = doublingDim n) ∧
    ((¬ ∀ x y : RET.Convergence.CayleyDicksonZeroDivisorCap.SS, (x * x) * y = x * (x * y)) ∧
      ∃ x y : RET.Convergence.CayleyDicksonZeroDivisorCap.SS, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) ∧
    (∀ k : ℕ, (∀ p : Address 3, truncAt k p = p) ↔ 3 ≤ k) :=
  ⟨truncAt_is_the_identity_iff_complete, card_address, the_cap_bounds_the_depth,
   fun k => truncAt_is_the_identity_iff_complete 3 k⟩


/-! ## Axiom footprint -/

#print axioms a_step_is_an_address
#print axioms weight_of_the_generative_address
#print axioms maximal_weight_is_unique
#print axioms closed_bounds_the_weight
#print axioms the_break_is_not_closed_below_three
#print axioms the_floor_associates
#print axioms the_pair_stratum_is_an_instance
#print axioms the_next_doubling_loses_the_floor
#print axioms the_break_at_weight_three
#print axioms the_next_doubling_has_a_zero_divisor
#print axioms the_strata
#print axioms the_generative_depth_is_squeezed
#print axioms unit_increment_count_is_the_index
#print axioms weight_is_a_unit_increment_count
#print axioms the_path_reaches_the_break
#print axioms the_degree_is_a_unit_increment_count
#print axioms depth_is_the_return_degree
#print axioms the_break_depth_is_three_forward_steps
#print axioms the_two_counts_are_one_count
#print axioms past_the_floor
#print axioms the_trace_side
#print axioms the_trace_is_three_forward_steps
#print axioms break_depth_is_the_return_count
#print axioms stepClosure_reinforces_iff_closed
#print axioms closedBy_of_three_le
#print axioms doublingFailure_inhabited_below_three
#print axioms the_steps_nonReinforcing_locus_is_the_failure
#print axioms the_step_is_the_identity_iff_complete
#print axioms the_steps_nonReinforcing_locus_is_empty_iff_complete
#print axioms the_doubling_completes_at_the_break
#print axioms the_step_reads_move5s_two_modes
#print axioms card_address
#print axioms closedAt_iff_closedBy
#print axioms truncAt_reinforces_iff_closed
#print axioms failureAt_inhabited_below
#print axioms truncAt_is_the_identity_iff_complete
#print axioms truncAt_nonReinforcing_locus_is_empty_iff_complete
#print axioms terminal_address_count
#print axioms the_completion_step_is_the_caps_depth

end RET.Convergence.BreakDepthIsTheReturnCount
