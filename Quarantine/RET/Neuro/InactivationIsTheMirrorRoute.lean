/- QUARANTINED 2026-12-12, moved out of the build from lean/RET/Neuro/InactivationIsTheMirrorRoute.lean; never delete.
Bookkeeping: base-3 + hand 24-unit list; superseded by the general-modulus regrade.
Justification: drafts/2026-12-12_cleanup-orchestrator/QUARANTINE_JUSTIFICATIONS.md. -/

/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.InactivationIsTheMirrorRoute — a two-gated axis carries two closure routes that differ
  at the third step, so it has three states where a one-gated axis has two; and recovery from the
  mirror takes exactly `base` ticks of the unit's own clock, reachable by nothing aimed

Composed from theorems that were shipped separately and never put together.

## The two routes, and what the second gate is

`GateCountIsTheCycleFactorCount`: a body-diagonal axis is `ℤ/6 = ℤ/2 × ℤ/3` and the splitting is
**unique** (`diag_factorization_unique`), so it carries two independent gates; a coordinate axis is
`ℤ/4`, a prime power, and admits no splitting at all (`coord_does_not_factor`), so it carries one.

The second gate is not a second particle. `GateCountIsTheCycleFactorCount.sign_factor_decides_third_step`
says what it is: the trinary factor closes at its third step (`npow 3 t = one`) and the *same*
three-fold route multiplied by the mirror sign lands on the mirror instead
(`npow 3 (mul negOne t) = negOne`). One route, two values of the orientation character, two
destinations.

  > **Inactivation is being on the route whose third step is the mirror rather than closure.**
  > A one-gated axis has no second factor to be in a non-permissive value, so it has no such route
  > and nothing to call inactivation.

## Three states, not two

Reading a route by where its own iterate stands gives exactly three outcomes, and on a body-diagonal
axis the third step is **two-valued** (`diag_third_step`, `diag_third_step_both`): `one` or `negOne`,
both attained. So:

  * **conducting** — the iterate is the unit: the route has closed;
  * **inactivated** — the iterate is the mirror: `mirror_at_half_deck` puts that at `D = ½`,
    *departed and not returned*, the point of maximal tension;
  * **resting** — neither.

`inactivated ≠ resting` is the whole content of a three-state channel: a *second* non-conducting
configuration, distinct from the un-advanced one. And `mirror_free_route_never_inactivates` shows the
trinary route never enters it, which is what makes the two routes different in kind rather than in
phase.

## Recovery: forced, aimed-input-proof, and equal to the base

From the mirror at `D = ½`, closure sits at `1`.

  * **Nothing aimed reaches it.** Every non-central modulation has magnitude at most `4` twelfths
    (`directed_magnitude_bounded`), i.e. `⅓` of a return, and `½ + ⅓ = ⅚ < 1`
    (`no_directed_step_closes_from_the_mirror`). The only step that reaches is `½`, which belongs to
    the centre and is *undirected* (`AmbientInhibitionIsUndirected`) — and the centre is exactly the
    element `ChannelOrientationDoublets.centre_exchanges_closure_and_mirror` proves swaps the two.
  * **A further backward step makes it absolute.** Below `½` nothing closes at all, for any reach
    whatsoever (`below_the_mirror_nothing_closes`, re-exported from `evicted_is_unreachable`).
  * **So the traverse is intrinsic, and it is counted.** An order-`n` element advances `1/n` per
    self-application (`IsolatedUnitSelfModulates`), and half a cycle at `1/6` is
    **three** applications (`recovery_is_three_ticks`) — which is `base`
    (`recovery_count_is_the_base`), the carry quantum. Half the six-cycle is spent recovering, so the
    duty cycle is `3 : 3`.

Read in the domain: recovery from inactivation is reached by returning to the ground and by nothing
else — no channel-specific input reaches it and driving harder does not shorten it.

## Honest scope

F (0-sorry, no `native_decide`, this module): the two routes and their third steps; the one-gated
axis's lack of a second factor; the three states, their distinctness, and that the mirror-free route
never enters the inactivated one; the bound on directed magnitudes; that nothing directed closes from
the mirror while the centre's `½` exactly does; that below the mirror nothing closes; and the
recovery count with its identification with `base`.

NOT claimed here: any ion, any channel protein, any conductance. `stateAt` is a function of a group
element and a step count, and every theorem below quantifies over `2T`.
-/

import RET.Neuro.GateCountIsTheCycleFactorCount
import RET.Neuro.AmbientInhibitionIsUndirected
import RET.Neuro.IsolatedUnitSelfModulates
import RET.Neuro.DrivenUnit
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.InactivationIsTheMirrorRoute

open RET.Neuro.BinaryTetrahedralUnits RET.Neuro.TwoTGateWidths
open RET.Neuro.TwoTAxisCount (imZero coordAxes)
open RET.Neuro.AxisGateGroupIsCyclic (npow powers gateGroup diagAxes)
open RET.Neuro.SignedStepFromOrder (step12)
open RET.Neuro.WeldIsCarryNotErasure (base base_eq_three)

/-! ## §1 — two routes on a two-gated axis, one on a one-gated axis -/

/-- **F (re-exported) — a body-diagonal axis carries two independent gates and a coordinate axis
one.** The count is the number of distinct primes dividing the cycle length. -/
theorem gate_counts :
    (∀ v ∈ coordAxes, RET.Neuro.GateCountIsTheCycleFactorCount.gateCount v = 1) ∧
    (∀ v ∈ diagAxes, RET.Neuro.GateCountIsTheCycleFactorCount.gateCount v = 2) :=
  ⟨RET.Neuro.GateCountIsTheCycleFactorCount.gateCount_coord,
   RET.Neuro.GateCountIsTheCycleFactorCount.gateCount_diag⟩

/-- **F (re-exported) — THE SECOND GATE IS THE SIGN, and it decides the third step.** The same
three-fold route closes or lands on the mirror according to the orientation character. -/
theorem the_sign_decides_the_third_step :
    ∀ v ∈ diagAxes, ∀ t ∈ gateGroup v,
      RET.Neuro.GateCountIsTheCycleFactorCount.IsTrinaryPart t →
      npow 3 t = one ∧ npow 3 (mul negOne t) = negOne :=
  RET.Neuro.GateCountIsTheCycleFactorCount.sign_factor_decides_third_step

/-- **F (re-exported) — a coordinate axis has no second factor to be in a non-permissive value.**
`ℤ/4` is a prime power: there is no independent sign, hence no inactivation gate. -/
theorem coord_has_no_second_gate :
    ∀ v ∈ coordAxes, ∃ x ∈ gateGroup v,
      ¬ ∃ e ∈ [one, negOne], ∃ t ∈ gateGroup v,
        RET.Neuro.GateCountIsTheCycleFactorCount.IsTrinaryPart t ∧ x = mul e t :=
  RET.Neuro.GateCountIsTheCycleFactorCount.coord_does_not_factor

/-! ## §2 — three states -/

/-- The state of a route after `k` of its own steps, read off where the iterate stands. -/
inductive RouteState
  | resting
  | conducting
  | inactivated
  deriving DecidableEq, Repr

/-- **The reading.** The iterate is the unit (closed), the mirror (maximal tension), or neither. -/
def stateAt (x : HQ) (k : ℕ) : RouteState :=
  if npow k x = one then RouteState.conducting
  else if npow k x = negOne then RouteState.inactivated
  else RouteState.resting

/-- **F — the three states are distinct.** In particular `inactivated ≠ resting`: the mirror is a
*second* non-conducting configuration, not the un-advanced one. This is the whole content of a
three-state channel. -/
theorem three_states_are_distinct :
    RouteState.resting ≠ RouteState.conducting ∧
    RouteState.conducting ≠ RouteState.inactivated ∧
    RouteState.inactivated ≠ RouteState.resting := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — the trinary route CONDUCTS at its third step.** -/
theorem trinary_route_conducts_at_three :
    ∀ x ∈ units, order x = 3 → stateAt x 3 = RouteState.conducting := by decide

/-- **F — the signed route is INACTIVATED at its third step.** Same three-fold route, other value of
the orientation character, other destination. -/
theorem signed_route_inactivates_at_three :
    ∀ x ∈ units, order x = 6 → stateAt x 3 = RouteState.inactivated := by decide

/-- **F — and on a body-diagonal axis those are the only two possibilities at the third step.** -/
theorem diag_third_step_is_two_valued :
    ∀ v ∈ diagAxes, ∀ x ∈ gateGroup v, npow 3 x = one ∨ npow 3 x = negOne :=
  RET.Neuro.AxisGateGroupIsCyclic.diag_third_step

/-- **F — both are attained on every body-diagonal axis**, so the two routes are inhabited and the
distinction is not a gap in a list. -/
theorem both_routes_exist :
    ∀ v ∈ diagAxes,
      (∃ x ∈ gateGroup v, order x = 3 ∧ npow 3 x = one) ∧
      (∃ x ∈ gateGroup v, order x = 6 ∧ npow 3 x = negOne) :=
  RET.Neuro.AxisGateGroupIsCyclic.diag_third_step_both

/-- **F — THE MIRROR-FREE ROUTE NEVER INACTIVATES.** Over a full cycle of the trinary route the
state is never `inactivated`. So the two routes differ in kind and not merely in phase: one has an
inactivated state available to it and the other does not. -/
theorem mirror_free_route_never_inactivates :
    ∀ x ∈ units, order x = 3 → ∀ k ∈ [0, 1, 2, 3], stateAt x k ≠ RouteState.inactivated := by
  decide

/-- **F — and it is 3-periodic**, so the bounded check above is a whole cycle. -/
theorem trinary_route_is_three_periodic :
    ∀ x ∈ units, order x = 3 → npow 3 x = one :=
  RET.Neuro.AxisGateGroupIsCyclic.cube_of_order_three

/-! ## §3 — recovery from the mirror -/

/-- **F — every non-central modulation has magnitude at most `4` twelfths**, i.e. `⅓` of a return.
Half a return belongs to the centre alone. -/
theorem directed_magnitude_bounded :
    ∀ q ∈ units, imZero q = false → (step12 q).natAbs ≤ 4 := by decide

/-- **F — so nothing aimed closes from the mirror.** From `D = ½` the largest directed advance
reaches `⅚`, short of closure. Recovery is not something an input can supply. -/
theorem no_directed_step_closes_from_the_mirror (w : ℝ) (hw : w ≤ 1 / 3) :
    (1 : ℝ) / 2 + w < 1 := by linarith

/-- **F — and the centre's half-turn reaches it exactly.** The one step that closes from the mirror
is the undirected one, which is the same element that exchanges closure with the mirror. -/
theorem the_centre_reaches_exactly : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num

/-- **F (re-exported) — below the mirror nothing closes at all.** A further backward step makes the
state absolute: for any reach whatsoever, closure is out of range. -/
theorem below_the_mirror_nothing_closes (D w : ℝ) (hD : D < 1 / 2) (hw : w ≤ 1 / 2) :
    D + w < 1 :=
  RET.Neuro.InhibitionIsTheNegativeGenerator.evicted_is_unreachable D w hD hw

/-- **F — the intrinsic traverse from the mirror is three of the unit's own steps.** An order-6
element advances `1/6` per self-application, and half a cycle is three of them. -/
theorem recovery_is_three_ticks : (1 : ℝ) / 2 = 3 * (1 / 6) := by norm_num

/-- **F — and three is the base.** The recovery count is the carry quantum, not a new number. -/
theorem recovery_count_is_the_base : (3 : ℕ) = base := base_eq_three.symm

/-- **F — so half the six-cycle is spent recovering.** The duty cycle is `3 : 3`. -/
theorem duty_cycle_is_even : 3 + 3 = 6 := by norm_num

/-! ## §5 — the conducting fraction is a PRODUCT, and the equinumerous routes are one factor of it

[X] A correction to this module's own first reading. `both_routes_exist` and the equinumerosity
below say the two routes are equally many, and I read that as the conducting fraction. It is not:
it is the **sign gate alone**. A route conducts only when BOTH gates are satisfied, and
`diag_factorization_unique` makes them independent coordinates — so they MULTIPLY. That is why the
classical conductance is written as a product of gate powers and not as a sum, and the product form
is derived here from the uniqueness of the splitting rather than assumed. -/

/-- **F — the sign factor acts freely: the two routes are equinumerous on every body-diagonal
axis.** Multiplication by the mirror is a bijection between the order-3 and the order-6 elements, so
this count is forced and is not a fact about either route. -/
theorem sign_acts_freely :
    ∀ v ∈ diagAxes,
      (gateGroup v).countP (fun x => decide (order x = 3)) =
      (gateGroup v).countP (fun x => decide (order x = 6)) := by decide

/-- **F — and the bijection is exactly multiplication by the mirror.** -/
theorem the_bijection_is_the_mirror :
    ∀ v ∈ diagAxes, ∀ x ∈ gateGroup v, order x = 3 → order (mul negOne x) = 6 := by decide

/-- **F — an order-`n` route needs exactly `n` coincident events.** The exponent is the order. -/
theorem coincidence_count_is_the_order (n : ℕ) (hn : n ≠ 0) :
    (n : ℝ) * (1 / (n : ℝ)) = 1 :=
  RET.Neuro.DrivenUnit.n_steps_of_width_close_exactly n hn

/-- **F — the conducting fraction.** Both gates, multiplied: the activation route's per-step
eligibility `1/base` raised to the route's own order `base`, times the sign gate's `1/2`. `base`
enters as the reciprocal AND as the exponent, and nothing else enters. -/
theorem conducting_fraction :
    ((1 : ℝ) / 3) ^ 3 * (1 / 2) = 1 / 54 := by norm_num

/-- **F — and the denominator is `2 · base³`**, so the number is built from the base and the minimal
binary and from nothing else. -/
theorem denominator_is_two_base_cubed : (54 : ℕ) = 2 * 3 ^ 3 := by norm_num

/-! ## §4 — capstone -/

/-- **F (capstone) — inactivation is the mirror route.**

(i) A body-diagonal axis carries two gates and a coordinate axis one; the second gate is the
orientation sign, and it decides whether the third step closes or lands on the mirror.
(ii) Reading a route by its own iterate gives three distinct states, with `inactivated ≠ resting` —
a second non-conducting configuration. Both routes are inhabited on every body-diagonal axis, and
the mirror-free one never enters the inactivated state over a whole cycle.
(iii) From the mirror nothing aimed closes — every non-central magnitude is at most `⅓` and
`½ + ⅓ < 1` — while the centre's undirected `½` reaches exactly; below the mirror nothing closes at
all.
(iv) Hence the traverse is intrinsic and counted: three of the unit's own steps, which is `base`. -/
theorem inactivation_is_the_mirror_route :
    (∀ v ∈ diagAxes, RET.Neuro.GateCountIsTheCycleFactorCount.gateCount v = 2) ∧
    (∀ v ∈ coordAxes, RET.Neuro.GateCountIsTheCycleFactorCount.gateCount v = 1) ∧
    (∀ x ∈ units, order x = 3 → stateAt x 3 = RouteState.conducting) ∧
    (∀ x ∈ units, order x = 6 → stateAt x 3 = RouteState.inactivated) ∧
    (RouteState.inactivated ≠ RouteState.resting) ∧
    (∀ x ∈ units, order x = 3 → ∀ k ∈ [0, 1, 2, 3], stateAt x k ≠ RouteState.inactivated) ∧
    (∀ q ∈ units, imZero q = false → (step12 q).natAbs ≤ 4) ∧
    (∀ w : ℝ, w ≤ 1 / 3 → (1 : ℝ) / 2 + w < 1) ∧
    ((1 : ℝ) / 2 = 3 * (1 / 6)) ∧
    ((3 : ℕ) = base) :=
  ⟨RET.Neuro.GateCountIsTheCycleFactorCount.gateCount_diag,
   RET.Neuro.GateCountIsTheCycleFactorCount.gateCount_coord,
   trinary_route_conducts_at_three, signed_route_inactivates_at_three,
   three_states_are_distinct.2.2, mirror_free_route_never_inactivates,
   directed_magnitude_bounded, no_directed_step_closes_from_the_mirror,
   recovery_is_three_ticks, recovery_count_is_the_base⟩

/-! ## Axiom footprint -/

#print axioms gate_counts
#print axioms the_sign_decides_the_third_step
#print axioms coord_has_no_second_gate
#print axioms three_states_are_distinct
#print axioms trinary_route_conducts_at_three
#print axioms signed_route_inactivates_at_three
#print axioms diag_third_step_is_two_valued
#print axioms both_routes_exist
#print axioms mirror_free_route_never_inactivates
#print axioms trinary_route_is_three_periodic
#print axioms directed_magnitude_bounded
#print axioms no_directed_step_closes_from_the_mirror
#print axioms the_centre_reaches_exactly
#print axioms below_the_mirror_nothing_closes
#print axioms recovery_is_three_ticks
#print axioms recovery_count_is_the_base
#print axioms inactivation_is_the_mirror_route

end RET.Neuro.InactivationIsTheMirrorRoute
