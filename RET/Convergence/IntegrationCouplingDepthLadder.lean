/-
Copyright (c) 2026 RET program. GPL-3.0.

# IntegrationCouplingDepthLadder

The Cayley–Dickson depth ladder ℝ→ℂ→ℍ→𝕆 (`CayleyDicksonCascadeCap`, dims 1,2,4,8), and where on
it the associator first fails to vanish.

  · **Depth 2 (ℂ→ℍ): non-commutativity appears** (`noncommutativity_at_depth_two`,
    `e1·e2 ≠ e2·e1`).

  · **The floor, for every pair** (`gluing_floor_holds_for_every_pair`, from
    `TheGluingFloorHoldsForEveryPair`): for all octonions `x, y` the associator vanishes on every
    triple drawn from `{x, y}`. `gluing_floor_associates` is its instance at `e₁, e₂`.

  · **Depth 3 (ℍ→𝕆): the break** (`generation_at_depth_three`): `associator e₁ e₂ eL ≠ 0`.

  · **The cap is the break, doubled** (`the_cap_is_the_break_doubled`, from
    `CayleyDicksonZeroDivisorCap`): the octonions are left alternative and have no zero divisors for
    all elements; sedenion left alternativity would make every octonion associator vanish, so the
    sedenions are not left alternative; and the sedenions have a zero divisor. The enumeration's
    stop `step_structure_capped` (`cayleyDouble = none` at the octonions) is the index of that fact.

`integration_generation_routed_to_depth_three` assembles the floor, depth 2, depth 3 and the cap.
-/

import RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
import RET.Foundations.GroundedRoutes.Correspondences.CayleyDicksonCascadeCap
import RET.Convergence.CayleyDicksonZeroDivisorCap

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.IntegrationCouplingDepthLadder

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Foundations.GroundedRoutes.Correspondences.CayleyDicksonCascadeCap

/-! ## §1 — Depth 2: non-commutativity -/

/-- **F.** Non-commutativity first appears at depth 2 (ℂ→ℍ): the two embedded quaternion
imaginaries do not commute. -/
theorem noncommutativity_at_depth_two : e1 * e2 ≠ e2 * e1 := by decide

/-! ## §2 — The gluing floor, for every pair, and the depth-3 break -/

/-- **F (re-exported) — the gluing floor holds for every pair.** For all octonions `x, y`, the
associator vanishes on every triple drawn from `{x, y}`. -/
theorem gluing_floor_holds_for_every_pair :
    ∀ x y : OO, ∀ a ∈ ({x, y} : Set OO), ∀ b ∈ ({x, y} : Set OO), ∀ c ∈ ({x, y} : Set OO),
      associator a b c = 0 :=
  RET.Convergence.TheGluingFloorHoldsForEveryPair.associator_vanishes_on_any_two

/-- **F — the floor at `e₁, e₂`**: `(e₁e₂)e₁ = e₁(e₂e₁)`, the flexible law at that pair. -/
theorem gluing_floor_associates : (e1 * e2) * e1 = e1 * (e2 * e1) :=
  RET.Convergence.TheGluingFloorHoldsForEveryPair.flexible e1 e2

/-- **F (re-exported) — the break**: at depth 3 the associator is nonzero. -/
theorem generation_at_depth_three : associator e1 e2 eL ≠ 0 :=
  associator_e1_e2_eL_ne_zero

/-! ## §3 — The cap is the break, doubled -/

/-- **F (re-exported) — the cap, on the doubling.** The octonions are left alternative and have no
zero divisors; the associator `e₁ e₂ eL` is nonzero; sedenion left alternativity would make every
octonion associator vanish, so the sedenions are not left alternative; and the sedenions have a zero
divisor. -/
theorem the_cap_is_the_break_doubled :
    (∀ x y : OO, (x * x) * y = x * (x * y)) ∧
    (∀ x y : OO, x * y = 0 → x = 0 ∨ y = 0) ∧
    (associator e1 e2 eL ≠ 0) ∧
    ((∀ x y : RET.Convergence.CayleyDicksonZeroDivisorCap.SS, (x * x) * y = x * (x * y)) →
      ∀ p q r : OO, associator p q r = 0) ∧
    (¬ ∀ x y : RET.Convergence.CayleyDicksonZeroDivisorCap.SS, (x * x) * y = x * (x * y)) ∧
    (∃ x y : RET.Convergence.CayleyDicksonZeroDivisorCap.SS, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) :=
  RET.Convergence.CayleyDicksonZeroDivisorCap.cascade_caps_at_octonion

/-- **F — the enumeration's stop.** `cayleyDouble` returns `none` at the octonions; the fact it
indexes is `the_cap_is_the_break_doubled`. -/
theorem step_structure_capped :
    NormedDivisionAlgebra.octonions.cayleyDouble = none :=
  cascade_caps_at_octonions

/-- **F.** The step sequence: dims 1, 2, 4, 8. -/
theorem step_sequence_forced :
    NormedDivisionAlgebra.reals.dim = 1 ∧
    NormedDivisionAlgebra.complex.dim = 2 ∧
    NormedDivisionAlgebra.quaternions.dim = 4 ∧
    NormedDivisionAlgebra.octonions.dim = 8 :=
  dim_sequence

/-! ## §4 — The routing, assembled -/

/-- **F — the routing (assembled).**
  (a) the gluing floor holds for every pair of octonions;
  (b) non-commutativity appears at depth 2;
  (c) the associator is nonzero at depth 3;
  (d) the next doubling is not left alternative and has a zero divisor — the break, doubled. -/
theorem integration_generation_routed_to_depth_three :
    (∀ x y : OO, ∀ a ∈ ({x, y} : Set OO), ∀ b ∈ ({x, y} : Set OO), ∀ c ∈ ({x, y} : Set OO),
      associator a b c = 0) ∧
    (e1 * e2 ≠ e2 * e1) ∧
    (associator e1 e2 eL ≠ 0) ∧
    ((¬ ∀ x y : RET.Convergence.CayleyDicksonZeroDivisorCap.SS, (x * x) * y = x * (x * y)) ∧
      ∃ x y : RET.Convergence.CayleyDicksonZeroDivisorCap.SS, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) :=
  ⟨gluing_floor_holds_for_every_pair, noncommutativity_at_depth_two, generation_at_depth_three,
    ⟨the_cap_is_the_break_doubled.2.2.2.2.1, the_cap_is_the_break_doubled.2.2.2.2.2⟩⟩

#print axioms gluing_floor_holds_for_every_pair
#print axioms gluing_floor_associates
#print axioms the_cap_is_the_break_doubled
#print axioms integration_generation_routed_to_depth_three

end RET.Convergence.IntegrationCouplingDepthLadder
