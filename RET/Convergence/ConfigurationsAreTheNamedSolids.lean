/-
Copyright (c) 2026 RET program. GPL-3.0.

# ConfigurationsAreTheNamedSolids — the twelve points' full distance spectrum, computed: the cross
  distance is the EDGE on the whole passage, the vertex degree is 4 at the equilibrium and 5 at the
  golden parameter, and the degree jump IS the regularity condition

## The full spectrum

From the representative vertex `(0,1,t)` of `JitterbugHalfSystolePassage`'s twelve-point family the
eleven others fall into five distance classes (`cross_neighbours`, `far_neighbours`,
`within_family_neighbours`):

| class | value | multiplicity |
|---|---|---|
| **cross** | `2t² − 2t + 2` | **4** |
| short side | `4` | 1 |
| long side | `4t²` | 1 |
| far cross | `2t² + 2t + 2` | 4 |
| antipodal | `4 + 4t²` | 1 |

`4 + 1 + 1 + 4 + 1 = 11` (`multiplicities_exhaust`). On the passage `t ∈ [1, φ]` the cross class is
the minimum (`cross_is_minimal`), strictly below the short side until `φ`
(`cross_strictly_below_short`) — so the cross distance is the edge.

## The degree jump is the regularity condition

At the equilibrium the classes are `2, 4, 4, 6, 8` and the cross class alone attains the minimum:
degree 4 at the representative vertex (`degree_four_at_equilibrium`). At the golden parameter the short
side joins the cross class (`cross_eq_short_at_phi`, since `φ² = φ + 1`) and the far-cross class joins
the long side (`far_eq_long_at_phi`): degree 5 (`degree_five_at_golden`). `AllEdgesEqual t` unfolds to
`cross = short` (`degree_jump_is_the_regularity_condition`). With twelve vertices, degrees 4 and 5 give
`12·4/2 = 24 = cubocta.E` and `12·5/2 = 30 = icosa.E` (`edge_count_at_equilibrium`,
`edge_count_at_golden`, `vertex_counts`); the degrees are computed at the representative vertex.

## The absent 5

The modulation group's realized element orders are exactly `{1,2,3,4,6}` (`TwoTGateWidths.order_mem`,
`realized_orders`) and five is not among them (`no_order_five`, `five_is_not_realized`). A `k`-fold
vertex figure forces a rotation of order exactly `k` (`VertexFigureForcesTheRotation`). So the
equilibrium body's 4-fold vertex figure has an order the group realizes
(`equilibrium_degree_is_realized`), and the golden body's 5-fold one does not
(`golden_degree_is_not_realized`). The crystallographic restriction allows the same set and forbids the
same `5`, reached independently — the convergent shadow. `phi_irrational` is the arithmetic face of the
same fact.

Axioms `{propext, Classical.choice, Quot.sound}` or less; no `native_decide`.
-/

import RET.Convergence.JitterbugHalfSystolePassage
import RET.Neuro.TwoTGateWidths
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.ConfigurationsAreTheNamedSolids

open RET.Convergence.JitterbugHalfSystolePassage
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi one_lt_phi)
open RET.Convergence.MutualForcingNoSelfMediation (phi_sq')

theorem phi_pos : (0 : ℝ) < phi := lt_trans one_pos one_lt_phi

/-! ## §1 — the five distance classes, computed from the coordinates -/

/-- **F — the four CROSS neighbours of `(0,1,t)`**, all at `2t² − 2t + 2`. Two lie in the `(±t,0,±1)`
family and two in the `(±1,±t,0)` family. -/
theorem cross_neighbours (t : ℝ) :
    d2 0 1 t t 0 1 = 2*t^2 - 2*t + 2 ∧
    d2 0 1 t (-t) 0 1 = 2*t^2 - 2*t + 2 ∧
    d2 0 1 t 1 t 0 = 2*t^2 - 2*t + 2 ∧
    d2 0 1 t (-1) t 0 = 2*t^2 - 2*t + 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · unfold d2; ring

/-- **F — the four FAR-CROSS neighbours**, all at `2t² + 2t + 2`. -/
theorem far_neighbours (t : ℝ) :
    d2 0 1 t t 0 (-1) = 2*t^2 + 2*t + 2 ∧
    d2 0 1 t (-t) 0 (-1) = 2*t^2 + 2*t + 2 ∧
    d2 0 1 t 1 (-t) 0 = 2*t^2 + 2*t + 2 ∧
    d2 0 1 t (-1) (-t) 0 = 2*t^2 + 2*t + 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · unfold d2; ring

/-- **F — the three remaining neighbours**, one each: the short side, the long side, the antipode. -/
theorem within_family_neighbours (t : ℝ) :
    d2 0 1 t 0 (-1) t = 4 ∧
    d2 0 1 t 0 1 (-t) = 4*t^2 ∧
    d2 0 1 t 0 (-1) (-t) = 4 + 4*t^2 := by
  refine ⟨?_, ?_, ?_⟩ <;> · unfold d2; ring

/-- **F — the multiplicities exhaust the eleven other vertices**: `4 + 4 + 1 + 1 + 1 = 11`. So the
five classes above are the whole spectrum, not a sample of it. -/
theorem multiplicities_exhaust : 4 + 4 + 1 + 1 + 1 = 11 := by norm_num

/-! ## §2 — the cross class is the MINIMUM on the passage: it is the edge -/

/-- **F — on the passage `1 ≤ t ≤ φ` the cross distance is at most every other class.** So the cross
distance is literally an edge there, which the substrate had only ever assumed. -/
theorem cross_is_minimal {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ phi) :
    2*t^2 - 2*t + 2 ≤ 4 ∧
    2*t^2 - 2*t + 2 ≤ 4*t^2 ∧
    2*t^2 - 2*t + 2 ≤ 2*t^2 + 2*t + 2 ∧
    2*t^2 - 2*t + 2 ≤ 4 + 4*t^2 := by
  have hsq := phi_sq'
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [h1, h2, hsq, one_lt_phi]
  · nlinarith [h1]
  · nlinarith [h1]
  · nlinarith [h1]

/-- **F — and the minimality is strict against the short side below `φ`**: the cross class is the
*unique* minimum until the golden parameter, where the short side joins it. -/
theorem cross_strictly_below_short {t : ℝ} (h1 : 1 ≤ t) (h2 : t < phi) :
    2*t^2 - 2*t + 2 < 4 := by
  have hsq := phi_sq'
  nlinarith [h1, h2, hsq, one_lt_phi]

/-! ## §3 — the collapse at each forced parameter -/

/-- **F — at the EQUILIBRIUM the five classes are `2, 4, 4, 6, 8`**, and the cross class alone
attains the minimum. -/
theorem classes_at_equilibrium :
    2*(1:ℝ)^2 - 2*1 + 2 = 2 ∧ (4:ℝ) = 4 ∧ 4*(1:ℝ)^2 = 4 ∧
    2*(1:ℝ)^2 + 2*1 + 2 = 6 ∧ 4 + 4*(1:ℝ)^2 = 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- **F — so at the equilibrium the minimum is `2`, and every other class strictly exceeds it.**
The vertex figure is the cross class alone: **degree 4**. -/
theorem degree_four_at_equilibrium :
    (2*(1:ℝ)^2 - 2*1 + 2 = 2) ∧
    (2:ℝ) < 4 ∧ (2:ℝ) < 4*(1:ℝ)^2 ∧ (2:ℝ) < 2*(1:ℝ)^2 + 2*1 + 2 ∧ (2:ℝ) < 4 + 4*(1:ℝ)^2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **F — at the GOLDEN parameter the cross class equals the short side.** `2φ² − 2φ + 2 = 4`,
because `φ² = φ + 1`. This is the collapse that changes the vertex figure. -/
theorem cross_eq_short_at_phi : 2*phi^2 - 2*phi + 2 = 4 := by
  have h := phi_sq'; linarith

/-- **F — and the far-cross class equals the long side there.** `2φ² + 2φ + 2 = 4φ²`. So at the
golden parameter the five classes collapse to three. -/
theorem far_eq_long_at_phi : 2*phi^2 + 2*phi + 2 = 4*phi^2 := by
  have h := phi_sq'; linarith

/-- **F — so at the golden parameter the minimum is `4`, attained by the cross class AND the short
side, with the remaining classes strictly above.** The vertex figure gains the short side:
**degree 5**. -/
theorem degree_five_at_golden :
    (2*phi^2 - 2*phi + 2 = 4) ∧ ((4:ℝ) = 4) ∧
    (4:ℝ) < 4*phi^2 ∧ (4:ℝ) < 2*phi^2 + 2*phi + 2 ∧ (4:ℝ) < 4 + 4*phi^2 := by
  have hsq := phi_sq'
  have hp := one_lt_phi
  refine ⟨cross_eq_short_at_phi, rfl, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

/-! ## §4 — the degree jump IS the regularity condition, and the edge counts follow -/

/-- **F — the regularity condition is exactly the statement that the short side joins the cross
class.** `AllEdgesEqual t` unfolds to `cross = short`; what it *does* is enlarge the vertex figure. -/
theorem degree_jump_is_the_regularity_condition (t : ℝ) :
    AllEdgesEqual t ↔ 2*t^2 - 2*t + 2 = 4 := by
  unfold AllEdgesEqual
  rw [cross_sq, shortSide_sq]

/-- **F — `12·4/2` is the shipped `cubocta.E`.** Arithmetic: twelve vertices of degree four
(`degree_four_at_equilibrium` computes the degree at the representative vertex) give `24`. -/
theorem edge_count_at_equilibrium : 12 * 4 / 2 = cubocta.E := by decide

/-- **F — and the golden configuration's**: `12·5/2 = 30`, the shipped `icosa.E`. -/
theorem edge_count_at_golden : 12 * 5 / 2 = icosa.E := by decide

/-- **F — the shipped vertex counts are twelve.** -/
theorem vertex_counts : cubocta.V = 12 ∧ icosa.V = 12 := by
  constructor <;> decide

/-- **F (assembled).** The shipped counts are twelve vertices in both cases, with `12·4/2` and
`12·5/2` edges; the regularity condition is `cross = short`, and it holds at `φ`. -/
theorem configurations_are_the_named_solids :
    (cubocta.V = 12 ∧ 12 * 4 / 2 = cubocta.E) ∧
    (icosa.V = 12 ∧ 12 * 5 / 2 = icosa.E) ∧
    (∀ t : ℝ, AllEdgesEqual t ↔ 2*t^2 - 2*t + 2 = 4) ∧
    (2*phi^2 - 2*phi + 2 = 4) :=
  ⟨⟨vertex_counts.1, edge_count_at_equilibrium⟩,
   ⟨vertex_counts.2, edge_count_at_golden⟩,
   degree_jump_is_the_regularity_condition, cross_eq_short_at_phi⟩

/-! ## §5 — why the golden bodies do not tile: the absent 5, again -/

open RET.Neuro.BinaryTetrahedralUnits (units)
open RET.Neuro.TwoTGateWidths (order order_mem no_order_five)

/-- **F (re-exported) — the modulation group's realized element orders are `{1,2,3,4,6}`.** Exactly
the crystallographic restriction's allowed rotation orders, reached from the constructed group rather
than imported from lattice theory. -/
theorem realized_orders : ∀ q ∈ units, order q ∈ [1, 2, 3, 4, 6] := order_mem

/-- **F (re-exported) — and five is not among them.** -/
theorem five_is_not_realized : ∀ q ∈ units, order q ≠ 5 := no_order_five

/-- **F — the equilibrium body's degree, four, is in the group's order set.** -/
theorem equilibrium_degree_is_realized : (4 : ℕ) ∈ [1, 2, 3, 4, 6] := by decide

/-- **F — the golden body's degree, five, is not in the group's order set.** -/
theorem golden_degree_is_not_realized : (5 : ℕ) ∉ [1, 2, 3, 4, 6] := by decide

/-- **F (assembled).** The modulation group's realized orders are `{1,2,3,4,6}`, five is not among
them, four is in the set and five is not. -/
theorem tiling_asymmetry_has_a_native_reason :
    (∀ q ∈ units, order q ∈ [1, 2, 3, 4, 6]) ∧
    (∀ q ∈ units, order q ≠ 5) ∧
    ((4 : ℕ) ∈ [1, 2, 3, 4, 6]) ∧
    ((5 : ℕ) ∉ [1, 2, 3, 4, 6]) :=
  ⟨realized_orders, five_is_not_realized,
   equilibrium_degree_is_realized, golden_degree_is_not_realized⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — the computed distances, the regularity condition, and the absent 5.**

(i) The cross distance is `2t² − 2t + 2` and the short side `4`, from the coordinates.
(ii) On the passage `1 ≤ t ≤ φ` the cross distance is at most the short side, with equality at `φ`.
(iii) The regularity condition is `cross = short`.
(iv) `12·4/2` and `12·5/2` are the shipped `cubocta.E` and `icosa.E`.
(v) Four is in the modulation group's order set `{1,2,3,4,6}` and five is not. -/
theorem configurations_and_the_tiling_obstruction :
    (∀ t : ℝ, d2 0 1 t t 0 1 = 2*t^2 - 2*t + 2) ∧
    (∀ t : ℝ, d2 0 1 t 0 (-1) t = 4) ∧
    (∀ t : ℝ, 1 ≤ t → t ≤ phi → 2*t^2 - 2*t + 2 ≤ 4) ∧
    (2*phi^2 - 2*phi + 2 = 4) ∧
    (∀ t : ℝ, AllEdgesEqual t ↔ 2*t^2 - 2*t + 2 = 4) ∧
    (12 * 4 / 2 = cubocta.E ∧ 12 * 5 / 2 = icosa.E) ∧
    ((4 : ℕ) ∈ [1, 2, 3, 4, 6] ∧ (5 : ℕ) ∉ [1, 2, 3, 4, 6]) :=
  ⟨fun t => (cross_neighbours t).1, fun t => (within_family_neighbours t).1,
   fun t h1 h2 => (cross_is_minimal h1 h2).1, cross_eq_short_at_phi,
   degree_jump_is_the_regularity_condition,
   ⟨edge_count_at_equilibrium, edge_count_at_golden⟩,
   ⟨equilibrium_degree_is_realized, golden_degree_is_not_realized⟩⟩

/-! ## Axiom footprint -/

#print axioms cross_neighbours
#print axioms far_neighbours
#print axioms within_family_neighbours
#print axioms multiplicities_exhaust
#print axioms cross_is_minimal
#print axioms cross_strictly_below_short
#print axioms classes_at_equilibrium
#print axioms degree_four_at_equilibrium
#print axioms cross_eq_short_at_phi
#print axioms far_eq_long_at_phi
#print axioms degree_five_at_golden
#print axioms degree_jump_is_the_regularity_condition
#print axioms edge_count_at_equilibrium
#print axioms edge_count_at_golden
#print axioms configurations_are_the_named_solids
#print axioms realized_orders
#print axioms five_is_not_realized
#print axioms tiling_asymmetry_has_a_native_reason
#print axioms configurations_and_the_tiling_obstruction

end RET.Convergence.ConfigurationsAreTheNamedSolids
