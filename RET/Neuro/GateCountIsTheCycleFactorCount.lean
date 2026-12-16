/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.GateCountIsTheCycleFactorCount — an axis carries as many independent gates as its
  cycle length has prime factors, so the four-fold axes carry one and the six-fold axes two;
  and the centre, belonging to every axis and to none, is the ungated one

`AxisGateGroupIsCyclic` makes each axis a cyclic group — `ℤ/4` on the three coordinate axes,
`ℤ/6` on the four body-diagonal ones. This module reads off what that costs in gates.

**A gate is an independent binary/cyclic factor of the axis's cycle.** `ℤ/6` is `ℤ/2 × ℤ/3` and
the splitting is *unique*: every element of a body-diagonal gate group is a central sign times an
element of order dividing 3, in exactly one way (`diag_factors_sign_times_trinary`,
`diag_factorization_unique`). So a body-diagonal axis carries two independent gates — the
trinary factor, whose route closes without ever meeting the mirror, and the ℤ/2 factor, which
is Move 5's orientation binary and is exactly what decides whether the third step closes or
lands on the mirror (`AxisGateGroupIsCyclic.cube_of_order_three` vs `cube_of_order_six`).

`ℤ/4` admits no such splitting (`coord_does_not_factor`): 4 is a prime power, its only
non-trivial subgroup is the centre itself, and the centre is the mirror. A coordinate axis
therefore carries **one** gate. The count is the number of distinct primes dividing the cycle
length (`gateCount_coord`, `gateCount_diag`) — 4 = 2² gives one, 6 = 2·3 gives two — and it is
forced by `2T`'s order structure, not chosen.

**The centre is the ungated element.** It belongs to every axis's group and to no axis of its
own (`central_iff_in_every_gateGroup`), and it is the *only* self-inverse content
(`undirected_iff_central`): every non-central unit is distinct from its inverse, so it carries a
direction — an opening step and a closing step — while `±1` carry none. There is exactly one
such pair, and the mirror's step width is `1/2`.

## What is proved (0-sorry, no `native_decide`)

`diag_factors_sign_times_trinary`, `diag_factorization_unique`, `coord_does_not_factor`,
`gateCount_coord`, `gateCount_diag`, `cycle_lengths`, `central_iff_in_every_gateGroup`,
`undirected_iff_central`, `centre_pair_card`, `axis_step_widths`, `closure_counts`,
`no_five_step_gate`, `no_seven_step_gate`.

No domain reading is asserted in any theorem; every statement is about `2T` and its axes.
-/

import RET.Neuro.AxisGateGroupIsCyclic
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.GateCountIsTheCycleFactorCount

open RET.Neuro.BinaryTetrahedralUnits
open RET.Neuro.TwoTAxisCount (canonAxis imZero axial axes coordAxes)
open RET.Neuro.TwoTGateWidths (order reR gate_width_cos)
open RET.Neuro.AxisGateGroupIsCyclic
  (npow powers gateGroup diagAxes gateGroup_card_coord gateGroup_card_diag)

/-! ## §1 — the cycle length of an axis -/

/-- The **cycle length** of an axis: the size of its gate group, which by
`AxisGateGroupIsCyclic.coord_gate_is_Z4` / `diag_gate_is_Z6` is the order of a generator. -/
def cycleLength (v : ℤ × ℤ × ℤ) : ℕ := (gateGroup v).length

/-- **REAL — the cycle lengths are 4 on the coordinate axes and 6 on the body-diagonal ones.** -/
theorem cycle_lengths :
    (∀ v ∈ coordAxes, cycleLength v = 4) ∧ (∀ v ∈ diagAxes, cycleLength v = 6) :=
  ⟨gateGroup_card_coord, gateGroup_card_diag⟩

/-! ## §2 — the factorization: `ℤ/6` splits, `ℤ/4` does not -/

/-- The **trinary part** of an axis: its elements of order dividing 3 — the route that closes
without meeting the mirror. -/
def IsTrinaryPart (t : HQ) : Prop := order t = 1 ∨ order t = 3

instance (t : HQ) : Decidable (IsTrinaryPart t) := by unfold IsTrinaryPart; infer_instance

/-- **REAL — every element of a body-diagonal gate group is a central sign times a trinary
part.** This is the `ℤ/6 = ℤ/2 × ℤ/3` splitting, exhibited elementwise. -/
theorem diag_factors_sign_times_trinary :
    ∀ v ∈ diagAxes, ∀ x ∈ gateGroup v,
      ∃ e ∈ [one, negOne], ∃ t ∈ gateGroup v, IsTrinaryPart t ∧ x = mul e t := by decide

/-- **REAL — and the splitting is unique.** The sign and the trinary part are each determined
by the element, so the two factors are genuinely independent coordinates on the axis: two
gates, not one gate described twice. -/
theorem diag_factorization_unique :
    ∀ v ∈ diagAxes, ∀ e₁ ∈ [one, negOne], ∀ t₁ ∈ gateGroup v,
      ∀ e₂ ∈ [one, negOne], ∀ t₂ ∈ gateGroup v,
      IsTrinaryPart t₁ → IsTrinaryPart t₂ → mul e₁ t₁ = mul e₂ t₂ → e₁ = e₂ ∧ t₁ = t₂ := by
  decide

/-- **REAL — a coordinate gate group admits no such splitting.** Some element of a coordinate
axis is not a central sign times a trinary part: `ℤ/4` is a prime power, its only non-trivial
subgroup is the centre, and the centre is the mirror. One gate, not two. -/
theorem coord_does_not_factor :
    ∀ v ∈ coordAxes, ∃ x ∈ gateGroup v,
      ¬ ∃ e ∈ [one, negOne], ∃ t ∈ gateGroup v, IsTrinaryPart t ∧ x = mul e t := by decide

/-- **REAL — on a body-diagonal axis the sign factor decides the third step.** The trinary part
closes at three (`cube_of_order_three`); multiplying by the mirror sign sends the third step to
the mirror instead. So the second gate is not an extra particle: it is the orientation
character, `Move 5`'s binary, applied to the same three-fold route. -/
theorem sign_factor_decides_third_step :
    ∀ v ∈ diagAxes, ∀ t ∈ gateGroup v, IsTrinaryPart t →
      npow 3 t = one ∧ npow 3 (mul negOne t) = negOne := by decide

/-! ## §3 — the gate count is the number of distinct prime factors -/

/-- The prime divisors of `n`, by trial division. Written out rather than taken from
`Nat.primeFactors` so that it reduces in the kernel and the counts below are `decide`d rather
than rewritten through a simp set. -/
def primeDivisors (n : ℕ) : List ℕ :=
  (List.range (n + 1)).filter (fun p =>
    decide (2 ≤ p) && decide (n % p = 0) &&
      ((List.range p).all (fun d => decide (d < 2) || decide (p % d ≠ 0))))

/-- **REAL — the function is the intended one on the two values that occur.** -/
theorem primeDivisors_values : primeDivisors 4 = [2] ∧ primeDivisors 6 = [2, 3] := by decide

/-- The **gate count** of an axis: the number of distinct primes dividing its cycle length —
equivalently the number of independent cyclic factors, by the splitting of §2. -/
def gateCount (v : ℤ × ℤ × ℤ) : ℕ := (primeDivisors (cycleLength v)).length

theorem primeFactors_four : (primeDivisors 4).length = 1 := by decide

theorem primeFactors_six : (primeDivisors 6).length = 2 := by decide

/-- **REAL — a coordinate axis carries exactly one gate.** `4 = 2²`: one prime. -/
theorem gateCount_coord : ∀ v ∈ coordAxes, gateCount v = 1 := by
  intro v hv
  unfold gateCount
  rw [cycle_lengths.1 v hv]
  exact primeFactors_four

/-- **REAL — a body-diagonal axis carries exactly two.** `6 = 2·3`: two primes. -/
theorem gateCount_diag : ∀ v ∈ diagAxes, gateCount v = 2 := by
  intro v hv
  unfold gateCount
  rw [cycle_lengths.2 v hv]
  exact primeFactors_six

/-! ## §4 — the centre: on every axis, of no axis, and undirected -/

/-- **REAL — the units lying in every axis's gate group are exactly the centre.** The centre is
not one axis among the seven; it is what every axis shares. -/
theorem central_iff_in_every_gateGroup :
    ∀ z ∈ units, ((∀ v ∈ axes, z ∈ gateGroup v) ↔ (z = one ∨ z = negOne)) := by decide

/-- **REAL — a unit is its own inverse exactly when it is central.** Every non-central
modulation is distinct from its inverse, hence carries a direction — an opening step and a
closing step, the forward/backward pair of `SignedStepFromOrder`. The centre carries none: it
is the one content with no gating direction at all. -/
theorem undirected_iff_central : ∀ x ∈ units, (conj x = x ↔ (x = one ∨ x = negOne)) := by decide

/-- **REAL — there is exactly one undirected pair.** -/
theorem centre_pair_card : (units.filter (fun x => decide (conj x = x))).length = 2 := by decide

/-- **REAL — the centre carries no axis.** Restated from `TwoTAxisCount.central_no_axis` in the
gate-group vocabulary: the ungated content is precisely the axis-free content. -/
theorem centre_is_axis_free : ∀ x ∈ units, (x ∉ axial ↔ (x = one ∨ x = negOne)) := by decide

/-! ## §5 — the step widths and the closure counts -/

/-- **REAL — the step width of an order-`n` element is `1/n`**, re-exported from
`TwoTGateWidths.gate_width_cos` so the widths attach to the axis families: `1/4` on a
coordinate axis, `1/6` on a body-diagonal one's full cycle, `1/3` on its mirror-free route, and
`1/2` at the ungated centre. -/
theorem axis_step_widths :
    ∀ q ∈ units, Real.cos (2 * Real.pi * (1 / (order q : ℝ))) = reR q := gate_width_cos

/-- **REAL — the closure counts realised are exactly `{1,2,3,4,6}`.** -/
theorem closure_counts : ∀ q ∈ units, order q ∈ [1, 2, 3, 4, 6] :=
  RET.Neuro.TwoTGateWidths.order_mem

/-- **REAL — no gate closes in five steps.** -/
theorem no_five_step_gate : ∀ q ∈ units, order q ≠ 5 := RET.Neuro.TwoTGateWidths.no_order_five

/-- **REAL — and none in seven.** The two absences are the crystallographic restriction, and
they are what makes the gate-count statement falsifiable rather than accommodating. -/
theorem no_seven_step_gate : ∀ q ∈ units, order q ≠ 7 := RET.Neuro.TwoTGateWidths.no_order_seven

/-! ## §6 — capstone -/

/-- **REAL (assembled) — the gate count is the cycle's prime-factor count, and the centre is
ungated.**

(i) Cycle lengths: 4 on the three coordinate axes, 6 on the four body-diagonal ones.
(ii) `ℤ/6` splits uniquely as a central sign times a trinary part, and the sign factor is
exactly what decides whether the third step closes or lands on the mirror; `ℤ/4` admits no such
splitting.
(iii) Hence one gate per coordinate axis and two per body-diagonal axis — the number of
distinct primes dividing the cycle length.
(iv) The centre lies in every axis's group, is the only self-inverse content, and is therefore
the one content with no gating direction; there is exactly one such pair.
(v) Step widths are the unit fractions `1/n`, with no `n = 5` and no `n = 7`. -/
theorem gate_count_is_the_cycle_factor_count :
    (∀ v ∈ coordAxes, cycleLength v = 4) ∧
    (∀ v ∈ diagAxes, cycleLength v = 6) ∧
    (∀ v ∈ diagAxes, ∀ x ∈ gateGroup v,
      ∃ e ∈ [one, negOne], ∃ t ∈ gateGroup v, IsTrinaryPart t ∧ x = mul e t) ∧
    (∀ v ∈ coordAxes, ∃ x ∈ gateGroup v,
      ¬ ∃ e ∈ [one, negOne], ∃ t ∈ gateGroup v, IsTrinaryPart t ∧ x = mul e t) ∧
    (∀ v ∈ coordAxes, gateCount v = 1) ∧
    (∀ v ∈ diagAxes, gateCount v = 2) ∧
    (∀ x ∈ units, (conj x = x ↔ (x = one ∨ x = negOne))) ∧
    (∀ q ∈ units, order q ≠ 5 ∧ order q ≠ 7) :=
  ⟨cycle_lengths.1, cycle_lengths.2, diag_factors_sign_times_trinary, coord_does_not_factor,
   gateCount_coord, gateCount_diag, undirected_iff_central,
   fun q hq => ⟨no_five_step_gate q hq, no_seven_step_gate q hq⟩⟩

/-! ## Axiom footprint -/

#print axioms cycle_lengths
#print axioms diag_factors_sign_times_trinary
#print axioms diag_factorization_unique
#print axioms coord_does_not_factor
#print axioms sign_factor_decides_third_step
#print axioms gateCount_coord
#print axioms gateCount_diag
#print axioms central_iff_in_every_gateGroup
#print axioms undirected_iff_central
#print axioms centre_pair_card
#print axioms centre_is_axis_free
#print axioms axis_step_widths
#print axioms no_five_step_gate
#print axioms no_seven_step_gate
#print axioms gate_count_is_the_cycle_factor_count

end RET.Neuro.GateCountIsTheCycleFactorCount
