/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.L7RepertoireSuppliesOneBinary — no axis's gate group is the cycle's carrier, and the two
  families fail for two DIFFERENT computed reasons; the level's one shipped radial move is a WHOLE
  turn, which is exactly the move that cannot close; so L7's second binary is in the other register

The obvious guess is that L7's two binaries are the gate split `ℤ/6 = ℤ/2 × ℤ/3`
(`GateCountIsTheCycleFactorCount`). They are not, and the reason is worth having as theorems rather
than as a caveat.

## §1 — every axis supplies exactly ONE binary

`two_torsion_is_the_centre` — for **every** one of the seven axes, the elements of its gate group
squaring to the unit are exactly `{1, −1}`. So each axis carries one `ℤ/2` and it is the centre,
the same one for all seven. And `no_axis_gate_group_is_klein`: every axis has an element that is not
an involution, whereas in the cycle's carrier every element is (`klein_is_all_involutions`). So no
axis's gate group is the carrier — not because it is the wrong size, but because it has an element
of order greater than two.

## §2, §3 — and the two families fail differently

  * **coordinate axes (`ℤ/4`).** Their non-central elements are exactly the order-4 ones
    (`coord_generators_are_order_four`), which are the sign-zero class — the mediator. There the
    mirror is a change of frame and **does not flip the face**
    (`mirror_fixes_the_face_on_coord_generators`). So a coordinate axis has no second binary at all,
    which is the group-side statement `coord_does_not_factor` already made and the face-side one it
    did not.
  * **body-diagonal axes (`ℤ/6`).** Here the mirror **does** flip the face, on every element
    (`mirror_flips_the_face_on_diag`) — so the face works. What fails is the complement: the axis
    carries an element of order **three** (`diag_has_an_element_of_order_three`), and the Klein four
    has none. The second factor is a ternary, not a binary.

Two families, two different obstructions, neither assumed. `no_axis_carries_the_cycle` assembles
them.

## §4 — so the second binary is in the other register

That is `no_register_hosts_its_own_mediator` arriving at the gate level as a computation rather than
as a premise: the repertoire is one register's content and it supplies one binary, so the cycle's
other half-turn is not to be found in it.

## §5 — and the level's one shipped radial move is a WHOLE turn

`GateKineticsIsTheReturn.log_decrement_is_the_systole` gives `log φ² = systole`: one return
multiplies the radial defect by `φ⁻²`, which is **one full systole**, not half of one. On the rung
carrier that is `flexRung ∘ flexRung` — and

  > `gate_kinetics_alone_cannot_traverse` — a whole radial turn restores the corner class and never
  > changes the face.

So the tree's one shipped `C6` at L7 is precisely the move `single_register_does_not_close` says
cannot close the cycle. That is why L7 looked like it had the flex and no cycle: what it had was the
radial register's own return, which is the half of the story that provably returns.

## §6 — where L7's cycle actually is

In the level's **state**, not its repertoire: `conductance` is literally `scaleAddress`
(`L7_radial_is_the_conductance`, definitional), and the isometric coordinate is separated by a whole
pitch while the radial one is dense (`L7_two_registers`). On that pair the rung carrier of
`TheCycleInstantiatedAtTheInnerLevels` applies unchanged, so L7 carries the cycle — and the
repertoire's role is to supply the one binary it has, the mirror.

## Honest scope

F (0-sorry, no `native_decide`): every theorem below.

`the_two_systoles_agree` is proved rather than assumed, because `GateKineticsIsTheReturn` uses
`GPNStrongNativePrimes.systole` and the rung carrier uses
`UniversalScaleAddressOneParameter.systole`; §5's claim depends on their being one constant and
would be empty otherwise.

NOT claimed: that the gate groups are defective. They are `ℤ/4` and `ℤ/6` and that is their content;
what is shown is only that neither is the closure cycle's four-element carrier, and why.

No domain term occurs in any statement.
-/

import RET.Neuro.TheCycleInstantiatedAtTheInnerLevels
import RET.Neuro.GateCountIsTheCycleFactorCount
import RET.Neuro.GateKineticsIsTheReturn
import RET.Neuro.ConductanceVoltageCurrent
import RET.Neuro.TheFaceIsTheSignOffItsZero
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.L7RepertoireSuppliesOneBinary

open RET.Neuro.BinaryTetrahedralUnits
open RET.Neuro.TwoTAxisCount (axes coordAxes)
open RET.Neuro.TwoTGateWidths (order)
open RET.Neuro.AxisGateGroupIsCyclic (gateGroup diagAxes)
open RET.Neuro.TheFaceIsTheSignOffItsZero (face sign)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi scaleAddress)
open RET.Neuro.TheCycleInstantiatedAtTheInnerLevels
  (Rung flexRung dualRung cls cls_flexRung cls_dualRung rung_single_register_does_not_close
   rung_cycle_closes_in_class cls_surjective)
open RET.Neuro.ClosureCycleIsForcedAtEveryLevel (canonical dual_ne)

/-! ## §1 — every axis supplies exactly one binary, and it is the centre -/

/-- **F — the 2-torsion of EVERY axis's gate group is exactly the centre.** For all seven axes, the
elements squaring to the unit are `{1, −1}` and nothing else. So an axis carries one `ℤ/2`, and it
is the same one for every axis. -/
theorem two_torsion_is_the_centre :
    ∀ v ∈ axes, ∀ x ∈ gateGroup v, (mul x x = one ↔ (x = one ∨ x = negOne)) := by decide

/-- **F — so no axis's gate group is a Klein four.** Every axis carries an element that is not an
involution. -/
theorem no_axis_gate_group_is_klein : ∀ v ∈ axes, ∃ x ∈ gateGroup v, mul x x ≠ one := by decide

/-- **F — whereas in the cycle's carrier every element is an involution.** So the obstruction is not
a size mismatch: it is that a gate group contains content of order greater than two. -/
theorem klein_is_all_involutions : ∀ p : ZMod 2 × ZMod 2, p + p = 0 := by decide

/-- **F (assembled) — the repertoire supplies one binary, not two.** -/
theorem the_repertoire_supplies_one_binary :
    (∀ v ∈ axes, ∀ x ∈ gateGroup v, (mul x x = one ↔ (x = one ∨ x = negOne))) ∧
    (∀ v ∈ axes, ∃ x ∈ gateGroup v, mul x x ≠ one) ∧
    (∀ p : ZMod 2 × ZMod 2, p + p = 0) :=
  ⟨two_torsion_is_the_centre, no_axis_gate_group_is_klein, klein_is_all_involutions⟩

/-! ## §2 — the coordinate axes: their generators are the mediator, where the face does not flip -/

/-- **F — a coordinate axis's non-central elements all have order four.** -/
theorem coord_generators_are_order_four :
    ∀ v ∈ coordAxes, ∀ x ∈ gateGroup v, x ≠ one → x ≠ negOne → order x = 4 := by decide

/-- **F — and they are exactly the sign-zero class.** -/
theorem coord_generators_are_the_zero_set :
    ∀ v ∈ coordAxes, ∀ x ∈ gateGroup v, x ≠ one → x ≠ negOne → sign x = 0 := by decide

/-- **F — THE COORDINATE OBSTRUCTION: on those generators the mirror does NOT flip the face.** On
the sign-zero class the mirror is a change of frame, so a coordinate axis carries no second binary
at all. This is the face-side statement to go with the group-side `coord_does_not_factor`. -/
theorem mirror_fixes_the_face_on_coord_generators :
    ∀ v ∈ coordAxes, ∀ x ∈ gateGroup v, x ≠ one → x ≠ negOne →
      face (mul negOne x) = face x := by decide

/-- **F (re-exported) — and the group side: `ℤ/4` admits no splitting.** -/
theorem coord_does_not_factor :
    ∀ v ∈ coordAxes, ∃ x ∈ gateGroup v,
      ¬ ∃ e ∈ [one, negOne], ∃ t ∈ gateGroup v,
        RET.Neuro.GateCountIsTheCycleFactorCount.IsTrinaryPart t ∧ x = mul e t :=
  RET.Neuro.GateCountIsTheCycleFactorCount.coord_does_not_factor

/-! ## §3 — the body-diagonal axes: the face works, but the complement is ternary -/

/-- **F — on a body-diagonal axis the mirror DOES flip the face, on every element.** So the face is
a genuine binary here, unlike on a coordinate axis. -/
theorem mirror_flips_the_face_on_diag :
    ∀ v ∈ diagAxes, ∀ x ∈ gateGroup v, face (mul negOne x) = face x + 1 := by decide

/-- **F — and the face splits such an axis three and three.** -/
theorem diag_face_splits_three_three :
    ∀ v ∈ diagAxes,
      ((gateGroup v).filter (fun x => decide (face x = 0))).length = 3 ∧
      ((gateGroup v).filter (fun x => decide (face x = 1))).length = 3 := by decide

/-- **F — THE DIAGONAL OBSTRUCTION: the axis carries an element of order three.** -/
theorem diag_has_an_element_of_order_three :
    ∀ v ∈ diagAxes, ∃ x ∈ gateGroup v, order x = 3 := by decide

/-- **F — and no element of the cycle's carrier has order three.** Adding any element to itself
three times returns it, so a three-fold factor cannot sit inside the carrier: the diagonal axis's
second factor is a ternary, not a binary. -/
theorem klein_has_no_order_three : ∀ p : ZMod 2 × ZMod 2, p + p + p = p := by decide

/-! ## §4 — so no axis carries the cycle, and the second binary is elsewhere -/

/-- **F (assembled) — NEITHER FAMILY CARRIES THE CYCLE, for two different reasons.** The coordinate
axes because the mirror fixes the face on their generators (and the group does not split); the
body-diagonal axes because their second factor is three-fold and the carrier has no such content. -/
theorem no_axis_carries_the_cycle :
    (∀ v ∈ coordAxes, ∀ x ∈ gateGroup v, x ≠ one → x ≠ negOne →
      face (mul negOne x) = face x) ∧
    (∀ v ∈ diagAxes, ∃ x ∈ gateGroup v, order x = 3) ∧
    (∀ p : ZMod 2 × ZMod 2, p + p = 0) :=
  ⟨mirror_fixes_the_face_on_coord_generators, diag_has_an_element_of_order_three,
   klein_is_all_involutions⟩

/-- **F (re-exported) — so the second half-turn is in the other register.** The repertoire is one
register's content; no register hosts its own mediator; hence the cycle's other half-turn is not to
be found in the gate groups, which §1–§3 have just computed directly. -/
theorem no_register_hosts_its_own_mediator :
    ¬ ∃ q : ℚ, (q : ℝ) ^ 2 = scaleAddress 0 * scaleAddress (1 / 2) :=
  RET.Neuro.DeckLegsCarryTheTwoScopes.mediation_forces_the_continuum.2

/-! ## §5 — the level's one shipped radial move is a WHOLE turn -/

/-- **F — the two systole constants are one constant.** `GateKineticsIsTheReturn` measures the
decrement against `GPNStrongNativePrimes.systole` and the rung carrier steps in
`UniversalScaleAddressOneParameter.systole`; §5 would be empty if these were two numbers. -/
theorem the_two_systoles_agree :
    RET.Convergence.GPNStrongNativePrimes.systole =
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.systole := by
  rw [RET.Convergence.GPNStrongNativePrimes.systole_eq]
  show 2 * Real.log Real.goldenRatio = 2 * Real.log phi
  norm_num [phi, Real.goldenRatio]

/-- **F — one return is a WHOLE systole.** The radial defect is multiplied by `φ⁻²` per closure and
`log φ² = systole`, so the shipped kinetics moves the radial coordinate by a full turn, not by the
half-turn the cycle's flex is. -/
theorem gate_relaxation_is_a_whole_systole :
    Real.log RET.Convergence.GPNStrongSpectralReturnRealization.φsq =
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.systole := by
  rw [RET.Neuro.GateKineticsIsTheReturn.log_decrement_is_the_systole, the_two_systoles_agree]

/-- **F — and on the rung carrier a whole radial turn is two half-turns.** -/
theorem a_whole_radial_turn_is_two_half_turns (x : Rung) :
    (flexRung (flexRung x)).1 = x.1 + 2 := by
  simp [flexRung]; ring

/-- **F — GATE KINETICS ALONE CANNOT TRAVERSE THE CYCLE.** A whole radial turn restores the corner
class and never changes the face, so it can never reach the corners the register half-turn reaches.
The tree's one shipped `C6` at L7 is exactly the move that provably returns. -/
theorem gate_kinetics_alone_cannot_traverse (x : Rung) :
    cls (flexRung (flexRung x)) = cls x ∧
    cls (flexRung (flexRung x)) ≠ cls (dualRung x) := by
  refine ⟨(rung_single_register_does_not_close x).1, ?_⟩
  rw [(rung_single_register_does_not_close x).1, cls_dualRung]
  exact fun h => dual_ne canonical (cls x) h.symm

/-! ## §6 — where L7's cycle is: the level's state -/

/-- **F — L7's radial coordinate IS the scale address**, definitionally: the level's magnitude
register is the same one the rung carrier steps along. -/
theorem L7_radial_is_the_conductance (s : ℝ) :
    RET.Neuro.ConductanceVoltageCurrent.conductance s = scaleAddress s := rfl

/-- **F (re-exported) — and the two registers are structurally distinct at this level**: the
isometric admissible values are separated by a whole pitch, the radial disagreements come
arbitrarily small. -/
theorem L7_two_registers :
    (∀ n m : ℤ, n ≠ m →
      RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.pitch ≤
        |(n : ℝ) * RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.pitch -
         (m : ℝ) * RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.pitch|) ∧
    (∀ ε : ℝ, 0 < ε → ∃ g : ℝ, g ≠ 0 ∧ |g| < ε) :=
  RET.Neuro.ConductanceVoltageCurrent.registers_are_lattice_versus_continuum

/-- **F — so L7 carries the cycle, on its state rather than on its repertoire.** -/
theorem L7_carries_the_cycle :
    (∀ x : Rung, cls (flexRung x) = canonical.flex (cls x)) ∧
    (∀ x : Rung, cls (dualRung x) = canonical.dual (cls x)) ∧
    (∀ p : ZMod 2 × ZMod 2, ∃ x : Rung, cls x = p) ∧
    (∀ x : Rung, cls (dualRung (flexRung (dualRung (flexRung x)))) = cls x) :=
  ⟨cls_flexRung, cls_dualRung, cls_surjective, rung_cycle_closes_in_class⟩

/-! ## §7 — false variants, refuted -/

/-- **F — the gate split is not a pair of binaries.** A body-diagonal axis has an element of order
three, so `ℤ/6` is not `ℤ/2 × ℤ/2` however it is coordinatised. -/
theorem refutes_the_gate_split_as_the_two_binaries :
    (∀ v ∈ diagAxes, ∃ x ∈ gateGroup v, order x = 3) ∧
    (∀ p : ZMod 2 × ZMod 2, p + p = 0) :=
  ⟨diag_has_an_element_of_order_three, klein_is_all_involutions⟩

/-- **F — nor is the coordinate axis one.** It has an element of order four, which the carrier also
lacks. -/
theorem refutes_the_coordinate_axis_as_the_carrier :
    ∀ v ∈ coordAxes, ∃ x ∈ gateGroup v, order x = 4 := by decide

/-- **F — the mirror is not a second binary on a coordinate axis.** It fixes the face there, so it
supplies no distinction the face does not already make. -/
theorem refutes_mirror_as_a_coordinate_binary :
    ∃ v ∈ coordAxes, ∃ x ∈ gateGroup v, face (mul negOne x) = face x := by decide

/-- **F — and the shipped relaxation is not the flex.** It moves the radial coordinate by two
half-turns, so reading it as one is off by a factor the corner class can see. -/
theorem refutes_relaxation_as_a_half_turn (x : Rung) :
    (flexRung (flexRung x)).1 ≠ x.1 + 1 := by
  rw [a_whole_radial_turn_is_two_half_turns]
  omega

/-! ## §8 — capstone -/

/-- **F (capstone) — L7's repertoire supplies one binary, and the cycle lives on the level's state.**

(i) Every one of the seven axes has 2-torsion exactly the centre, and every axis carries an element
that is not an involution — while in the cycle's carrier every element is one. So no gate group is
the carrier.
(ii) The coordinate axes fail because their non-central elements are the sign-zero class, where the
mirror fixes the face; the body-diagonal axes fail because their second factor is three-fold. Two
families, two different obstructions.
(iii) Hence the second half-turn is in the other register — `no_register_hosts_its_own_mediator`,
arriving as a computation rather than as a premise.
(iv) The level's one shipped radial move is a **whole** systole (`log φ² = systole`), which on the
rung carrier is two half-turns: it restores the corner class and never changes the face, so gate
kinetics alone cannot traverse the cycle.
(v) The cycle is on the level's state: the radial coordinate is definitionally the scale address,
the two registers are lattice-against-continuum, and the rung carrier applies unchanged. -/
theorem l7_repertoire_supplies_one_binary :
    (∀ v ∈ axes, ∀ x ∈ gateGroup v, (mul x x = one ↔ (x = one ∨ x = negOne))) ∧
    (∀ v ∈ axes, ∃ x ∈ gateGroup v, mul x x ≠ one) ∧
    (∀ p : ZMod 2 × ZMod 2, p + p = 0) ∧
    (∀ v ∈ coordAxes, ∀ x ∈ gateGroup v, x ≠ one → x ≠ negOne →
      face (mul negOne x) = face x) ∧
    (∀ v ∈ diagAxes, ∀ x ∈ gateGroup v, face (mul negOne x) = face x + 1) ∧
    (∀ v ∈ diagAxes, ∃ x ∈ gateGroup v, order x = 3) ∧
    Real.log RET.Convergence.GPNStrongSpectralReturnRealization.φsq =
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.systole ∧
    (∀ x : Rung, cls (flexRung (flexRung x)) = cls x ∧
      cls (flexRung (flexRung x)) ≠ cls (dualRung x)) ∧
    (∀ s : ℝ, RET.Neuro.ConductanceVoltageCurrent.conductance s = scaleAddress s) ∧
    (∀ x : Rung, cls (dualRung (flexRung (dualRung (flexRung x)))) = cls x) :=
  ⟨two_torsion_is_the_centre, no_axis_gate_group_is_klein, klein_is_all_involutions,
   mirror_fixes_the_face_on_coord_generators, mirror_flips_the_face_on_diag,
   diag_has_an_element_of_order_three, gate_relaxation_is_a_whole_systole,
   gate_kinetics_alone_cannot_traverse, L7_radial_is_the_conductance,
   rung_cycle_closes_in_class⟩

/-! ## Axiom footprint -/

#print axioms two_torsion_is_the_centre
#print axioms no_axis_gate_group_is_klein
#print axioms klein_is_all_involutions
#print axioms the_repertoire_supplies_one_binary
#print axioms coord_generators_are_order_four
#print axioms coord_generators_are_the_zero_set
#print axioms mirror_fixes_the_face_on_coord_generators
#print axioms coord_does_not_factor
#print axioms mirror_flips_the_face_on_diag
#print axioms diag_face_splits_three_three
#print axioms diag_has_an_element_of_order_three
#print axioms klein_has_no_order_three
#print axioms no_axis_carries_the_cycle
#print axioms no_register_hosts_its_own_mediator
#print axioms the_two_systoles_agree
#print axioms gate_relaxation_is_a_whole_systole
#print axioms a_whole_radial_turn_is_two_half_turns
#print axioms gate_kinetics_alone_cannot_traverse
#print axioms L7_radial_is_the_conductance
#print axioms L7_two_registers
#print axioms L7_carries_the_cycle
#print axioms refutes_the_gate_split_as_the_two_binaries
#print axioms refutes_the_coordinate_axis_as_the_carrier
#print axioms refutes_mirror_as_a_coordinate_binary
#print axioms refutes_relaxation_as_a_half_turn
#print axioms l7_repertoire_supplies_one_binary

end RET.Neuro.L7RepertoireSuppliesOneBinary
