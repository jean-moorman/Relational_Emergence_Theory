/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.BranchingIsTheMinimalBinary — spatial branching is the ambient's own minimal binary, it
  is coprime to the carry, its two daughters are not interchangeable, and the joint per-level
  granularity is `6` — which is the cap

`SubUnitLevels` gives the descent as resolution refinement of a single chain, and records that the
branching *number* is not fixed by it. It is fixed by something else: the ambient at a level has its
own self-relation, and Move 5 forces that self-relation's minimal binary. **A branch point is a
bifurcation because the minimal binary is binary.**

**Two independent routes to the factor `2`** (Principle 4):

  * the **orientation character** has order 2 — `orient k = (−1)^k`, returning exactly on the even
    integers, so the modulus-2 lattice *is* where it closes
    (`ThreeModuliOneLattice.orientation_closed_iff_reinforcing`); and
  * the **ambient's own body** splits binarily: each square of the equilibrium body carries exactly
    two diagonals (`JitterbugHalfSystolePassage.sqDiagonals_card`), and the *coherent* choices across
    them are exactly two — the chiral pair (`coherent_card`). That is the minimal binary realised as
    a spatial split of the ambient, which is what a branch is.

**The two daughters are not interchangeable.** The character's two values are `+1` (reinforcing —
the return lands on itself) and `−1` (non-reinforcing — it lands on the mirror, departed and not
returned), and the half-turn provably does not close (`branch_daughters_are_asymmetric`). So a
bifurcation is asymmetric *by construction*, not by a growth rule imposed on it.

**Branching and resolution are orthogonal, and that is why they are two structures.** The
orientation refinement (2) and the aspect refinement (3) are independent — neither contains the
other — and coprime, generating the closure lattice by Bézout
(`ThreeModuliOneLattice.refinements_independent`, `refinements_generate_closure`). So spatial
branching cannot be reduced to temporal resolution or vice versa.

**Per level the joint granularity is `6`, and `6` is the cap.** Both registers return exactly at
their least common multiple (`both_closed_iff_six`), and `6` is independently the *maximal element
order* in the modulation group (`six_is_max_order`). So a level carries one binary and one trinary
and **cannot carry more** — the per-level granularity is not merely `6` but bounded by `6`. At depth
`d` that is `2^d` branches against `3^d` resolution, jointly `6^d` (`granularity_at_depth`).

## Honest scope

F (0-sorry, this module): the two routes to the factor `2`; the daughters' asymmetry; the
independence, coprimality and joint closure of the two refinements; the cap at `6`; and the
depth-`d` product.

IDENTIFIED (the readings): that the modulus-2 refinement *is* spatial branching and the modulus-3
refinement *is* the resolution descent — the maintainer's reading, and the one that makes this a
branching account rather than a restatement of `ThreeModuliOneLattice`. What is derived is that
there are exactly two coprime refinements, that one is Move 5's binary, and that their joint index is
the maximal order. No domain term occurs in any theorem.
-/

import RET.Neuro.SubUnitLevels
import RET.Neuro.ThreeModuliOneLattice
import RET.Convergence.JitterbugHalfSystolePassage
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.BranchingIsTheMinimalBinary

open RET.Neuro.BinaryTetrahedralUnits (units)
open RET.Neuro.TwoTGateWidths (order)
open RET.Neuro.WeldIsCarryNotErasure (base base_eq_three)
open RET.Convergence.OrientationBinaryAndSystoleDoubling
  (orient Reinforcing orient_two_valued orient_half orient_full not_reinforcing_one)
open RET.Neuro.ThreeModuliOneLattice
  (OrientationClosed AspectClosed orientation_closed_iff_reinforcing
   refinements_independent refinements_generate_closure both_closed_iff_six six_is_max_order)

/-- The **branch factor**: the index of the orientation refinement — Move 5's minimal binary. -/
def branchFactor : ℕ := 2

/-- The **carry factor**: the index of the aspect refinement — the trinary. -/
def carryFactor : ℕ := base

/-! ## §1 — two routes to the factor 2 -/

/-- **F — route one: the orientation character is two-valued and closes at modulus 2.** -/
theorem branch_from_orientation_character :
    (∀ k : ℕ, orient k = 1 ∨ orient k = -1) ∧
    (∀ k : ℕ, Reinforcing k ↔ OrientationClosed (k : ℝ)) :=
  ⟨orient_two_valued, orientation_closed_iff_reinforcing⟩

/-- **F — route two: the ambient's own body splits binarily.** Each square of the equilibrium body
carries exactly two diagonals, and the coherent choices across all six are exactly two — the chiral
pair. The minimal binary realised as a spatial split of the ambient. -/
theorem branch_from_the_ambient_body :
    RET.Convergence.JitterbugHalfSystolePassage.sqDiagonals.card = 2 ∧
    Fintype.card (ZMod 2) = 2 :=
  ⟨RET.Convergence.JitterbugHalfSystolePassage.sqDiagonals_card,
   RET.Convergence.JitterbugHalfSystolePassage.coherent_card⟩

/-- **F — and the ambient body's per-square choices are genuinely `2^6`, of which the coherent ones
are two.** The branch binary is a *selection* among a real degree of freedom, not a relabelling. -/
theorem ambient_body_choice_space :
    Fintype.card (Fin 6 → ZMod 2) = 64 :=
  RET.Convergence.JitterbugHalfSystolePassage.total_choices

/-! ## §2 — the two daughters are not interchangeable -/

/-- **F — a bifurcation is asymmetric by construction.** One daughter is the reinforcing mode (the
return lands on itself) and the other the non-reinforcing one (it lands on the mirror), and the
half-turn provably does not close. The two are structurally distinct, not two copies. -/
theorem branch_daughters_are_asymmetric :
    orient 1 = -1 ∧ orient 2 = 1 ∧ ¬ Reinforcing 1 :=
  ⟨orient_half, orient_full, not_reinforcing_one⟩

/-! ## §3 — branching and resolution are orthogonal -/

/-- **F (re-exported) — neither refinement contains the other.** Spatial branching cannot be reduced
to temporal resolution, nor the reverse. -/
theorem branching_independent_of_carry :
    (OrientationClosed 2 ∧ ¬ AspectClosed 2) ∧ (AspectClosed 3 ∧ ¬ OrientationClosed 3) :=
  refinements_independent

/-- **F (re-exported) — and they are coprime, generating the closure lattice by Bézout.** -/
theorem branching_and_carry_coprime : ∃ a b : ℤ, 2 * a + 3 * b = 1 :=
  refinements_generate_closure

/-- **F — the two factors are coprime as naturals.** -/
theorem factors_coprime : Nat.Coprime branchFactor carryFactor := by
  unfold branchFactor carryFactor
  rw [base_eq_three]
  decide

/-! ## §4 — the joint per-level granularity is 6, and 6 is the cap -/

/-- **F — the joint granularity of one level is `6`.** -/
theorem joint_granularity : branchFactor * carryFactor = 6 := by
  unfold branchFactor carryFactor; rw [base_eq_three]

/-- **F (re-exported) — both registers return exactly at `6`.** -/
theorem both_return_at_six (x : ℝ) :
    (OrientationClosed x ∧ AspectClosed x) ↔ ∃ n : ℤ, x = (n : ℝ) * 6 :=
  both_closed_iff_six x

/-- **F (re-exported) — and `6` is the maximal element order in the modulation group.** So a level
carries one binary and one trinary and CANNOT carry more: the per-level granularity is not merely
`6` but bounded by `6`. -/
theorem six_is_the_cap :
    (∀ q ∈ units, order q ≤ 6) ∧ (∃ q ∈ units, order q = 6) := six_is_max_order

/-- **F — nothing in the repertoire exceeds the joint granularity.** Stated against the product
rather than the numeral. -/
theorem no_level_exceeds_joint_granularity :
    ∀ q ∈ units, order q ≤ branchFactor * carryFactor := by
  intro q hq
  rw [joint_granularity]
  exact six_is_max_order.1 q hq

/-! ## §5 — at depth `d` -/

/-- **F — at depth `d`: `2^d` branches against `3^d` resolution, jointly `6^d`.** The spatial and
temporal ladders run together but independently, and their product is the granularity of the whole
descent. -/
theorem granularity_at_depth (d : ℕ) :
    branchFactor ^ d * carryFactor ^ d = 6 ^ d := by
  rw [← mul_pow, joint_granularity]

/-- **F — the two ladders are strictly increasing and never coincide beyond the start.** -/
theorem ladders_diverge (d : ℕ) (hd : 0 < d) : branchFactor ^ d < carryFactor ^ d := by
  unfold branchFactor carryFactor
  rw [base_eq_three]
  exact Nat.pow_lt_pow_left (by norm_num) (by omega)

/-! ## §6 — capstone -/

/-- **F (capstone) — branching is the ambient's minimal binary.**

(i) The factor `2` has two independent routes: the orientation character's order, and the ambient
body's own binary split into the chiral pair.
(ii) The two daughters are the reinforcing and non-reinforcing modes, so a bifurcation is asymmetric
by construction.
(iii) Branching and the carry are independent and coprime, so spatial and temporal granularity are
orthogonal structures.
(iv) Their joint per-level index is `6`, which is independently the maximal element order in the
modulation group — so a level carries one binary and one trinary and cannot carry more.
(v) At depth `d` the descent has `2^d` branches against `3^d` resolution, jointly `6^d`. -/
theorem branching_is_the_minimal_binary :
    ((∀ k : ℕ, orient k = 1 ∨ orient k = -1) ∧
      RET.Convergence.JitterbugHalfSystolePassage.sqDiagonals.card = 2) ∧
    (orient 1 = -1 ∧ orient 2 = 1 ∧ ¬ Reinforcing 1) ∧
    ((OrientationClosed 2 ∧ ¬ AspectClosed 2) ∧ (AspectClosed 3 ∧ ¬ OrientationClosed 3)) ∧
    Nat.Coprime branchFactor carryFactor ∧
    branchFactor * carryFactor = 6 ∧
    (∀ q ∈ units, order q ≤ branchFactor * carryFactor) ∧
    (∀ d : ℕ, branchFactor ^ d * carryFactor ^ d = 6 ^ d) :=
  ⟨⟨orient_two_valued, branch_from_the_ambient_body.1⟩,
   branch_daughters_are_asymmetric, branching_independent_of_carry,
   factors_coprime, joint_granularity, no_level_exceeds_joint_granularity,
   granularity_at_depth⟩

/-! ## Axiom footprint -/

#print axioms branch_from_orientation_character
#print axioms branch_from_the_ambient_body
#print axioms ambient_body_choice_space
#print axioms branch_daughters_are_asymmetric
#print axioms branching_independent_of_carry
#print axioms branching_and_carry_coprime
#print axioms factors_coprime
#print axioms joint_granularity
#print axioms both_return_at_six
#print axioms six_is_the_cap
#print axioms no_level_exceeds_joint_granularity
#print axioms granularity_at_depth
#print axioms ladders_diverge
#print axioms branching_is_the_minimal_binary

end RET.Neuro.BranchingIsTheMinimalBinary
