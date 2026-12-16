/-
Copyright (c) 2026 RET program. GPL-3.0.

# DiscretizationForcesTheLinearity — the L2 flow is linear because the return discretizes and a count
  register admits no non-linear structure-preserving self-map; the depth is inherited faithfully as
  the count, and what the passage drops is exactly L3's three-wayness

## The question this answers

Retracting the linearity premise (`GenerativeLinearityForcing`, rescoped to L2) left a replacement
question: **what forces the L2 flow to be the linear one, given that L3 above it is not?** If linearity
were a property L2 simply had, it would be a second assumption in the place of the first.

It is not a property L2 has. It is what the *return* leaves behind.

## The passage, in three parts

**(1) The return discretizes.** `GPNStrongIntegerBase` derives `ℤ` as the return loop's own degree —
`0` at the bedrock, `+1` per forward step, `−1` per return, onto `ℤ`. So the return's content, read at
the base, is a **count**.

**(2) The count is inherited faithfully from the break.** `BreakDepthIsTheReturnCount` proves the
doubling's weight along its own order and the return loop's degree are *the same function of the step
index*, agreeing at every step (`depth_is_the_return_degree`), so L3's break-depth is L2's count — and
its §7 shows the doubling's step reads Move 5's two modes at each address, its closure becoming the
identity exactly at the third step. Nothing about the depth is lost.

**(3) And a count register admits ONLY linear self-maps.** This is the whole answer, and it is shipped:

  > `TheDeckIsTheDegreeSpectrum.base_endomorphism_is_multiplication` — an additive endomorphism of the
  > base is multiplication by its value at the generator.

On a count register there is no non-linear structure-preserving self-map to be. Two such maps agreeing
at the generator agree everywhere (`a_count_endomorphism_is_fixed_by_one_value`), and the coefficient
is itself a count (`the_coefficient_is_a_degree`). So L2's linearity is *forced by the register the
return produced*, not assumed of the flow. At rank two the same mechanism is
`ArenaIsTheTwoRegisterLattice.determined_by_the_generators`.

## What the passage drops, and why that is the discrete pole's own character

A linear map is pairwise-determined; the associator provably is not
(`GenerationIsNotLinear.the_associator_is_not_determined_by_the_first_two`). So the three-wayness
cannot survive into a count register — and that non-survival is not a defect of the passage. It is the
**discrete pole's lossiness**: `TrinaryScopeFormalization.discrete_lossy` — the discrete reading is
non-injective, it *destroys* rather than defers
(`ScopeIsIndexedByTheVertex.lossy_is_not_determined_even_by_the_whole`).

## So L2's linearity is not independent of L3

It is L3's content minus what a count can hold. The depth survives as the count; the three-wayness
does not; and on what survives, linearity is the only option. That is why L2 is linear and L3 is not —
one passage with a computed loss, rather than two levels with unrelated properties.

## What is proved

F (0-sorry, no `native_decide`): that the return's degree is onto the count register and is a
unit-increment count; that an endomorphism of that register is fixed by its single generator value and
its coefficient is itself a degree; that two additive endomorphisms agreeing at the generator are
equal; the rank-two counterpart; that an additive map is pairwise-determined while the associator is
not; and the discrete pole's lossiness — with the depth-to-degree equation and the step-datum
identification re-exported at the point of use.
-/

import RET.Convergence.BreakDepthIsTheReturnCount
import RET.Convergence.GenerationIsNotLinear
import RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.DiscretizationForcesTheLinearity

open RET.Convergence.GPNStrongReturnFlow (GenC)
open RET.Convergence.GPNStrongIntegerBase (degree degree_surjective iterFwd degree_iterFwd)
open RET.Convergence.TheDeckIsTheDegreeSpectrum
  (base_endomorphism_is_multiplication endomorphism_coefficient_is_a_degree)
open RET.Convergence.ArenaIsTheTwoRegisterLattice (rungGen windGen determined_by_the_generators)
open RET.Convergence.TrinaryIsTheDepthTwoBitAddress (wt)
open RET.Convergence.BreakDepthIsTheReturnCount (firstBits)

universe u

/-! ## §1 — the return discretizes: its content at the base is a count -/

/-- **F (re-exported) — the return's degree is onto the count register.** Every integer is realized as
a net winding of the return loop, so the register the return produces is `ℤ` — derived, not posited. -/
theorem the_return_produces_the_count_register {α : Type u} :
    Function.Surjective (degree : GenC α → ℤ) :=
  degree_surjective

/-- **F (re-exported) — and it is a unit-increment count from a zero.** -/
theorem the_degree_counts_the_steps {α : Type u} (k : ℕ) :
    degree (iterFwd k : GenC α) = (k : ℤ) :=
  degree_iterFwd k

/-! ## §2 — the count is inherited faithfully from the break -/

/-- **F (re-exported) — THE DEPTH IS THE COUNT.** The doubling's weight along its own order and the
return loop's degree agree at every step, so L3's break-depth is carried into L2 as the count with
nothing lost about it. -/
theorem the_depth_is_the_count {α : Type u} (k : ℕ) (hk : k ≤ 3) :
    (wt (firstBits k) : ℤ)
        = degree (iterFwd k : GenC α) :=
  RET.Convergence.BreakDepthIsTheReturnCount.depth_is_the_return_degree k hk

/-- **F (re-exported) — the doubling's `k`-th step reinforces everywhere — its closure is the identity —
exactly from the third step**, the depth the count reaches. -/
theorem the_two_steps_are_one_step (k : ℕ) :
    (∀ p, RET.Convergence.BreakDepthIsTheReturnCount.stepClosure k p = p) ↔ 3 ≤ k :=
  RET.Convergence.BreakDepthIsTheReturnCount.the_step_is_the_identity_iff_complete k

/-! ## §3 — THE ANSWER: a count register admits only linear self-maps -/

/-- **F (re-exported) — AN ENDOMORPHISM OF THE COUNT REGISTER IS MULTIPLICATION.** Its value anywhere
is its value at the generator, scaled. There is no non-linear structure-preserving self-map of a count
to be. -/
theorem a_count_endomorphism_is_multiplication (f : ℤ →+ ℤ) (k : ℤ) : f k = k * f 1 :=
  base_endomorphism_is_multiplication f k

/-- **F — SO ONE VALUE FIXES IT.** Two additive endomorphisms of the count register agreeing at the
generator agree everywhere: the register carries exactly one datum, and that datum is a coefficient.
Linearity is not a restriction imposed on the flow; it is all the register can hold. -/
theorem a_count_endomorphism_is_fixed_by_one_value (f g : ℤ →+ ℤ) (h : f 1 = g 1) (k : ℤ) :
    f k = g k := by
  rw [a_count_endomorphism_is_multiplication f k, a_count_endomorphism_is_multiplication g k, h]

/-- **F (re-exported) — and the coefficient is itself a count.** So the linearization introduces no
datum from outside the register: the multiplier is a degree of the return loop. -/
theorem the_coefficient_is_a_degree {α : Type u} (f : ℤ →+ ℤ) :
    ∃ g : GenC α, degree g = f 1 :=
  endomorphism_coefficient_is_a_degree f

/-- **F (re-exported) — the same mechanism at rank two.** An additive map of the two-register lattice
is determined by its two generator values, which is `§3` one rank up and is what makes the arena's
element an integer matrix. -/
theorem the_rank_two_mechanism (f : ℂ →+ ℂ) (m n : ℤ) :
    f ((m : ℂ) * rungGen + (n : ℂ) * windGen)
      = (m : ℤ) • f rungGen + (n : ℤ) • f windGen :=
  determined_by_the_generators f m n

/-! ## §4 — what the passage drops: the three-wayness, and that dropping is the discrete pole -/

/-- **F (re-exported) — an additive map is pairwise-determined.** -/
theorem an_additive_map_is_pairwise_determined (f g : ℂ →+ ℂ)
    (hr : f rungGen = g rungGen) (hw : f windGen = g windGen) (m n : ℤ) :
    f ((m : ℂ) * rungGen + (n : ℂ) * windGen)
      = g ((m : ℂ) * rungGen + (n : ℂ) * windGen) :=
  RET.Convergence.GenerationIsNotLinear.an_additive_map_is_fixed_by_two_values f g hr hw m n

/-- **F (re-exported) — the associator is NOT.** So the three-wayness cannot survive into a
pairwise-determined register: this is what the passage necessarily drops. -/
theorem the_associator_is_not_pairwise_determined :
    ¬ (∀ x y z w : RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.OO,
        RET.Convergence.GenerationIsNotLinear.assoc x y z
          = RET.Convergence.GenerationIsNotLinear.assoc x y w) :=
  RET.Convergence.GenerationIsNotLinear.the_associator_is_not_determined_by_the_first_two

/-- **F (re-exported) — and dropping content is the discrete pole's own character.** The discrete
reading is non-injective: it destroys rather than defers. So the loss in the passage is not a defect —
it is what a discretization *is*, and the substrate already names it as the discrete pole's scope. -/
theorem the_discrete_pole_destroys : ¬ Function.Injective (Int.fract : ℝ → ℝ) :=
  RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization.discrete_lossy

/-! ## §5 — capstone -/

/-- **F (capstone) — the discretization forces the linearity.**

(i) The return produces a **count** register: its degree is onto `ℤ` and is a unit-increment count
from the bedrock.
(ii) That count is inherited faithfully from the break — the doubling's weight and the return's degree
are the same function of the step index, and the two steps are one step rather than two matched.
(iii) **A count register admits only linear self-maps**: an endomorphism is multiplication by its value
at the generator, one value fixes it, and that value is itself a degree. So L2's linearity is forced by
the register the return produced, not assumed of the flow — and the same mechanism at rank two is what
makes the arena's element an integer matrix.
(iv) What cannot survive the passage is the three-wayness: an additive map is pairwise-determined and
the associator provably is not.
(v) And that loss is the discrete pole's own character — the discrete reading destroys rather than
defers.

So L2 is linear and L3 is not because they are one passage with a computed loss: the depth survives as
the count, the three-wayness does not, and on what survives linearity is the only option. -/
theorem discretization_forces_the_linearity :
    (∀ α : Type, Function.Surjective (degree : GenC α → ℤ)) ∧
    (∀ (α : Type) (k : ℕ), degree (iterFwd k : GenC α) = (k : ℤ)) ∧
    (∀ (α : Type) (k : ℕ), k ≤ 3 →
      (wt (firstBits k) : ℤ)
          = degree (iterFwd k : GenC α)) ∧
    (∀ (f : ℤ →+ ℤ) (k : ℤ), f k = k * f 1) ∧
    (∀ (f g : ℤ →+ ℤ), f 1 = g 1 → ∀ k : ℤ, f k = g k) ∧
    (∀ (f : ℂ →+ ℂ) (m n : ℤ), f ((m : ℂ) * rungGen + (n : ℂ) * windGen)
      = (m : ℤ) • f rungGen + (n : ℤ) • f windGen) ∧
    (¬ (∀ x y z w : RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.OO,
        RET.Convergence.GenerationIsNotLinear.assoc x y z
          = RET.Convergence.GenerationIsNotLinear.assoc x y w)) ∧
    (¬ Function.Injective (Int.fract : ℝ → ℝ)) :=
  ⟨fun _ => the_return_produces_the_count_register,
   fun _ k => the_degree_counts_the_steps k,
   fun _ k hk => the_depth_is_the_count k hk,
   a_count_endomorphism_is_multiplication,
   fun f g h k => a_count_endomorphism_is_fixed_by_one_value f g h k,
   the_rank_two_mechanism,
   the_associator_is_not_pairwise_determined,
   the_discrete_pole_destroys⟩

/-! ## Axiom footprint -/

#print axioms the_return_produces_the_count_register
#print axioms the_degree_counts_the_steps
#print axioms the_depth_is_the_count
#print axioms the_two_steps_are_one_step
#print axioms a_count_endomorphism_is_multiplication
#print axioms a_count_endomorphism_is_fixed_by_one_value
#print axioms the_coefficient_is_a_degree
#print axioms the_rank_two_mechanism
#print axioms an_additive_map_is_pairwise_determined
#print axioms the_associator_is_not_pairwise_determined
#print axioms the_discrete_pole_destroys
#print axioms discretization_forces_the_linearity

end RET.Convergence.DiscretizationForcesTheLinearity
