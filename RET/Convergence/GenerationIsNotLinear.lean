/-
Copyright (c) 2026 RET program. GPL-3.0.

# GenerationIsNotLinear — the associator is provably not a function of its first two arguments, while
  an additive map is provably determined by two values; so the generative content is not in the
  additive register, and the generator's own face satisfies no linear multiplier

## The claim, and why it is not a stylistic preference

`GenerativeLinearityForcing` is titled for *forcing the generative dynamics to be LINEAR*. Linearity
is membership in the **pairwise-reconstructible** register, and that register is exactly the gluing
floor the substrate defines generation as being *past*:

* `TheGluingFloorHoldsForEveryPair.associator_vanishes_on_any_two` — for every pair of octonions the
  associator vanishes on every triple drawn from the pair, so content filled by two elements is
  *pairwise-reconstructible* (GLUABLE);
* `generation_at_depth_three` — the associator is nonzero: *"irreducibly three-way content, NOT
  gluable from pairwise products. The first genuinely GENERATED RET object."*

So a linear generative dynamics is a contradiction in terms. Non-linearity is not an extra property
generation happens to have — it is what "past the gluing floor" *means*. This module proves both
halves rather than citing them.

## Generation appears exactly at the third independent element

With only two elements filling the three slots the associator **vanishes**, for every pair
(`two_elements_never_generate`, from `TheGluingFloorHoldsForEveryPair`), and in particular

  > `assoc e1 e2 e1 = 0` (`associator_vanishes_on_two_elements`, the flexible law at `e₁, e₂`)
  > `assoc e1 e1 e2 = 0` (`associator_vanishes_on_two_elements'`, left alternativity at `e₁, e₂`)

With a third it does not (`associator_e1_e2_eL_ne_zero`). Hence the sharp form:

  > **`the_associator_is_not_determined_by_the_first_two`** — `associator` is *not* a function of its
  > first two arguments. Proved by exactly that pair of instances: the first two slots are `e1, e2` in
  > both, and the value changes with the third.

That is "irreducibly three-way", as a theorem about arity of dependence rather than a description.

## The additive register is exhausted at two

Dually, and this is shipped: an additive map on the two-register lattice is **determined by its two
generator values** (`ArenaIsTheTwoRegisterLattice.determined_by_the_generators`). Restated as the
uniqueness it is (`an_additive_map_is_fixed_by_two_values`): two additive maps agreeing on the rung
and the deck generator agree on the whole lattice. An additive map carries exactly two independent
data and has no third slot for anything to depend on.

So the two registers are separated by a proved fact on each side: the additive one is fixed by two
values, and the generative one is not fixed by two arguments.

## The shipped instance

`the_generators_face_is_not_linear` — re-exported: the generative coupling's own face satisfies **no**
`ActsBy` multiplier at all. `CouplingLegsAndAmbientFaces` states it in its own words, *"the
generator's own face lies outside the linear classification entirely"*, and it is the concrete
confirmation of the general split above.

## What this repositions

`GenerativeLinearityForcing`'s theorem — homogeneous + origin-fixed ⟹ additive — is true, and the
object it constrains is the **L2 associative flow** (`TraceScalingAsHopfReturn`: L2 is the gluing
floor, trace-preserving; L3 is the break where content is generated). Linearity belongs there. What
was imported is the *name*: applying an L2 property to the L3 object. The module is rescoped
accordingly; nothing in its mathematics is withdrawn.

## What is proved

F (0-sorry, no `native_decide`): that the associator vanishes when only two elements fill its three
slots, for every pair, with the two instances at `e₁, e₂`; that it is therefore
not a function of its first two arguments; that an additive map on the two-register lattice is
determined by its two generator values, in the uniqueness form; the two side by side; and the
re-exported instance that the generative coupling's face admits no linear multiplier.

**Not claimed:** that no map anywhere is both linear and interesting, nor any general theorem about
non-associative algebras. What is proved is that the dependence-arity of the generative content and
the determination-arity of the additive register differ, each by a theorem about the shipped objects.
-/

import RET.Convergence.IntegrationCouplingDepthLadder
import RET.Convergence.TheGluingFloorHoldsForEveryPair
import RET.Convergence.ArenaIsTheTwoRegisterLattice
import RET.Convergence.CouplingLegsAndAmbientFaces
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.GenerationIsNotLinear

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  (OO e1 e2 eL associator_e1_e2_eL_ne_zero)
open RET.Convergence.ArenaIsTheTwoRegisterLattice
  (rungGen windGen determined_by_the_generators)
open RET.Convergence.OrientationExcludesIdempotence (ActsBy)

/-- The octonionic associator `(x·y)·z − x·(y·z)`, under a name that does not collide with
Mathlib's monoidal-category `associator`. Same function, renamed at the point of use. -/
abbrev assoc (x y z : OO) : OO :=
  RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator x y z

/-! ## §1 — the gluing floor: two elements give a VANISHING associator, for every pair -/

/-- **F (re-exported) — TWO ELEMENTS NEVER GENERATE.** For all octonions `x, y`, the associator
vanishes on every triple drawn from `{x, y}`. -/
theorem two_elements_never_generate :
    ∀ x y : OO, ∀ a ∈ ({x, y} : Set OO), ∀ b ∈ ({x, y} : Set OO), ∀ c ∈ ({x, y} : Set OO),
      assoc a b c = 0 :=
  RET.Convergence.TheGluingFloorHoldsForEveryPair.associator_vanishes_on_any_two

/-- **F — with the third slot repeating the first, the associator vanishes**: the flexible law at
`e₁, e₂`. -/
theorem associator_vanishes_on_two_elements : assoc e1 e2 e1 = 0 :=
  RET.Convergence.TheGluingFloorHoldsForEveryPair.associator_middle e1 e2

/-- **F — and with the first two slots equal, likewise**: left alternativity at `e₁, e₂`. -/
theorem associator_vanishes_on_two_elements' : assoc e1 e1 e2 = 0 :=
  RET.Convergence.TheGluingFloorHoldsForEveryPair.associator_left e1 e2

/-! ## §2 — generation: the third independent element, and the arity theorem -/

/-- **F (re-exported) — with a genuinely third element the associator is nonzero.** -/
theorem generation_at_the_third_element : assoc e1 e2 eL ≠ 0 :=
  associator_e1_e2_eL_ne_zero

/-- **F — THE ARITY THEOREM. The associator is NOT a function of its first two arguments.**

Both sides of the witness share the first two slots `e1, e2`; the value is `0` when the third repeats
`e1` and nonzero when it is `eL`. So no assignment depending on the first two arguments alone can
reproduce it.

This is *"irreducibly three-way content, not gluable from pairwise products"* as a theorem about
dependence, rather than as a description of one. -/
theorem the_associator_is_not_determined_by_the_first_two :
    ¬ (∀ x y z w : OO, assoc x y z = assoc x y w) := by
  intro h
  exact generation_at_the_third_element
    ((h e1 e2 eL e1).trans associator_vanishes_on_two_elements)

/-- **F (assembled) — generation appears exactly at the third element.** Vanishing on two, nonzero on
three, and not recoverable from the first two. -/
theorem generation_appears_at_the_third :
    assoc e1 e2 e1 = 0 ∧ assoc e1 e1 e2 = 0 ∧ assoc e1 e2 eL ≠ 0 :=
  ⟨associator_vanishes_on_two_elements, associator_vanishes_on_two_elements',
   generation_at_the_third_element⟩

/-! ## §3 — the additive register is exhausted by TWO values -/

/-- **F — TWO VALUES FIX AN ADDITIVE MAP.** Additive maps agreeing on the rung generator and the deck
generator agree at every lattice point. So the additive register carries exactly two independent
data — it is pairwise-reconstructible, which is the gluing floor's defining property. -/
theorem an_additive_map_is_fixed_by_two_values (f g : ℂ →+ ℂ)
    (hr : f rungGen = g rungGen) (hw : f windGen = g windGen) (m n : ℤ) :
    f ((m : ℂ) * rungGen + (n : ℂ) * windGen)
      = g ((m : ℂ) * rungGen + (n : ℂ) * windGen) := by
  rw [determined_by_the_generators f m n, determined_by_the_generators g m n, hr, hw]

/-- **F (re-exported) — and the determination is explicit**: an additive map's value at any lattice
point is the integer combination of its two generator values. -/
theorem the_two_data_are_the_generator_values (f : ℂ →+ ℂ) (m n : ℤ) :
    f ((m : ℂ) * rungGen + (n : ℂ) * windGen)
      = (m : ℤ) • f rungGen + (n : ℤ) • f windGen :=
  determined_by_the_generators f m n

/-! ## §4 — the two registers, separated by a theorem on each side -/

/-- **F — THE SPLIT.** The additive register is fixed by two values; the generative content is not
fixed by two arguments. Neither half is a description: each is a theorem about the shipped objects,
and they are the two sides of the gluing floor.

So placing the generative dynamics in the additive register is not a modelling preference — it puts
content that provably needs a third slot into a register that provably has two. -/
theorem the_additive_register_cannot_host_generation :
    (∀ (f g : ℂ →+ ℂ), f rungGen = g rungGen → f windGen = g windGen →
      ∀ m n : ℤ, f ((m : ℂ) * rungGen + (n : ℂ) * windGen)
        = g ((m : ℂ) * rungGen + (n : ℂ) * windGen)) ∧
    ¬ (∀ x y z w : OO, assoc x y z = assoc x y w) :=
  ⟨fun f g hr hw m n => an_additive_map_is_fixed_by_two_values f g hr hw m n,
   the_associator_is_not_determined_by_the_first_two⟩

/-! ## §5 — the shipped instance: the generator's own face is not linear -/

/-- **F (re-exported) — THE GENERATIVE COUPLING'S FACE SATISFIES NO LINEAR MULTIPLIER.** Not "has an
inconvenient one" — there is no `mu` at all with `ActsBy gccCollapse mu`. The concrete confirmation
of §4 at the one face generation runs through. -/
theorem the_generators_face_is_not_linear :
    ¬ ∃ mu : ℂ, ActsBy RET.Convergence.GCCSpectralCollapse.gccCollapse mu :=
  RET.Convergence.CouplingLegsAndAmbientFaces.the_generators_face_is_not_linear

/-! ## §6 — capstone -/

/-- **F (capstone) — generation is not linear.**

(i) With only two elements filling the associator's three slots it **vanishes**, for every pair —
the gluing floor is pairwise — and in particular at `e₁, e₂` in both arrangements.
(ii) With a genuinely third element it does not vanish, and therefore the associator is **not a
function of its first two arguments**: irreducibly three-way, as an arity theorem.
(iii) Dually, an additive map on the two-register lattice is **determined by two values** — the
additive register carries exactly two independent data.
(iv) So the additive register cannot host the generative content: two data against a dependence that
provably needs three.
(v) And the shipped instance agrees: the generative coupling's own face satisfies no linear
multiplier whatever.

Linearity is therefore an L2 / gluing-floor property. Applying it to the L3 generative object is the
import, and it is the name rather than the mathematics that carried it. -/
theorem generation_is_not_linear :
    (∀ x y : OO, ∀ a ∈ ({x, y} : Set OO), ∀ b ∈ ({x, y} : Set OO), ∀ c ∈ ({x, y} : Set OO),
      assoc a b c = 0) ∧
    (assoc e1 e2 e1 = 0 ∧ assoc e1 e1 e2 = 0) ∧
    (assoc e1 e2 eL ≠ 0) ∧
    (¬ (∀ x y z w : OO, assoc x y z = assoc x y w)) ∧
    (∀ (f g : ℂ →+ ℂ), f rungGen = g rungGen → f windGen = g windGen →
      ∀ m n : ℤ, f ((m : ℂ) * rungGen + (n : ℂ) * windGen)
        = g ((m : ℂ) * rungGen + (n : ℂ) * windGen)) ∧
    (∀ (f : ℂ →+ ℂ) (m n : ℤ), f ((m : ℂ) * rungGen + (n : ℂ) * windGen)
      = (m : ℤ) • f rungGen + (n : ℤ) • f windGen) ∧
    (¬ ∃ mu : ℂ, ActsBy RET.Convergence.GCCSpectralCollapse.gccCollapse mu) :=
  ⟨two_elements_never_generate,
   ⟨associator_vanishes_on_two_elements, associator_vanishes_on_two_elements'⟩,
   generation_at_the_third_element,
   the_associator_is_not_determined_by_the_first_two,
   fun f g hr hw m n => an_additive_map_is_fixed_by_two_values f g hr hw m n,
   the_two_data_are_the_generator_values,
   the_generators_face_is_not_linear⟩

/-! ## Axiom footprint -/

#print axioms two_elements_never_generate
#print axioms associator_vanishes_on_two_elements
#print axioms associator_vanishes_on_two_elements'
#print axioms generation_at_the_third_element
#print axioms the_associator_is_not_determined_by_the_first_two
#print axioms generation_appears_at_the_third
#print axioms an_additive_map_is_fixed_by_two_values
#print axioms the_two_data_are_the_generator_values
#print axioms the_additive_register_cannot_host_generation
#print axioms the_generators_face_is_not_linear
#print axioms generation_is_not_linear

end RET.Convergence.GenerationIsNotLinear
