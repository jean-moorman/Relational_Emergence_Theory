/-
Copyright (c) 2026 RET program. GPL-3.0.

# CayleyDicksonLevelAlgebra — commutativity and associativity of the doubled levels, in full: the
  first doubling commutes universally, the second associates universally and does not commute, and
  the third does not associate

## What this adds

`OctonionGeneratedAssociator` builds the integral Cayley–Dickson tower `CC → HH → OO` and settles the
level-3 break in full (`associator_e1_e2_eL_ne_zero`, a computation). At levels 1 and 2 it ships
**witnesses** only: `level2_associates_ij` and `level2_associates_iij` are two specific triples, and
nothing states commutativity anywhere.

Downstream prose reads those witnesses as the general laws — `IntegrationCouplingDepthLadder` calls
level 2 *"the gluing floor"* on the strength of Artin's theorem, cited rather than proved. That gap is
closed here by computation on
the shipped construction:

* `level_one_commutative` — `∀ x y : CC, x * y = y * x`;
* `level_two_associative` — `∀ x y z : HH, (x * y) * z = x * (y * z)`;
* `level_two_not_commutative` — `iH * jH ≠ jH * iH`;
* `level_three_not_associative` — re-exported.

Both universal statements are `ext` down to `ℤ` followed by `ring`, over the Cayley–Dickson product
`⟨a,b⟩⟨c,d⟩ = ⟨ac − (conj d)b, da + b(conj c)⟩`. §0 supplies the four projection lemmas the
construction does not ship (`conj` at `ℤ` and at a doubled level; `re`/`im` of a difference).

`level_two_is_the_only_noncommutative_associative_level` records the consequence: among the three
levels, "does not commute and still associates" holds at level 2 and nowhere else — commutativity
excludes level 1 from below, non-associativity level 3 from above.

## Honest scope

F (0-sorry, no `native_decide`): everything above, as equations about the algebras themselves.

**This module makes no claim about what any level carries.** An earlier draft used these facts to
argue which trinary role sits at which level, via demands of the form *"the bridge glues, so its
level must associate"*. Those demands were imports in structural dress and are not present here. The
algebra is the algebra; nothing below mentions a vertex, a role, a scope, an aspect, or a domain
object.

IDENTIFIED: none.
-/

import RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.CayleyDicksonLevelAlgebra

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator

/-! ## §0 — the projection lemmas the construction does not ship -/

@[simp] theorem conj_int (n : ℤ) : conj n = n := rfl

@[simp] theorem conj_CD {A : Type*} [NonUnitalNonAssocRing A] [StarConj A] (x : CD A) :
    conj x = ⟨conj x.re, -x.im⟩ := rfl

@[simp] theorem re_sub {A : Type*} [NonUnitalNonAssocRing A] (x y : CD A) :
    (x - y).re = x.re - y.re := by
  rw [sub_eq_add_neg]; simp [sub_eq_add_neg]

@[simp] theorem im_sub {A : Type*} [NonUnitalNonAssocRing A] (x y : CD A) :
    (x - y).im = x.im - y.im := by
  rw [sub_eq_add_neg]; simp [sub_eq_add_neg]

/-! ## §1 — the laws, universally -/

/-- **F — the first doubling COMMUTES, for every pair.** The base's conjugation is the identity, so
the two components of `xy` and of `yx` agree termwise. Not a witness: a statement about all of
`CC`. -/
theorem level_one_commutative (x y : CC) : x * y = y * x := by
  ext <;> simp <;> ring

/-- **F — the second doubling does NOT commute.** The imaginary fresh from the first doubling and the
one fresh from the second fail to commute, so order is content at level 2. -/
theorem level_two_not_commutative : iH * jH ≠ jH * iH := by decide

/-- **F — the second doubling ASSOCIATES, for every triple.** A composite of level-2 factors is
independent of how it is grouped. This is the general law behind the shipped pair of witnesses, and
behind every downstream use of the phrase *gluing floor*. -/
theorem level_two_associative (x y z : HH) : (x * y) * z = x * (y * z) := by
  ext <;> simp <;> ring

/-- **F (re-exported) — the third doubling does NOT associate.** -/
theorem level_three_not_associative :
    RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator
      e1 e2 eL ≠ 0 :=
  associator_e1_e2_eL_ne_zero

/-! ## §2 — the two-sided separation -/

/-- **F — level 2 is the only level that fails commutativity while keeping associativity.** Stated
as the three levels' laws side by side: level 1 commutes, level 2 does not but associates, level 3
does not associate. Commutativity bounds the middle level from below and non-associativity from
above, so the description picks out exactly one level. -/
theorem level_two_is_the_only_noncommutative_associative_level :
    (∀ x y : CC, x * y = y * x) ∧
    (iH * jH ≠ jH * iH) ∧
    (∀ x y z : HH, (x * y) * z = x * (y * z)) ∧
    (RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator
      e1 e2 eL ≠ 0) :=
  ⟨level_one_commutative, level_two_not_commutative, level_two_associative,
   level_three_not_associative⟩

/-- **F — and the shipped witnesses are instances of the general law**, so the general statement
subsumes rather than sits beside them. -/
theorem shipped_witnesses_are_instances :
    (e1 * e2) * e1 = e1 * (e2 * e1) ∧ (e1 * e1) * e2 = e1 * (e1 * e2) :=
  ⟨level2_associates_ij, level2_associates_iij⟩

/-! ## Axiom footprint -/

#print axioms level_one_commutative
#print axioms level_two_not_commutative
#print axioms level_two_associative
#print axioms level_three_not_associative
#print axioms level_two_is_the_only_noncommutative_associative_level
#print axioms shipped_witnesses_are_instances

end RET.Convergence.CayleyDicksonLevelAlgebra
