/-
Copyright (c) 2026 RET program. GPL-3.0.

# GenerativeBottomLink

The bottom link of the rate chain, now a THEOREM resting on the **propagated** GPN-strong
(`GPNStrongPropagation`) rather than on an arbitrary per-instance "source lift":
**GPN-strong ⟹ no privileged point.**

## The argument (discharged — no imported lift)

A privileged point — a base-point-dependent increment of the dynamics — is a DISTINGUISHING STRUCTURE on
the generated arena `G`: it distinguishes base points by their local behaviour (the predicate
`homogeneityPredicate f`, true at the origin, false at the privileged point). The generative dynamics is
the structure-free ambient's self-action, so `G` is a *generated arena* — posterior to Nothing
(`GeneratedFrom α G`). By the propagated GPN-strong (`GPNStrongPropagation.brute_free`: on an arena
generated from the empty ambient, every distinguishing structure is *derived* — no brute one exists), a
privileged-point distinction can exist only if it is derived. It is not (`hnd`: the homogeneity
discrimination is underived). Hence no privileged point.

### What changed (the anti-pattern, removed)

The earlier version assumed `source : ¬NoPrivilegedPoint f → DistinguishingStructure α` — an arbitrary
per-`f` map into the *empty* ambient `α`, whose codomain is uninhabitable (so the hypothesis was
secretly `¬NoPrivilegedPoint f → False`, i.e. it *assumed* the conclusion). That import is a clear
No-Privileged-Selection / no-imported-structure violation, and it recurs across the substrate
(`Move4Localization.InformativeLocalization.toDistinguishingStructure` is the same shape). It is now
replaced by:
  * `gen : GeneratedFrom α G` — the *general, reusable* posteriority law (G is generated from Nothing),
    established once in `GPNStrongPropagation`, not manufactured per dynamics; and
  * `hnd : ¬ gen.Derived (homogeneityPredicate f)` — the honest, sharp residual: *this* discrimination
    (position-dependence of the increments) is underived. A statement purely about RET's notion of
    derived structure — no bridge into the empty ambient, no `ζ`, no manufactured map.

## Consequence: the chain is formalized to the primitive

`linearity_forced_from_primitive` composes the bottom link with
`GenerativeLinearityForcing.homogeneous_fixing_origin_is_additive`: under Privation + Predication (the
primitive) + `G` generated from Nothing + the homogeneity discrimination underived + the fixed prior `∅`
(`f 0 = 0`), the generative dynamics is LINEAR. The whole rate chain — GPN-strong ⇒ no privileged point ⇒
linearity ⇒ `SL₂(ℤ)` ⇒ trace 3 ⇒ `φ²` ⇒ `2 log φ` — bottoms out at the Predication primitive, with the
bottom link now native (propagated GPN-strong), not an imported lift.
-/

import RET.Philosophy.Q1ImpossibilityOfAbsenceTyped
import RET.Convergence.GenerativeLinearityForcing
import RET.Convergence.GPNStrongPropagation

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.GenerativeBottomLink

open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped (DistinguishingStructure Privation Predication Q1)
open RET.Convergence.GenerativeLinearityForcing (NoPrivilegedPoint homogeneous_fixing_origin_is_additive)
open RET.Convergence.GPNStrongPropagation (GeneratedFrom brute_free)

universe u

/-! ## §0 — the privileged point AS a distinguishing structure on the generated arena -/

/-- **The homogeneity-at-`y` discrimination of a self-map `f`.** The increment from base point `y` matches
the reference increment from the origin `0` (`a ↦ f a − f 0`). `NoPrivilegedPoint f` ⟺ this holds at every
`y`; a *privileged point* is a `y` where it fails. -/
def homogeneityPredicate {G : Type u} [AddCommGroup G] (f : G → G) (y : G) : Prop :=
  ∀ a, f (y + a) = f y + (f a - f 0)

/-- **REAL — the origin is always homogeneous.** `homogeneityPredicate f 0` holds for every `f`: the
reference point carries the reference increment by definition. (The derived `yes_witness`.) -/
theorem homogeneityPredicate_zero {G : Type u} [AddCommGroup G] (f : G → G) :
    homogeneityPredicate f 0 := by
  intro a; rw [zero_add]; abel

/-- **REAL — all points homogeneous ⇒ no privileged point.** If every base point carries the reference
increment, `f` has no privileged point (witnessed by the reference step-map `a ↦ f a − f 0`). -/
theorem allHomogeneous_imp {G : Type u} [AddCommGroup G] (f : G → G)
    (h : ∀ y, homogeneityPredicate f y) : NoPrivilegedPoint f :=
  ⟨fun a => f a - f 0, fun x a => h x a⟩

/-- A privileged point `x` of `f` (where homogeneity fails) packaged AS a distinguishing structure on the
arena `G`: the predicate is `homogeneityPredicate f`, with `yes_witness = 0` (always homogeneous) and
`no_witness = x` (the privileged point). -/
def privilegedDS {G : Type u} [AddCommGroup G] (f : G → G) (x : G)
    (hx : ¬ homogeneityPredicate f x) : DistinguishingStructure G where
  predicate := homogeneityPredicate f
  yes_witness := ⟨0, homogeneityPredicate_zero f⟩
  no_witness := ⟨x, hx⟩

/-! ## §1 — the bottom link, discharged via the propagated GPN-strong -/

/-- **REAL — GPN-strong (propagated) forbids the privileged point.** On a generated arena `G` (posterior
to the empty ambient `α`), with the homogeneity discrimination underived (`hnd`), the dynamics `f` has no
privileged point. A privileged point would be a distinguishing structure on `G` (`privilegedDS`); the
propagated GPN-strong (`brute_free`: every distinguishing structure on a generated arena is *derived*)
forces it derived, contradicting `hnd`. No `source` lift. -/
theorem noPrivilegedPoint_of_generated {G : Type u} [AddCommGroup G] (f : G → G)
    {α : Type u} (gen : GeneratedFrom α G) (hα : α → False)
    (hnd : ¬ gen.Derived (homogeneityPredicate f)) :
    NoPrivilegedPoint f := by
  by_contra hnp
  have hnall : ¬ ∀ y, homogeneityPredicate f y := fun h => hnp (allHomogeneous_imp f h)
  obtain ⟨x, hx⟩ := not_forall.mp hnall
  exact hnd (brute_free gen hα (privilegedDS f x hx))

/-- **REAL — the bottom link from the primitive.** Under Privation + Predication on the ambient (GPN-strong
via `Q1`), with `G` generated from the ambient and the homogeneity discrimination underived, the dynamics
has no privileged point. The arbitrary `source` lift is gone — its role is taken by the general
posteriority law `GeneratedFrom` + the sharp residual `hnd`. -/
theorem noPrivilegedPoint_of_gpnStrong {G : Type u} [AddCommGroup G] (f : G → G)
    {α : Type u} (gen : GeneratedFrom α G) (priv : Privation α) (pred : Predication α)
    (hnd : ¬ gen.Derived (homogeneityPredicate f)) :
    NoPrivilegedPoint f :=
  noPrivilegedPoint_of_generated f gen (Q1 α priv pred) hnd

/-! ## §2 — the chain, formalized to the primitive -/

/-- **REAL — linearity forced from the primitive.** Composing the (now native) bottom link with
`homogeneous_fixing_origin_is_additive`: under Privation + Predication, `G` generated from the ambient,
the homogeneity discrimination underived, and the fixed prior `∅` (`f 0 = 0`), the generative dynamics is
a group homomorphism — LINEAR. The rate chain bottoms out at the single Predication primitive, the bottom
link native rather than imported. -/
theorem linearity_forced_from_primitive {G : Type u} [AddCommGroup G] (f : G → G)
    {α : Type u} (gen : GeneratedFrom α G) (priv : Privation α) (pred : Predication α)
    (hnd : ¬ gen.Derived (homogeneityPredicate f)) (h0 : f 0 = 0) :
    ∀ x y : G, f (x + y) = f x + f y :=
  homogeneous_fixing_origin_is_additive f
    (noPrivilegedPoint_of_gpnStrong f gen priv pred hnd) h0

/-! ## R-α verification

1. **§0 REAL (0-sorry).** `homogeneityPredicate` (a privileged point AS a distinguishing structure on the
   arena), `homogeneityPredicate_zero` (the origin is the derived `yes_witness`), `allHomogeneous_imp`
   (all-homogeneous ⇒ no privileged point), `privilegedDS` (the packaging).

2. **§1 REAL (0-sorry) — anti-pattern discharged.** `noPrivilegedPoint_of_generated` /
   `noPrivilegedPoint_of_gpnStrong`: the bottom link now rests on the PROPAGATED GPN-strong
   (`GPNStrongPropagation.brute_free` — emptiness-of-underived-structure reaches the generated arena), NOT
   on the arbitrary `source : ¬NoPrivilegedPoint f → DistinguishingStructure α` lift (uninhabitable
   codomain ⇒ secretly circular). The arena-posteriority `GeneratedFrom α G` is the general reusable law;
   `hnd` is the sharp honest residual ("the homogeneity discrimination is underived").

3. **§2 REAL (0-sorry).** `linearity_forced_from_primitive`: bottom link ∘ homogeneous-fixing-origin ⇒
   linear. The rate chain is theorems to the Predication primitive, the bottom link native.

4. **What remains, honestly.** Two genuine, non-imported residuals: the Predication primitive itself
   (Q1's thesis — where RET bottoms out by design) and `hnd` (that position-dependence is not a *derived*
   discrimination of the arena). Both are RET-native statements; neither is a bridge into the empty
   ambient. The same discharge applies to `Move4Localization.toDistinguishingStructure` (same shape).

5. **Scope.** 0-sorry; advances the *honest framing* (native bottom link), not a new floor.
-/

#print axioms homogeneityPredicate_zero
#print axioms allHomogeneous_imp
#print axioms noPrivilegedPoint_of_generated
#print axioms noPrivilegedPoint_of_gpnStrong
#print axioms linearity_forced_from_primitive

end RET.Convergence.GenerativeBottomLink
