/-
Copyright (c) 2026 RET program. GPL-3.0.

# GenerativeLinearityForcing — a self-map with position-independent increments that fixes the origin
  is additive: the linearity of the L2 associative flow

## What the theorem constrains

`homogeneous_fixing_origin_is_additive`: a self-map of an abelian group whose increment `f(x+a) − f(x)`
depends only on the step `a` (`NoPrivilegedPoint`) and which fixes `0` is a group homomorphism, and it
respects the integer action (`homogeneous_fixing_origin_nsmul`). Assembled as
`linearity_forced_by_no_privileged_point`.

This constrains the **L2 associative flow** — the `SL₂(ℤ)` arena and its hyperbolic element, which
`TraceScalingAsHopfReturn` places at the gluing floor (ℍ, ν), associative and trace-preserving.
Generation is past that floor: an additive map on the two-register lattice is determined by its two
generator values (`ArenaIsTheTwoRegisterLattice.determined_by_the_generators`), while the octonionic
associator is not a function of its first two arguments
(`GenerationIsNotLinear.the_associator_is_not_determined_by_the_first_two`, cited by name since
importing it would cycle), and the generative coupling's own face satisfies no linear multiplier
(`CouplingLegsAndAmbientFaces.the_generators_face_is_not_linear`).

## The two hypotheses are theorems about the shipped faces

`TheShippedDynamicsHasNoPrivilegedPoint` (cited by name) discharges both hypotheses of
`homogeneous_fixing_origin_is_additive` from the shipped faces' own multiplier laws: a multiplier map's
increments are base-point-independent, and the origin it fixes is the weld, the return's own image.

The chain to the rate: linearity (here) ⇒ toral automorphism (`ArenaIsTheTwoRegisterLattice`) ⇒ minimal trace `3` (`RadialBinaryCollapseIsTheTraceBoundary`) ⇒ `φ²` minimal
spectral radius (`GenerativeRateMinimality`) ⇒ `λ₀ = 2 log φ`.

0-sorry; no `native_decide`.
-/

import Mathlib.Algebra.Group.Basic

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.GenerativeLinearityForcing

variable {G : Type*} [AddCommGroup G]

/-! ## §1 — Homogeneity = no privileged point -/

/-- **No privileged point (homogeneity).** The increment of `f` from base point `x`
by step `a` differs from `f x` by an amount `φ a` depending ONLY on the step `a`,
never on the base point `x`: the map's increments distinguish no point. -/
def NoPrivilegedPoint (f : G → G) : Prop :=
  ∃ φ : G → G, ∀ x a : G, f (x + a) = f x + φ a

/-! ## §2 — Homogeneity + origin-fixed ⇒ LINEAR (the forcing) -/

/-- **F — the linearity forcing.** A self-map with no privileged point
(homogeneous increments) that fixes the origin (`f 0 = 0`)
is ADDITIVE — a group homomorphism. Linear. (Setting `x = 0` shows the step-map
`φ` must equal `f` itself; the homogeneity relation then IS additivity.) -/
theorem homogeneous_fixing_origin_is_additive (f : G → G)
    (hhom : NoPrivilegedPoint f) (h0 : f 0 = 0) :
    ∀ x y : G, f (x + y) = f x + f y := by
  obtain ⟨φ, hf⟩ := hhom
  -- the step-map φ equals f (evaluate the homogeneity at base point 0)
  have hφ : ∀ a, φ a = f a := by
    intro a
    have h := hf 0 a
    rw [zero_add, h0, zero_add] at h
    exact h.symm
  intro x y
  rw [hf x y, hφ y]

/-- **F.** Consequently `f` respects the natural-number action: `f (n • x) = n • f x`. -/
theorem homogeneous_fixing_origin_nsmul (f : G → G)
    (hhom : NoPrivilegedPoint f) (h0 : f 0 = 0) (n : ℕ) (x : G) :
    f (n • x) = n • f x := by
  have hadd := homogeneous_fixing_origin_is_additive f hhom h0
  induction n with
  | zero => simp [h0]
  | succ k ih => rw [succ_nsmul, succ_nsmul, hadd, ih]

/-! ## §3 — The forcing, assembled -/

/-- **F (assembled).** No privileged point (homogeneity) plus a fixed origin (`f 0 = 0`) make the
map a group homomorphism respecting the natural-number action. -/
theorem linearity_forced_by_no_privileged_point (f : G → G)
    (hhom : NoPrivilegedPoint f) (h0 : f 0 = 0) :
    (∀ x y : G, f (x + y) = f x + f y) ∧ (∀ (n : ℕ) (x : G), f (n • x) = n • f x) :=
  ⟨homogeneous_fixing_origin_is_additive f hhom h0,
   homogeneous_fixing_origin_nsmul f hhom h0⟩

#print axioms homogeneous_fixing_origin_is_additive
#print axioms linearity_forced_by_no_privileged_point

end RET.Convergence.GenerativeLinearityForcing
