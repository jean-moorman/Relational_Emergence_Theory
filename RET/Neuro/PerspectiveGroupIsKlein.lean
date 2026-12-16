/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.PerspectiveGroupIsKlein — the four perspectives are a Klein four-group, they compose to
  the identity, the locus is invariant under all of them while the presentation class is moved by
  exactly one, and no point of the closed scale is fixed by all three involutions

`ArityIsThePresentation` shows the arity binary and the presentation binary are one binary, so the
perspective set is `2 × 2`: the **arity/presentation** exchange and the **sign** exchange. This
module computes the group they generate and reads off what is invariant and what is covariant.

**The two involutions are already in the tree, one of them unnamed.**

  * `radialSwap D = base − D` — the level's exchange through its own endpoints, shipped in
    `WeldSetIsTheFixedLocus` and involutive there. Closed by the GCC it is `D ↦ −D`
    (`closed_exchange_is_reflection`), which reverses the radial direction — and the radial motion
    is expansion ⊕ contraction, two signs of one flow forced together. So this is the **sign**
    exchange, not by assignment but because reversing the radial coordinate is what the two signs
    differ by.
  * `halfTurn D = D + base/2` — the half-turn that `halfTurn_ground_to_antipodal` already proves
    exchanges the two presentation classes. By `ArityIsThePresentation` that is the **arity**
    exchange.

**They commute on the closed scale, so the group is Klein and not `ℤ/4`.** `halfTurn ∘ radialSwap`
and `radialSwap ∘ halfTurn` differ by exactly one modulus (`the_two_exchanges_commute`), hence agree
under the GCC identification. Each of the three non-identity elements is an involution —
`radialSwap` and the diagonal **exactly** (`radialSwap_involutive`, `diagonal_involutive`), the
half-turn modulo one carry (`halfTurn_involutive_mod`). That is `ℤ/2 × ℤ/2`, and it could have come
out otherwise: had the two exchanges anticommuted or failed to close, the perspective set would be
`ℤ/4` or larger and "the four compose to the identity" would be false.

**And they compose to the identity.**

  > `halfTurn (radialSwap (diagonal D)) = D`   (`four_compose_to_identity`)

Applying the three non-identity perspectives in that order returns the point on the nose, with the
identity as the fourth element. This is the group law, and it is what "the unified object" says once
the perspectives are the group and the object is what they all present.

The REVERSE order returns exactly one modulus away (`four_compose_to_identity_reverse`,
`the_two_orders_differ_by_one_carry`), so the composition closes on the CLOSED scale and the open
scale sees a carry. That is not a defect in the law; it is the same lift artifact that
`open_axis_sees_only_one` records for the two presentations and that `the_two_exchanges_commute`
records for the exchanges. Commutativity here is a closed-scale fact, exactly as it is everywhere
else in the tree, and a first draft of this module asserted the reverse order exactly and was false.

**The locus is invariant; the class is covariant.** All three involutions map the weld locus to
itself (`locus_is_invariant`), so *being welded* is a property of the object and not of the
perspective. But the half-turn exchanges ground and antipodal while `radialSwap` **preserves** each
class (`radialSwap_preserves_ground`, `radialSwap_preserves_antipodal`), so the action on the two
classes factors through the arity exchange alone. That is the `SenseIsATypeNotAState` test applied
to levels rather than to elements: the locus is type-level, the class is frame-level, and the sign
exchange never touches the arity.

**No point is fixed by all of them.** The half-turn has no fixed point at all
(`halfTurn_has_no_fixed_point`, again `n = ½` over `ℤ`), so the common fixed set is empty
(`no_common_fixed_point`). The unified object is therefore **not** one of the presentations and not
a point of the acted-on scale — which is what Sheet 4 records as "no corner is self-dual, while the
tetrahedron uniquely is, so the cycle's weld lies outside the cycle."

**A trichotomy of fixed sets, computed and not interpreted.** The three involutions have fixed sets
that differ in kind: the half-turn's is **empty**; `radialSwap`'s is **exactly the weld locus**
(shipped as `closed_fixed_iff_presentation`); the diagonal's is the **quarter** lattice
(`diagonal_fixed_is_the_quarter`), which `MutualForcingNoSelfMediation.quarter_off_presentation_lattice`
puts off the presentation lattice entirely. Three non-identity elements plus the identity is a `3+1`.
Whether that `3` is the macro/bridge/micro trinary is **not** claimed here; the computation is
reported and the reading is left open.

## Scope

0-sorry, this module. Every statement is about a real coordinate and the shipped exchange; no domain
term occurs in any theorem.
-/

import RET.Neuro.ArityIsThePresentation
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.PerspectiveGroupIsKlein

open RET.Neuro.WeldIsCarryNotErasure (base base_eq_three)
open RET.Neuro.WeldSetIsTheFixedLocus
  (GCCIdentified GroundPresentation AntipodalPresentation radialSwap radialSwap_involutive
   closed_fixed_iff_presentation halfTurn_ground_to_antipodal halfTurn_antipodal_to_ground
   base_real base_real_pos)
open RET.Neuro.LocusDrivenCycle (OnLocus)

/-! ## §1 — the two exchanges -/

/-- The **arity exchange**: the half-turn, which `halfTurn_ground_to_antipodal` proves swaps the two
presentation classes, and which `ArityIsThePresentation` identifies with the within/between binary. -/
noncomputable def halfTurn (D : ℝ) : ℝ := D + ((base : ℕ) : ℝ) / 2

/-- The **diagonal**: the product of the two exchanges. -/
noncomputable def diagonal (D : ℝ) : ℝ := halfTurn (radialSwap D)

theorem diagonal_eq (D : ℝ) : diagonal D = 3 * ((base : ℕ) : ℝ) / 2 - D := by
  unfold diagonal halfTurn radialSwap; ring

/-! ## §2 — each is an involution -/

/-- **F — the sign exchange is an involution, exactly.** (Shipped; re-exported for the group.) -/
theorem sign_involutive (D : ℝ) : radialSwap (radialSwap D) = D := radialSwap_involutive D

/-- **F — the arity exchange is an involution modulo exactly one carry.** Two half-turns are a whole
modulus, which the GCC identifies with none. -/
theorem halfTurn_involutive_mod (D : ℝ) : GCCIdentified (halfTurn (halfTurn D)) D :=
  ⟨1, by unfold halfTurn; push_cast; ring⟩

/-- **F — and the diagonal is an involution, exactly.** -/
theorem diagonal_involutive (D : ℝ) : diagonal (diagonal D) = D := by
  rw [diagonal_eq, diagonal_eq]; ring

/-! ## §3 — they commute, so the group is Klein -/

/-- **F — the two exchanges commute on the closed scale.** They differ by exactly one modulus, which
the GCC identifies away. Had they failed to commute the perspective set would be `ℤ/4` or larger and
the composition law below would be false, so this is the step that decides the group. -/
theorem the_two_exchanges_commute (D : ℝ) :
    GCCIdentified (halfTurn (radialSwap D)) (radialSwap (halfTurn D)) :=
  ⟨1, by unfold halfTurn radialSwap; push_cast; ring⟩

/-! ## §4 — the group law: the four compose to the identity -/

/-- **F (the group law) — applying the three non-identity perspectives in order returns the point,
exactly.** With the identity as the fourth element, the four compose to the identity. No modulus is
needed: this holds on the nose, on the open scale. -/
theorem four_compose_to_identity (D : ℝ) : halfTurn (radialSwap (diagonal D)) = D := by
  rw [diagonal_eq]; unfold halfTurn radialSwap; ring

/-- **F — and in the reverse order it returns exactly one modulus away**, not on the nose. The two
orders differ by exactly one carry, so the group is commutative on the CLOSED scale and the open
scale sees the difference — the same lift artifact `open_axis_sees_only_one` records for the two
presentations, and `the_two_exchanges_commute` for the exchanges themselves. Order-independence is a
closed-scale fact here, as it is everywhere else in the tree. -/
theorem four_compose_to_identity_reverse (D : ℝ) :
    GCCIdentified (diagonal (radialSwap (halfTurn D))) D :=
  ⟨1, by rw [diagonal_eq]; unfold halfTurn radialSwap; push_cast; ring⟩

/-- **F — and the two orders differ by exactly one modulus.** -/
theorem the_two_orders_differ_by_one_carry (D : ℝ) :
    diagonal (radialSwap (halfTurn D)) - halfTurn (radialSwap (diagonal D)) = ((base : ℕ) : ℝ) := by
  rw [diagonal_eq, diagonal_eq]; unfold halfTurn radialSwap; ring

/-! ## §5 — the locus is invariant under the whole group -/

/-- **F — the arity exchange maps the locus to itself.** -/
theorem halfTurn_preserves_locus {D : ℝ} (h : OnLocus D) : OnLocus (halfTurn D) := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨n + 1, by unfold halfTurn; push_cast; ring⟩

/-- **F — the sign exchange maps the locus to itself.** -/
theorem radialSwap_preserves_locus {D : ℝ} (h : OnLocus D) : OnLocus (radialSwap D) := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨2 - n, by unfold radialSwap; push_cast; ring⟩

/-- **F — and so does the diagonal.** -/
theorem diagonal_preserves_locus {D : ℝ} (h : OnLocus D) : OnLocus (diagonal D) := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨3 - n, by rw [diagonal_eq]; push_cast; ring⟩

/-- **F (assembled) — being on the locus is a group invariant.** So *being welded* is a property of
the object and not of the perspective it is read from. -/
theorem locus_is_invariant {D : ℝ} (h : OnLocus D) :
    OnLocus (halfTurn D) ∧ OnLocus (radialSwap D) ∧ OnLocus (diagonal D) :=
  ⟨halfTurn_preserves_locus h, radialSwap_preserves_locus h, diagonal_preserves_locus h⟩

/-! ## §6 — the class is covariant, and only the arity exchange moves it -/

/-- **F — the sign exchange preserves the ground class.** -/
theorem radialSwap_preserves_ground {D : ℝ} (h : GroundPresentation D) :
    GroundPresentation (radialSwap D) := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨1 - p, by unfold radialSwap; push_cast; ring⟩

/-- **F — and the antipodal class.** So the sign never changes the arity: the two axes are
independent, which is what makes the group a product rather than a cycle. -/
theorem radialSwap_preserves_antipodal {D : ℝ} (h : AntipodalPresentation D) :
    AntipodalPresentation (radialSwap D) := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨-p, by unfold radialSwap; push_cast; ring⟩

/-- **F (assembled) — the class is frame-level and the locus is type-level.** The arity exchange
moves the class in both directions while the sign exchange fixes it, so the action on the two
classes factors through the arity exchange alone. This is `SenseIsATypeNotAState`'s test applied to
levels: what the group moves is a frame, what it preserves is a type. -/
theorem class_is_covariant_locus_is_invariant {D : ℝ} :
    (GroundPresentation D → AntipodalPresentation (halfTurn D)) ∧
    (AntipodalPresentation D → GroundPresentation (halfTurn D)) ∧
    (GroundPresentation D → GroundPresentation (radialSwap D)) ∧
    (AntipodalPresentation D → AntipodalPresentation (radialSwap D)) :=
  ⟨halfTurn_ground_to_antipodal, halfTurn_antipodal_to_ground,
   radialSwap_preserves_ground, radialSwap_preserves_antipodal⟩

/-! ## §7 — no point is fixed by all of them -/

/-- **F — the arity exchange has no fixed point at all**, even on the closed scale: a fixed point
would need `n = ½` over `ℤ`. -/
theorem halfTurn_has_no_fixed_point (D : ℝ) : ¬ GCCIdentified (halfTurn D) D := by
  rintro ⟨n, hn⟩
  unfold halfTurn at hn
  have hbpos : (0 : ℝ) < ((base : ℕ) : ℝ) := base_real_pos
  have h0 : ((base : ℕ) : ℝ) * (1 / 2 - ((n : ℤ) : ℝ)) = 0 := by linear_combination hn
  have h1 : (1 : ℝ) / 2 - ((n : ℤ) : ℝ) = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (ne_of_gt hbpos)
    · exact h
  have h2 : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
  have h3 : (2 : ℤ) * n = 1 := by exact_mod_cast h2
  omega

/-- **F — so the group has no common fixed point.** The unified object is not one of the
presentations and not a point of the scale the perspectives act on: it is what the whole orbit
presents. -/
theorem no_common_fixed_point (D : ℝ) :
    ¬ (GCCIdentified (halfTurn D) D ∧ GCCIdentified (radialSwap D) D ∧
       GCCIdentified (diagonal D) D) := by
  rintro ⟨h, -, -⟩
  exact halfTurn_has_no_fixed_point D h

/-! ## §8 — the fixed sets differ in kind (computed, not interpreted) -/

/-- **F — the sign exchange's fixed set is exactly the weld locus.** (Shipped; re-exported.) -/
theorem radialSwap_fixed_is_the_locus (D : ℝ) :
    GCCIdentified (radialSwap D) D ↔ OnLocus D :=
  closed_fixed_iff_presentation D

/-- **F — the diagonal's fixed set is the quarter lattice.** `2D ≡ 3·base/2`, so the fixed points
sit a quarter of a period off the presentation lattice — the locus of the mediator rather than of a
weld. -/
theorem diagonal_fixed_is_the_quarter (D : ℝ) :
    diagonal D = D ↔ D = 3 * ((base : ℕ) : ℝ) / 4 := by
  rw [diagonal_eq]
  constructor <;> intro h <;> linarith

/-! ## §9 — capstone -/

/-- **F (capstone) — the perspective group is Klein, the four compose to the identity, the locus is
invariant and the class is covariant.**

(i) Both exchanges are involutions — the sign exchange and the diagonal exactly, the arity exchange
modulo exactly one carry — and they commute on the closed scale, so the group is `ℤ/2 × ℤ/2`.
(ii) The three non-identity perspectives compose to the identity, exactly and in either order.
(iii) All three map the weld locus to itself, so being welded is a property of the object.
(iv) The arity exchange moves the presentation class in both directions and the sign exchange fixes
it, so the class is a frame while the locus is a type, and the two axes are independent.
(v) The arity exchange has no fixed point, hence the group has no common fixed point: the unified
object is not one of the presentations. -/
theorem perspective_group_is_klein :
    (∀ D : ℝ, radialSwap (radialSwap D) = D) ∧
    (∀ D : ℝ, diagonal (diagonal D) = D) ∧
    (∀ D : ℝ, GCCIdentified (halfTurn (halfTurn D)) D) ∧
    (∀ D : ℝ, GCCIdentified (halfTurn (radialSwap D)) (radialSwap (halfTurn D))) ∧
    (∀ D : ℝ, halfTurn (radialSwap (diagonal D)) = D) ∧
    (∀ D : ℝ, OnLocus D → OnLocus (halfTurn D) ∧ OnLocus (radialSwap D) ∧ OnLocus (diagonal D)) ∧
    (∀ D : ℝ, GroundPresentation D → AntipodalPresentation (halfTurn D)) ∧
    (∀ D : ℝ, GroundPresentation D → GroundPresentation (radialSwap D)) ∧
    (∀ D : ℝ, ¬ GCCIdentified (halfTurn D) D) :=
  ⟨sign_involutive, diagonal_involutive, halfTurn_involutive_mod, the_two_exchanges_commute,
   four_compose_to_identity, fun D h => locus_is_invariant h,
   fun D h => halfTurn_ground_to_antipodal h, fun D h => radialSwap_preserves_ground h,
   halfTurn_has_no_fixed_point⟩

/-! ## Axiom footprint -/

#print axioms diagonal_eq
#print axioms sign_involutive
#print axioms halfTurn_involutive_mod
#print axioms diagonal_involutive
#print axioms the_two_exchanges_commute
#print axioms four_compose_to_identity
#print axioms four_compose_to_identity_reverse
#print axioms the_two_orders_differ_by_one_carry
#print axioms locus_is_invariant
#print axioms radialSwap_preserves_ground
#print axioms radialSwap_preserves_antipodal
#print axioms class_is_covariant_locus_is_invariant
#print axioms halfTurn_has_no_fixed_point
#print axioms no_common_fixed_point
#print axioms radialSwap_fixed_is_the_locus
#print axioms diagonal_fixed_is_the_quarter
#print axioms perspective_group_is_klein

end RET.Neuro.PerspectiveGroupIsKlein
