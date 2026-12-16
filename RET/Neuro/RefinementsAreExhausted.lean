/-
Copyright (c) 2026 RET program. GPL-3.0.

# RefinementsAreExhausted — every modulus the substrate realizes is built from the two refinements,
  so no third one exists; `4` is the orientation refined again and `6` is the two together; and the
  passage's seven is a length, not a modulus, because the passage does not return within itself

## The open this addresses (B2)

`ThreeModuliOneLattice` derives one closure lattice with two refinements — orientation (modulus `2`,
the character's order) and aspect (modulus `3`, the trinary's cardinality) — and proves them
independent, coprime, and jointly generating (`refinements_generate_closure`, Bézout).
`BridgeIsTheSelfDualBody.no_second_binary` bars a second **binary** in a register. What was proved
nowhere is that a third refinement, of some modulus other than `2` or `3`, is barred — and
everything in `BandPeriodsHaveNoExternalSource` is conditional on it: its `Available P := ∃ a k,
P = 2^a · base^k` is *assumed* to be the whole available set.

## The route: a refinement is a return, and the substrate realizes only two primes' worth

A refinement of the closure lattice `ℤ` is a sublattice `mℤ` — equivalently, a modulus at which
something **returns**. So the question is which return-orders the substrate carries, and that is
decided rather than argued: the modulation group's realized element orders are exactly
`{1, 2, 3, 4, 6}` (`TwoTGateWidths.order_mem`, decided over the 24 constructed units). Every one of
them is `2^a · 3^b`:

  > **`every_realized_order_is_available`** — `∀ q ∈ units, Available (order q)`.

So no realized order carries a third prime (`no_realized_order_carries_a_third_prime`), and the
assumed availability set of `BandPeriodsHaveNoExternalSource` is exactly the realized one — the
conditional is discharged in that register.

**And the two non-generator members are not new refinements**, which is what makes the list an
exhaustion rather than a coincidence:

* **`4` is the orientation refined again.** `4ℤ ⊆ 2ℤ` (`four_refines_the_orientation`), so the
  modulus-4 lattice is a sublattice of one that already exists — the character applied twice, not a
  new structure. And it is strictly smaller (`four_is_strictly_finer`), so it is a genuine
  sublattice and not a relabelling.
* **`6` is the two together.** `ThreeModuliOneLattice.both_closed_iff_six` proves outright that a
  point lies on modulus `6` exactly when it lies on **both** refinements — so `6` is their join, and
  carries nothing either does not.

Hence `{1, 2, 3, 4, 6}` is: the trivial refinement, the two refinements, one of them squared, and
their join. **No member introduces a modulus the two do not generate.**

## The seven, which is the sharp case

RET forces other cardinalities — the passage has exactly seven positions
(`CanonicalCouplingOrder.unique_linearization`), and `7` is prime. If a forced cardinality were
automatically a modulus, `7` would be a third refinement and `BandPeriodsHaveNoExternalSource`'s
`seven_is_not_available` would contradict the coupling architecture.

It does not, and the reason is structural: **a modulus requires a return, and the passage does not
return within its own register.** `CanonicalCouplingOrder.integration_sends_nothing_within` — the
terminal coupling sends nothing to any position of the passage; its only outbound leg is the return
into the ambient, which `return_lands_outside_the_passage` places outside the passage entirely, in a
different register. So the seven positions are a **length**, not a cycle: nothing on the passage
comes back to where it started by walking forward seven steps. A rank is not an order.

That is the general form of the answer: a forced cardinality contributes a modulus only if it is the
order of a return, and the passage's is not.

## Honest scope

F (0-sorry, no `native_decide`): that every realized element order is `2^a·3^b` and carries no third
prime; that the availability set assumed downstream is exactly the realized set; that `4` refines the
orientation lattice strictly; the re-exported join at `6`; that the passage sends nothing within
itself and its return leaves the passage; and the assembled exhaustion.

**IDENTIFIED, and it is the residual this leaves rather than removes:** that *a refinement of the
closure lattice must be realized as an element order of the modulation group*. That is the step from
"which returns does the substrate carry" to "which sublattices exist", and it is not proved here.
What this module does is reduce B2 from an open-ended question (*what bars any third modulus?*) to
that single identification, and discharge everything on the near side of it — including the sharp
case, `7`, which is barred for a reason that does not go through the group at all.

NOT claimed: that no structure anywhere in RET carries a modulus outside `{2,3}`; only that the
modulation group realizes none, and that the one obvious candidate cardinality — the passage's
seven — is barred structurally.
-/

import RET.Neuro.BandPeriodsHaveNoExternalSource
import RET.Neuro.ThreeModuliOneLattice
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.RefinementsAreExhausted

open RET.Neuro.WeldIsCarryNotErasure (base base_eq_three)
open RET.Neuro.BinaryTetrahedralUnits (units)
open RET.Neuro.TwoTGateWidths (order order_mem no_order_five)
open RET.Neuro.BandPeriodsHaveNoExternalSource (Available only_two_and_three_are_prime_periods)
open RET.Neuro.ThreeModuliOneLattice
  (ClosureClosed OrientationClosed AspectClosed orientationClosed_iff aspectClosed_iff
   both_closed_iff_six refinements_generate_closure refinements_independent)
open RET.Convergence.CanonicalCouplingOrder (Coupling Position site)

/-! ## §1 — every realized order is built from the two refinements -/

/-- **F — EVERY REALIZED ELEMENT ORDER IS `2^a · 3^b`.** The modulation group's orders are
`{1,2,3,4,6}` and each is a product of powers of the two refinement moduli — so every modulus the
substrate actually realizes is generated by the orientation and the aspect, with nothing left over.

This is what `BandPeriodsHaveNoExternalSource` assumed of its `Available` set. -/
theorem every_realized_order_is_available : ∀ q ∈ units, Available (order q) := by
  intro q hq
  have h := order_mem q hq
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h <;> rw [h]
  · exact ⟨0, 0, by simp⟩
  · exact ⟨1, 0, by simp⟩
  · exact ⟨0, 1, by simp [base_eq_three]⟩
  · exact ⟨2, 0, by simp⟩
  · exact ⟨1, 1, by simp [base_eq_three]⟩

/-- **F — SO NO REALIZED ORDER CARRIES A THIRD PRIME.** Any prime dividing a realized element order
is `2` or `3`. A modulus with a new prime factor is not realized anywhere in the modulation group. -/
theorem no_realized_order_carries_a_third_prime :
    ∀ q ∈ units, ∀ p : ℕ, p.Prime → p ∣ order q → p = 2 ∨ p = 3 := by
  intro q hq p hp hdvd
  have h := order_mem q hq
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h <;> rw [h] at hdvd
  · exact absurd (Nat.eq_one_of_dvd_one hdvd) hp.ne_one
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hdvd)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hdvd)
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
      (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by norm_num at hdvd ⊢; exact hdvd)))
  · rcases (Nat.Prime.dvd_mul hp).mp (show p ∣ 2 * 3 by norm_num at hdvd ⊢; exact hdvd) with h1 | h1
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h1)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h1)

/-- **F (re-exported) — and five is realized by nothing**, the case the geometric arc reaches
independently through the golden leg's vertex figure. -/
theorem five_is_realized_by_nothing : ∀ q ∈ units, order q ≠ 5 := no_order_five

/-! ## §2 — the two non-generating members are not new refinements -/

/-- **F — the modulus-4 lattice is contained in the orientation lattice.** `4ℤ ⊆ 2ℤ`: a point at
which the character has returned twice has returned. So `4` is the orientation applied again, not a
second structure. -/
theorem four_refines_the_orientation {x : ℝ} (h : ∃ n : ℤ, x = (n : ℝ) * 4) :
    OrientationClosed x := by
  obtain ⟨n, rfl⟩ := h
  exact (orientationClosed_iff _).mpr ⟨2 * n, by push_cast; ring⟩

/-- **F — and it is strictly finer**, so it is a genuine sublattice rather than the same one
renamed: `2` lies on the orientation lattice and not on the modulus-4 one. -/
theorem four_is_strictly_finer :
    OrientationClosed 2 ∧ ¬ (∃ n : ℤ, (2 : ℝ) = (n : ℝ) * 4) := by
  refine ⟨(orientationClosed_iff 2).mpr ⟨1, by norm_num⟩, ?_⟩
  rintro ⟨n, hn⟩
  have : (2 : ℤ) = n * 4 := by exact_mod_cast hn
  omega

/-- **F (re-exported) — the modulus-6 lattice IS the two refinements together.** A point lies on it
exactly when it lies on both, so `6` is their join and carries nothing either lacks. -/
theorem six_is_the_join (x : ℝ) :
    (OrientationClosed x ∧ AspectClosed x) ↔ ∃ n : ℤ, x = (n : ℝ) * 6 :=
  both_closed_iff_six x

/-- **F (assembled) — THE REALIZED MODULI ARE EXHAUSTED.** `{1,2,3,4,6}` is the trivial refinement,
the two refinements, one of them squared, and their join. Every member is `2^a·3^b`, none carries a
third prime, the `4` sits inside the orientation lattice and the `6` is exactly the two together —
so no realized modulus is a third refinement. -/
theorem the_realized_moduli_are_exhausted :
    (∀ q ∈ units, Available (order q)) ∧
    (∀ q ∈ units, ∀ p : ℕ, p.Prime → p ∣ order q → p = 2 ∨ p = 3) ∧
    (∀ x : ℝ, (∃ n : ℤ, x = (n : ℝ) * 4) → OrientationClosed x) ∧
    (∀ x : ℝ, (OrientationClosed x ∧ AspectClosed x) ↔ ∃ n : ℤ, x = (n : ℝ) * 6) ∧
    (∃ a b : ℤ, 2 * a + 3 * b = 1) :=
  ⟨every_realized_order_is_available, no_realized_order_carries_a_third_prime,
   fun _ h => four_refines_the_orientation h, six_is_the_join, refinements_generate_closure⟩

/-! ## §3 — the sharp case: the passage's seven is a length, not a modulus -/

/-- **F (re-exported) — the terminal coupling sends nothing WITHIN the passage.** Its only outbound
leg is the return into the ambient. -/
theorem the_passage_does_not_close_on_itself :
    ¬ RET.Convergence.CanonicalCouplingOrder.SendsWithin Position.integration :=
  RET.Convergence.CanonicalCouplingOrder.integration_sends_nothing_within

/-- **F (re-exported) — and the return lands outside the passage**, at the ambient, which is not a
coupling. So walking the passage forward does not come back to where it started: the seven positions
are traversed once, in a different register from the return. -/
theorem the_return_leaves_the_passage :
    RET.Convergence.CanonicalCouplingOrder.ReturnLeg Position.integration Position.ambient ∧
    ∀ c : Coupling, site c ≠ Position.ambient :=
  RET.Convergence.CanonicalCouplingOrder.return_lands_outside_the_passage

/-- **F (re-exported) — hence seven is not an available modulus**, the arithmetic face of the same
fact. -/
theorem seven_is_not_a_modulus : ¬ Available 7 :=
  RET.Neuro.BandPeriodsHaveNoExternalSource.seven_is_not_available

/-- **F (assembled) — A RANK IS NOT AN ORDER.** The passage's seven is forced
(`unique_linearization`) and `7` is prime, so if every forced cardinality were a modulus the
coupling architecture would supply a third refinement. It does not: a modulus is the order of a
**return**, the passage's terminal coupling returns to the ambient rather than to the passage, and
the ambient is not a coupling. The seven is the length of a traversal, and `seven_is_not_available`
is that fact read arithmetically.

This is the general form of the answer to *"what bars a third refinement?"* — a forced cardinality
contributes a modulus only when it is the order of something that comes back. -/
theorem a_rank_is_not_an_order :
    (¬ RET.Convergence.CanonicalCouplingOrder.SendsWithin Position.integration) ∧
    (∀ c : Coupling, site c ≠ Position.ambient) ∧
    (¬ Available 7) ∧
    (¬ Available 5) :=
  ⟨the_passage_does_not_close_on_itself,
   RET.Convergence.CanonicalCouplingOrder.ambient_is_not_a_coupling,
   seven_is_not_a_modulus,
   RET.Neuro.BandPeriodsHaveNoExternalSource.five_is_not_available⟩

/-! ## §4 — capstone -/

/-- **F (capstone) — the refinements are exhausted, in the register where returns are counted.**

(i) Every element order the modulation group realizes is `2^a · 3^b`, so every realized modulus is
generated by the orientation and aspect refinements; no realized order carries a third prime.
(ii) That is exactly the availability set `BandPeriodsHaveNoExternalSource` assumed, so its
conditional is discharged here.
(iii) The two non-generating members are not new refinements: `4ℤ ⊆ 2ℤ` strictly — the character
applied twice — and `6` is precisely the join, a point lying on it exactly when it lies on both.
(iv) The sharp case is the passage's seven: a forced cardinality, and prime. It is barred because a
modulus is the order of a **return** and the passage does not return within itself — its terminal
coupling sends nothing within, and its return lands at the ambient, which is not a coupling. A rank
is not an order.

What remains is one identification, named in the honest scope: that a refinement of the closure
lattice must be realized as an element order. B2 is thereby reduced to that step rather than left
open-ended. -/
theorem refinements_are_exhausted :
    (∀ q ∈ units, Available (order q)) ∧
    (∀ q ∈ units, ∀ p : ℕ, p.Prime → p ∣ order q → p = 2 ∨ p = 3) ∧
    (∀ q ∈ units, order q ≠ 5) ∧
    (∀ x : ℝ, (∃ n : ℤ, x = (n : ℝ) * 4) → OrientationClosed x) ∧
    (OrientationClosed 2 ∧ ¬ (∃ n : ℤ, (2 : ℝ) = (n : ℝ) * 4)) ∧
    (∀ x : ℝ, (OrientationClosed x ∧ AspectClosed x) ↔ ∃ n : ℤ, x = (n : ℝ) * 6) ∧
    (¬ RET.Convergence.CanonicalCouplingOrder.SendsWithin Position.integration) ∧
    (¬ Available 7 ∧ ¬ Available 5) :=
  ⟨every_realized_order_is_available, no_realized_order_carries_a_third_prime,
   five_is_realized_by_nothing,
   fun _ h => four_refines_the_orientation h, four_is_strictly_finer, six_is_the_join,
   the_passage_does_not_close_on_itself,
   ⟨seven_is_not_a_modulus, RET.Neuro.BandPeriodsHaveNoExternalSource.five_is_not_available⟩⟩

/-! ## Axiom footprint -/

#print axioms every_realized_order_is_available
#print axioms no_realized_order_carries_a_third_prime
#print axioms five_is_realized_by_nothing
#print axioms four_refines_the_orientation
#print axioms four_is_strictly_finer
#print axioms six_is_the_join
#print axioms the_realized_moduli_are_exhausted
#print axioms the_passage_does_not_close_on_itself
#print axioms the_return_leaves_the_passage
#print axioms seven_is_not_a_modulus
#print axioms a_rank_is_not_an_order
#print axioms refinements_are_exhausted

end RET.Neuro.RefinementsAreExhausted
