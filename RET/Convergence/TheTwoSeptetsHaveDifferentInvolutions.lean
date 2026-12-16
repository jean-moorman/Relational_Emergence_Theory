/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheTwoSeptetsHaveDifferentInvolutions — the coupling septet's reversal fixes ONE position and the
  operation septet's fixes THREE, so no bijection intertwines them; and the two reversals are not
  even the same kind of map — the coupling septet carries no profile-induced involution at all,
  because five of its seven share one profile

## What this settles

`ElementaryOperationsAreTheTrinarySubsets` separates the two septets by **arity**: exactly one
coupling receives nothing (`arrivals_excludes_only_the_bedrock`) while no elementary operation has
arity zero, so no arity-preserving map exists. One obstruction suffices, but a single obstruction
leaves open whether the two are separated *only* by a reading — the arity of a coupling was supplied
as a hypothesis there, not as a shipped function.

This module separates them again, by a route that consumes no reading: the **fixed-point count of
each septet's own reversal**. Those are `1` and `3`, and an equivariant bijection would have to match
them.

## §1 — the coupling septet carries NO profile-induced involution

The trinary septet's exchange was derived from the profile: `tDual_is_the_profile_swap` computes it,
and `tDual_unique` shows the profile-swap condition pins it. Running the same construction on the
seven couplings **fails, and fails informatively**.

`CanonicalCouplingOrder.the_profiles` gives the seven position profiles, and five of them coincide:

  > `the_five_window_couplings_share_a_profile` — GCC, granular, phase, internal and cross-view all
  > carry `(true, true)`.

So the profile is five-to-one on the window, and the swap condition `profile (f c) = swap (profile c)`
constrains `f` not at all there: **two distinct maps satisfy it**
(`profile_does_not_determine_a_coupling_map`), one sending the whole window to GCC and one sending it
to granular. Against `tDual_unique` this is the sharp contrast — the same condition that has exactly
one solution on the trinary has at least two on the couplings.

The reason is structural rather than accidental: the profile takes three values, and the shipped
`scopeOfProfile` is exactly the collapse that makes it well-defined. `dualScope` is an involution on
**three** scopes, not on seven couplings. Asking the couplings for a profile-borne exchange asks a
7-element set to be separated by a 3-valued invariant.

## §2 — what the coupling septet does carry: the passage reversed

The couplings have what the operations do not — a **forced total order** (`rank`, pinned by
`unique_linearization`). A finite chain has exactly one order-reversing bijection, so:

  > `rev` with `rev_reverses_rank : rank (rev c) + rank c = 6`, and `rev_unique` — any `f` with that
  > property **is** `rev`, proved from `rank_injective` and arithmetic rather than by enumeration.

And `rev` is not an ad-hoc flip of a table: it **lifts the shipped reversal**.
`rev_lifts_dualScope` proves `scopeAtPosition (site (rev c)) = dualScope (scopeAtPosition (site c))`
for every coupling — the map the mirror register induces on scopes, realized on the couplings
themselves. Its orbit structure is `1 + 3·2 = 7`: **phase alone is fixed**
(`rev_fixes_only_phase`), and the three remaining pairs are `IRC ↔ integration`,
`GCC ↔ cross-view`, `granular ↔ internal`.

That the poles exchange is the shipped `reversal_swaps_the_poles`, recovered here at coupling level.

## §3 — the counts differ, so nothing intertwines them

`equivariant_bijection_preserves_fixed_points`, over arbitrary carriers: a bijection intertwining two
involutions restricts to a bijection of their fixed sets. Hence:

  > **`no_equivariant_bijection`** — there is no bijection `Coupling → ElemOp` carrying `rev` to
  > `opDual`, because `rev` fixes one coupling and `opDual` fixes three operations.

This is independent of §1's arity obstruction: it consumes no reading about what a coupling's arity
is, only the two shipped reversals and their fixed sets.

## The reading of the result

The two septets are not one object at one stratum, and the two obstructions say *why* in the same
voice. The coupling septet is **ordered** — its reversal is order-reversal, with a single fixed point
at the middle of the chain. The operation septet is **graded, not ordered** — its reversal is a
profile swap acting within each grade, with one fixed point per grade. A chain of seven has one
middle; a grading `3+3+1` has three.

So GPN-strong's bridge between equal cardinalities is not violated here — it is not triggered. Equal
cardinality with incompatible derived structure is evidence of different levels of abstraction, which
is exactly the hypothesis that principle carries.

## Honest scope

F (0-sorry, no `native_decide`, this module): the five shared window profiles and the non-uniqueness
they force; the order-reversal, its uniqueness from `rank_injective`, its involutivity, that it lifts
the shipped `dualScope`, and that it fixes exactly the phase coupling; the general equivariant-
bijection lemma over arbitrary carriers; the two fixed-point counts; and the non-existence of an
equivariant bijection.

**NOT claimed:** that `rev` and `opDual` are "the same kind of map" — §1 shows they are not, one being
order-borne and the other profile-borne. The comparison is between *each septet's own* canonical
reversal, which is the only comparison available once §1 rules out a common construction. Nor that
these two obstructions are the only ones.

No classical import enters any statement.
-/

import RET.Convergence.ElementaryOperationsAreTheTrinarySubsets
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheTwoSeptetsHaveDifferentInvolutions

open RET.Convergence.CanonicalCouplingOrder
  (Coupling Position site rank rank_injective scopeAtPosition)
open RET.Neuro.ScopeIsIndexedByTheVertex (Scope)
open RET.Neuro.DualScopeIsTheRegisterExchange (dualScope)
open RET.Convergence.ElementaryOperationsAreTheTrinarySubsets
  (ElemOp opDual opDual_involutive)

/-! ## §1 — the coupling septet carries no profile-induced involution -/

/-- A coupling's two position bits, at its own site. -/
def cprofile (c : Coupling) : Bool × Bool :=
  RET.Convergence.CanonicalCouplingOrder.profile (site c)

/-- **F — FIVE OF THE SEVEN SHARE ONE PROFILE.** GCC, granular, phase, internal and cross-view all
carry `(true, true)`: each receives a within-step and sends one. So the profile is five-to-one on the
window. -/
theorem the_five_window_couplings_share_a_profile :
    cprofile Coupling.gcc = (true, true) ∧
    cprofile Coupling.granular = (true, true) ∧
    cprofile Coupling.phase = (true, true) ∧
    cprofile Coupling.internal = (true, true) ∧
    cprofile Coupling.crossView = (true, true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **F — so the profile does not separate the couplings.** Two distinct couplings carry the same
profile, which is what the trinary vertices do not do. -/
theorem cprofile_not_injective : ¬ Function.Injective cprofile := by
  intro h
  have : Coupling.gcc = Coupling.granular := h (by decide)
  exact absurd this (by decide)

/-- A map sending the two poles to each other and the whole window to GCC. -/
def toGcc : Coupling → Coupling
  | .irc => .integration | .integration => .irc | _ => .gcc

/-- The same, but sending the window to granular. -/
def toGranular : Coupling → Coupling
  | .irc => .integration | .integration => .irc | _ => .granular

/-- **F — THE PROFILE SWAP DOES NOT DETERMINE A MAP ON COUPLINGS.** Both maps satisfy the very
condition that pins the trinary exchange uniquely (`tDual_unique`), and they differ. So the
construction that produced the operation septet's involution produces nothing here — the couplings
are not separated by a three-valued invariant. -/
theorem profile_does_not_determine_a_coupling_map :
    (∀ c : Coupling, cprofile (toGcc c) = Prod.swap (cprofile c)) ∧
    (∀ c : Coupling, cprofile (toGranular c) = Prod.swap (cprofile c)) ∧
    toGcc ≠ toGranular := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  have := congrFun h Coupling.granular
  exact absurd this (by decide)

/-! ## §2 — what the coupling septet does carry: the passage, reversed -/

/-- The **passage reversal**: the order-reversing bijection of the forced chain. Presented by cases;
`rev_reverses_rank` and `rev_unique` show it is the only such map, and `rev_lifts_dualScope` shows it
is the shipped mirror register's action. -/
def rev : Coupling → Coupling
  | .irc => .integration
  | .gcc => .crossView
  | .granular => .internal
  | .phase => .phase
  | .internal => .granular
  | .crossView => .gcc
  | .integration => .irc

/-- **F — it reverses the forced rank.** -/
theorem rev_reverses_rank (c : Coupling) : rank (rev c) + rank c = 6 := by
  cases c <;> decide

/-- **F — AND IT IS THE ONLY MAP THAT DOES.** Any `f` reversing the rank is `rev` — from
`rank_injective` and arithmetic, not by enumerating maps. A finite chain has one order-reversing
bijection, so nothing was chosen. -/
theorem rev_unique (f : Coupling → Coupling) (hf : ∀ c, rank (f c) + rank c = 6) : f = rev := by
  funext c
  refine rank_injective ?_
  have h1 := hf c
  have h2 := rev_reverses_rank c
  omega

/-- **F — the reversal is an involution.** -/
theorem rev_involutive (c : Coupling) : rev (rev c) = c := by cases c <;> rfl

/-- **F — THE REVERSAL LIFTS THE SHIPPED `dualScope`.** For every coupling, the scope at the
reversed site is the shipped dual of the scope at the site. So `rev` is the mirror register's own
action realized on the couplings, not an order flip invented here. -/
theorem rev_lifts_dualScope (c : Coupling) :
    scopeAtPosition (site (rev c)) = dualScope (scopeAtPosition (site c)) := by
  cases c <;> decide

/-- **F — it fixes the phase coupling and nothing else.** The middle of a chain of seven. -/
theorem rev_fixes_only_phase (c : Coupling) : rev c = c ↔ c = Coupling.phase := by
  cases c <;> decide

/-- **F — and the poles exchange**, which is `reversal_swaps_the_poles` at coupling level. -/
theorem rev_swaps_the_poles :
    rev Coupling.irc = Coupling.integration ∧ rev Coupling.integration = Coupling.irc := by
  exact ⟨rfl, rfl⟩

/-- **F — the three exchanged pairs, named.** -/
theorem rev_pairs :
    rev Coupling.gcc = Coupling.crossView ∧
    rev Coupling.granular = Coupling.internal := by
  exact ⟨rfl, rfl⟩

/-! ## §3 — the fixed-point counts -/

/-- **F — the passage reversal fixes exactly one coupling.** -/
theorem rev_fixed_card : Fintype.card {c : Coupling // rev c = c} = 1 := by decide

/-- **F — the septet exchange fixes exactly three operations.** -/
theorem opDual_fixed_card : Fintype.card {o : ElemOp // opDual o = o} = 3 := by decide

/-- **F — A BIJECTION INTERTWINING TWO INVOLUTIONS MATCHES THEIR FIXED SETS.** General, over
arbitrary carriers: nothing about couplings or operations enters. The map on fixed points is `φ`
restricted; it is injective because `φ` is, and surjective because a preimage of a fixed point is
fixed. -/
theorem equivariant_bijection_preserves_fixed_points {A B : Type*}
    (σA : A → A) (σB : B → B) (φ : A → B)
    [Fintype {a : A // σA a = a}] [Fintype {b : B // σB b = b}]
    (hbij : Function.Bijective φ) (heq : ∀ a, φ (σA a) = σB (φ a)) :
    Fintype.card {a : A // σA a = a} = Fintype.card {b : B // σB b = b} := by
  have hmap : ∀ a : {a : A // σA a = a}, σB (φ a.val) = φ a.val := by
    intro a; rw [← heq, a.property]
  refine Fintype.card_of_bijective
    (f := fun a => (⟨φ a.val, hmap a⟩ : {b : B // σB b = b})) ⟨?_, ?_⟩
  · intro x y hxy
    exact Subtype.ext (hbij.1 (Subtype.ext_iff.mp hxy))
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := hbij.2 b
    have hfix : σA a = a := by
      refine hbij.1 ?_
      rw [heq, ha, hb]
    exact ⟨⟨a, hfix⟩, Subtype.ext ha⟩

/-- **F — THE SEPARATION. No bijection carries the passage reversal to the septet exchange.**
An equivariant bijection would match the fixed-point counts, and they are `1` and `3`.

This is independent of the arity obstruction: it consumes no reading about what a coupling's arity
is, only the two septets' own reversals. -/
theorem no_equivariant_bijection (φ : Coupling → ElemOp) (hbij : Function.Bijective φ)
    (heq : ∀ c, φ (rev c) = opDual (φ c)) : False := by
  have h := equivariant_bijection_preserves_fixed_points rev opDual φ hbij heq
  rw [rev_fixed_card, opDual_fixed_card] at h
  exact absurd h (by decide)

/-! ## §4 — capstone -/

/-- **F (capstone) — the two septets have different involutions, and are separated by them.**

(i) The coupling septet carries **no profile-induced involution**: five of its seven share the
profile `(true, true)`, so the swap condition that pins the trinary exchange uniquely is satisfied by
at least two distinct maps here. The shipped `dualScope` is an involution on three *scopes*, not on
seven couplings.
(ii) What the coupling septet carries instead is the **passage reversed** — available because the
couplings have a forced total order, unique because a finite chain has one order-reversing bijection,
and grounded because it lifts the shipped `dualScope` at every coupling.
(iii) Its orbit structure is `1 + 3·2`: the phase coupling alone is fixed, with the poles exchanging
and two further pairs. The operation septet's is `3 + 2·2`: one fixed point per grade.
(iv) A bijection intertwining two involutions matches their fixed sets, so `1 ≠ 3` rules one out.

A chain of seven has one middle; a grading `3+3+1` has three. The septets are ordered and graded
respectively, and that is what separates them. -/
theorem the_two_septets_have_different_involutions :
    (cprofile Coupling.gcc = cprofile Coupling.granular) ∧
    (¬ Function.Injective cprofile) ∧
    ((∀ c : Coupling, cprofile (toGcc c) = Prod.swap (cprofile c)) ∧
      (∀ c : Coupling, cprofile (toGranular c) = Prod.swap (cprofile c)) ∧
      toGcc ≠ toGranular) ∧
    (∀ c : Coupling, rank (rev c) + rank c = 6) ∧
    (∀ f : Coupling → Coupling, (∀ c, rank (f c) + rank c = 6) → f = rev) ∧
    (∀ c : Coupling, rev (rev c) = c) ∧
    (∀ c : Coupling, scopeAtPosition (site (rev c)) = dualScope (scopeAtPosition (site c))) ∧
    (∀ c : Coupling, rev c = c ↔ c = Coupling.phase) ∧
    (Fintype.card {c : Coupling // rev c = c} = 1) ∧
    (Fintype.card {o : ElemOp // opDual o = o} = 3) ∧
    (∀ φ : Coupling → ElemOp, Function.Bijective φ →
      (∀ c, φ (rev c) = opDual (φ c)) → False) :=
  ⟨by decide, cprofile_not_injective, profile_does_not_determine_a_coupling_map,
   rev_reverses_rank, rev_unique, rev_involutive, rev_lifts_dualScope,
   rev_fixes_only_phase, rev_fixed_card, opDual_fixed_card,
   fun φ hbij heq => no_equivariant_bijection φ hbij heq⟩

/-! ## Axiom footprint -/

#print axioms the_five_window_couplings_share_a_profile
#print axioms cprofile_not_injective
#print axioms profile_does_not_determine_a_coupling_map
#print axioms rev_reverses_rank
#print axioms rev_unique
#print axioms rev_involutive
#print axioms rev_lifts_dualScope
#print axioms rev_fixes_only_phase
#print axioms rev_swaps_the_poles
#print axioms rev_pairs
#print axioms rev_fixed_card
#print axioms opDual_fixed_card
#print axioms equivariant_bijection_preserves_fixed_points
#print axioms no_equivariant_bijection
#print axioms the_two_septets_have_different_involutions

end RET.Convergence.TheTwoSeptetsHaveDifferentInvolutions
