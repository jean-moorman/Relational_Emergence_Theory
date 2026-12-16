/-
Copyright (c) 2026 RET program. GPL-3.0.

# MediationRequiresTwoSides — a position's two bits ARE its two sides, an identification is a
  non-injective endomorphism of them, and Q3 makes that impossible wherever only one side is
  realized: so an identification exists at a position **if and only if** the position is in the
  window

## The criterion

`CanonicalCouplingOrder` computes a position's scope from two bits — does it receive within, does it
send within — and the window is where both hold. Read as *sides* rather than as bits, that says: a
window position has something arriving **and** something leaving, and a pole has only one of the two.

An identification is a map that loses a distinction: a **non-injective** endomorphism. The whole
criterion is then one observation and one shipped theorem:

  > where only one side is realized, the sides carrier is a **subsingleton**, and Q3
  > (`Q3_self_relation_is_identity`) makes every endomorphism of a subsingleton the identity. The
  > identity is injective. So no identification exists there — **not forbidden, unavailable**.

And where both sides are realized the carrier has two distinct elements, so a non-injective
endomorphism exists outright (the constant map). Hence:

  > **`identification_exists_iff_in_window`** — `(∃ f : Sides p → Sides p, ¬ Injective f) ↔
  > `scopeAtPosition p = finiteExact`.

This is the discriminator the window was missing. `scopeAtPosition` says which positions mediate;
this says *what mediation is* and why the two ends cannot host it. A pure source has nothing arriving
and a pure sink has nothing leaving, so at neither is there a second thing for the first to be
identified with.

## What it discriminates, position by position

| position | sides realized | carrier | identification |
|---|---|---|---|
| ambient | out only | subsingleton | **none** |
| IRC | out only | subsingleton | **none** |
| GCC, granular, phase, internal, cross-view | **both** | two elements | **exists** |
| integration | in only | subsingleton | **none** |

The ambient falls on the same side as the poles, and for the same reason — which is consistent, since
it is not a coupling and hosts no mediation either.

## Why this is the generalization of contact-versus-conveyance

`SynapseIsTheMediator.contact_is_not_conveyance` separates two concrete maps by injectivity: the
contact identifies, the carry conveys. That separation is not special to those two maps. Injectivity
is exactly what a one-sided position cannot fail to have, because there is nothing there to conflate.
So *non-injectivity is available precisely on the window*, and the concrete separation is one
instance of it.

## Honest scope

F (0-sorry, no `native_decide`, this module): the sides of a position and their count; that the count
is two exactly on the window and one at each pole and at the ambient; the subsingleton lemma and its
two pole instances; the Q3 step; the existence of a non-injective endomorphism at a two-sided
position; and the biconditional.

What this establishes is that an identification **can exist** exactly on the window. It does not say
what the identification's realization is at any particular position — that a given level's mediator
is *this* object rather than some other one is a separate claim, and this module makes none.
-/

import RET.Convergence.CanonicalCouplingOrder
import RET.Philosophy.Q3SelfRelation
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.MediationRequiresTwoSides

open RET.Convergence.CanonicalCouplingOrder
  (Position ReceivesWithin SendsWithin scopeAtPosition window)
open RET.Neuro.ScopeIsIndexedByTheVertex (Scope)

/-! ## §1 — a position's two bits, read as its two sides -/

/-- The **sides** of a position, indexed by a bit: `false` is the in-side (something arrives within),
`true` the out-side (something leaves within). This is `CanonicalCouplingOrder.profile` with its two
components named rather than paired. -/
def realizedSide (p : Position) (s : Bool) : Bool :=
  if s then decide (SendsWithin p) else decide (ReceivesWithin p)

/-- The **sides carrier** of a position: the side-labels actually realized there. -/
def Sides (p : Position) : Type := {s : Bool // realizedSide p s = true}

instance (p : Position) : DecidableEq (Sides p) := fun a b =>
  decidable_of_iff (a.1 = b.1) ⟨Subtype.ext, congrArg Subtype.val⟩

/-- How many sides a position realizes. -/
def sideCount (p : Position) : ℕ :=
  (Finset.univ.filter (fun s : Bool => realizedSide p s = true)).card

/-- **F — the side count is two exactly on the window.** Both sides realized is both bits set, which
is the bridge scope. -/
theorem sideCount_two_iff_window (p : Position) :
    sideCount p = 2 ↔ scopeAtPosition p = Scope.finiteExact := by
  revert p; decide

/-- **F — each pole realizes ONE side, and so does the ambient.** The bedrock has nothing arriving
within, the terminal cascade nothing leaving within, and the ambient — not a coupling — likewise
one. -/
theorem the_ends_realize_one_side :
    sideCount Position.irc = 1 ∧
    sideCount Position.integration = 1 ∧
    sideCount Position.ambient = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — the bedrock has no in-side.** -/
theorem irc_has_no_in_side : realizedSide Position.irc false = false := by decide

/-- **F — the terminal cascade has no out-side.** -/
theorem integration_has_no_out_side : realizedSide Position.integration true = false := by decide

/-! ## §2 — one side means a subsingleton carrier -/

/-- **F — if every realized side is the same label, the carrier is a subsingleton.** -/
theorem sides_subsingleton (p : Position) (s₀ : Bool)
    (h : ∀ s : Bool, realizedSide p s = true → s = s₀) : Subsingleton (Sides p) :=
  ⟨fun a b => Subtype.ext ((h a.1 a.2).trans (h b.1 b.2).symm)⟩

/-- **F — off the window, exactly one side is realized.** Decided over all eight positions: whenever
the scope is not the bridge one, there is a single label every realized side equals. -/
theorem one_side_off_the_window (p : Position) (h : scopeAtPosition p ≠ Scope.finiteExact) :
    ∃ s₀ : Bool, ∀ s : Bool, realizedSide p s = true → s = s₀ := by
  revert h; revert p; decide

/-- **F — so off the window the sides carrier is a subsingleton.** -/
theorem sides_subsingleton_off_the_window (p : Position)
    (h : scopeAtPosition p ≠ Scope.finiteExact) : Subsingleton (Sides p) := by
  obtain ⟨s₀, hs⟩ := one_side_off_the_window p h
  exact sides_subsingleton p s₀ hs

/-! ## §3 — Q3: on a subsingleton every endomorphism is the identity -/

/-- **F — THE Q3 STEP.** Off the window every endomorphism of the sides carrier is the identity —
`Q3SelfRelation.Q3_self_relation_is_identity`, at this carrier. There is no map there that loses
anything, because there is nothing there to lose. -/
theorem every_endomorphism_is_the_identity_off_the_window (p : Position)
    (h : scopeAtPosition p ≠ Scope.finiteExact) (f : Sides p → Sides p) : f = id := by
  haveI : Subsingleton (Sides p) := sides_subsingleton_off_the_window p h
  exact RET.Philosophy.Q3SelfRelation.Q3_self_relation_is_identity f

/-- **F — hence every endomorphism there is injective**, so no identification exists off the
window. Not forbidden — unavailable. -/
theorem no_identification_off_the_window (p : Position)
    (h : scopeAtPosition p ≠ Scope.finiteExact) (f : Sides p → Sides p) :
    Function.Injective f := by
  rw [every_endomorphism_is_the_identity_off_the_window p h f]
  exact Function.injective_id

/-! ## §4 — two sides admit an identification -/

/-- **F — a carrier with two distinct elements admits a non-injective endomorphism**: the constant
map. General, over any carrier. -/
theorem two_elements_admit_an_identification {X : Type*} (x y : X) (hne : x ≠ y) :
    ¬ Function.Injective (fun _ : X => x) := by
  intro hinj
  exact hne (hinj (rfl : (fun _ : X => x) x = (fun _ : X => x) y))

/-- **F — on the window both sides are realized.** -/
theorem both_sides_realized (p : Position) (h : scopeAtPosition p = Scope.finiteExact) :
    realizedSide p false = true ∧ realizedSide p true = true := by
  revert h; revert p; decide

/-- **F — so on the window the sides carrier has two distinct elements.** -/
theorem window_has_two_sides (p : Position) (h : scopeAtPosition p = Scope.finiteExact) :
    ∃ a b : Sides p, a ≠ b := by
  obtain ⟨hf, ht⟩ := both_sides_realized p h
  refine ⟨⟨false, hf⟩, ⟨true, ht⟩, ?_⟩
  intro hc
  have hft : (false : Bool) = true := congrArg Subtype.val hc
  exact Bool.noConfusion hft

/-- **F — and therefore an identification exists there.** -/
theorem identification_exists_on_the_window (p : Position)
    (h : scopeAtPosition p = Scope.finiteExact) :
    ∃ f : Sides p → Sides p, ¬ Function.Injective f := by
  obtain ⟨a, b, hab⟩ := window_has_two_sides p h
  exact ⟨fun _ => a, two_elements_admit_an_identification a b hab⟩

/-! ## §5 — the criterion -/

/-- **F — THE OCCUPANCY CRITERION. An identification exists at a position if and only if the
position is in the window.**

Forward: off the window only one side is realized, so the sides carrier is a subsingleton and Q3
makes every endomorphism the identity — injective, hence no identification.
Backward: on the window both sides are realized, so the carrier has two distinct elements and the
constant map is a non-injective endomorphism.

This is what the window's five positions have and the two poles provably lack. A pure source has
nothing arriving and a pure sink nothing leaving, so at neither end is there a second thing for the
first to be identified with. -/
theorem identification_exists_iff_in_window (p : Position) :
    (∃ f : Sides p → Sides p, ¬ Function.Injective f) ↔
      scopeAtPosition p = Scope.finiteExact := by
  constructor
  · intro ⟨f, hf⟩
    by_contra hne
    exact hf (no_identification_off_the_window p hne f)
  · exact identification_exists_on_the_window p

/-- **F — stated at the two poles.** Neither end hosts an identification, and the reason at each is
its own missing side. -/
theorem the_poles_host_no_identification :
    (∀ f : Sides Position.irc → Sides Position.irc, Function.Injective f) ∧
    (∀ f : Sides Position.integration → Sides Position.integration, Function.Injective f) := by
  constructor
  · exact fun f => no_identification_off_the_window Position.irc (by decide) f
  · exact fun f => no_identification_off_the_window Position.integration (by decide) f

/-- **F — and the ambient hosts none either**, consistently with not being a coupling. -/
theorem the_ambient_hosts_no_identification
    (f : Sides Position.ambient → Sides Position.ambient) : Function.Injective f :=
  no_identification_off_the_window Position.ambient (by decide) f

/-- **F — the five window positions each host one.** -/
theorem the_window_positions_host_identifications :
    (∃ f : Sides Position.gcc → Sides Position.gcc, ¬ Function.Injective f) ∧
    (∃ f : Sides Position.granular → Sides Position.granular, ¬ Function.Injective f) ∧
    (∃ f : Sides Position.phase → Sides Position.phase, ¬ Function.Injective f) ∧
    (∃ f : Sides Position.internal → Sides Position.internal, ¬ Function.Injective f) ∧
    (∃ f : Sides Position.crossView → Sides Position.crossView, ¬ Function.Injective f) := by
  refine ⟨identification_exists_on_the_window Position.gcc (by decide),
          identification_exists_on_the_window Position.granular (by decide),
          identification_exists_on_the_window Position.phase (by decide),
          identification_exists_on_the_window Position.internal (by decide),
          identification_exists_on_the_window Position.crossView (by decide)⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — mediation requires two sides.**

(i) A position's two bits are its two sides: something arriving within, something leaving within.
The side count is two exactly on the window, and one at each pole and at the ambient.
(ii) An identification is a non-injective endomorphism of the sides. Off the window the carrier is a
**subsingleton**, and Q3 makes every endomorphism of it the identity — so no identification exists
there, and the reason is availability rather than prohibition.
(iii) On the window the carrier has two distinct elements, so the constant map is an identification.
(iv) Hence an identification exists at a position **iff** the position is in the window: the five
have it and the two poles provably lack it. -/
theorem mediation_requires_two_sides :
    (∀ p : Position, sideCount p = 2 ↔ scopeAtPosition p = Scope.finiteExact) ∧
    (sideCount Position.irc = 1 ∧ sideCount Position.integration = 1) ∧
    (∀ p : Position, scopeAtPosition p ≠ Scope.finiteExact →
      ∀ f : Sides p → Sides p, f = id) ∧
    (∀ p : Position,
      (∃ f : Sides p → Sides p, ¬ Function.Injective f) ↔
        scopeAtPosition p = Scope.finiteExact) ∧
    ((∀ f : Sides Position.irc → Sides Position.irc, Function.Injective f) ∧
      (∀ f : Sides Position.integration → Sides Position.integration, Function.Injective f)) :=
  ⟨sideCount_two_iff_window,
   ⟨the_ends_realize_one_side.1, the_ends_realize_one_side.2.1⟩,
   every_endomorphism_is_the_identity_off_the_window,
   identification_exists_iff_in_window,
   the_poles_host_no_identification⟩

/-! ## Axiom footprint -/

#print axioms sideCount_two_iff_window
#print axioms the_ends_realize_one_side
#print axioms irc_has_no_in_side
#print axioms integration_has_no_out_side
#print axioms sides_subsingleton
#print axioms one_side_off_the_window
#print axioms sides_subsingleton_off_the_window
#print axioms every_endomorphism_is_the_identity_off_the_window
#print axioms no_identification_off_the_window
#print axioms two_elements_admit_an_identification
#print axioms both_sides_realized
#print axioms window_has_two_sides
#print axioms identification_exists_on_the_window
#print axioms identification_exists_iff_in_window
#print axioms the_poles_host_no_identification
#print axioms the_ambient_hosts_no_identification
#print axioms the_window_positions_host_identifications
#print axioms mediation_requires_two_sides

end RET.Convergence.MediationRequiresTwoSides
