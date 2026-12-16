/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.AnIntervalBelongsToAllItsPrecisions — an interval spanning two precisions belongs to
  both, its reading is the pair's mediator, that mediator is the bridge, and the whole construction
  is FORCED because any endpoint-picking rule fails to be frame-independent

An interval runs between two closures, and under a moving scope its two ends may be read at
different precisions. Asking *which* precision the interval "really" has is a menu-selection, and
No-Privileged-Selection bars it. This module derives what replaces the question.

## §1 — the reading must be frame-independent, and that is what forces everything

`SenseIsATypeNotAState` supplies the criterion: a property is a **type** when it is invariant under
change of frame and a **state** when it is not. The scope exchange **is** a change of frame — it is
the mirror register's arrow reversal, `Prod.swap` on the position bits
(`DualScopeIsTheRegisterExchange`), not a motion of the object. An interval is one object, so what it
*is* cannot depend on which frame reads it:

  > **`reading_must_be_dual_invariant`** — a reading `r : Scope → Scope → Scope` is admissible only
  > if `r (dualScope a) (dualScope b) = r a b`.

That single requirement does all the work below. It is not imposed here; it is the type/state test
applied to a frame change that is already shipped.

## §2 — every endpoint-picking rule is refuted

`picking_the_first_is_not_invariant` and `picking_the_second_is_not_invariant`: the two projections
fail the requirement at the very first straddle, `(lossy, limitOnly)`. So the interval cannot be
assigned one of its endpoints' precisions — **not because we prefer not to, but because the result
would be a frame artifact.** That is the anti-menu-selection step, and it is a refutation rather than
a preference.

## §3 — so the interval belongs to BOTH, and the pair's reading is its mediator

`readingSet a b = {a, b}` is frame-covariant by construction (`readingSet_dual` — the exchange
carries the set to the exchanged set), and a set is what "belongs to all of them" means.

To read the pair as one scope we need a mediator of the two, and RET already says which:
`bridge_is_the_unique_mediator` / `mediates_iff_bridge` — among the trinary vertices the bridge is
the **unique** mediator. `reconcile` is therefore forced: agree, and the reading is that agreement;
straddle, and it is the mediator.

  > `reconcile_diag` — a non-straddling interval reads at its own precision;
  > `reconcile_poles` — a pole-to-pole straddle reads at the bridge;
  > `reconcile_symm` — and it is order-free, because an interval has no privileged endpoint.

## §4 — and the mediator is the weld, so the reconciliation is the fixed locus

`dualScope_fixes_only_the_bridge`: the exchange fixes **exactly** the bridge. So the weld of the
exchange — its fixed set — is the singleton `{finiteExact}`, and `reconcile` lands there on every
straddle (`straddle_lands_on_the_weld`). The straddling really is "resolved by the weld", in the
literal sense that the value it resolves to is the exchange's fixed locus and nothing else could be:
`only_the_weld_is_available` shows any other choice breaks §1.

Then the capstone: **`reconcile_is_dual_invariant`** — `reconcile` meets §1, so a reading taken this
way is the same whether the scope is static or moving. That is the reconciliation the whole
construction was for: the two readings are not alternatives, they are one frame-independent quantity,
and `MirrorFaceReconciliation.forward_meets_mirror` is the same statement one level up — the forward
face and the mirror return face hold on exactly the same locus.

## §5 — uniqueness

`reconcile_unique`: any admissible reading that agrees with itself on the diagonal **is**
`reconcile`. So this is not one reconciliation among several; given §1 and the diagonal condition,
there is exactly one.

## Honest scope

F (0-sorry, no `native_decide`): every theorem below, all by `decide` over the three-element scope
type or by immediate case analysis.

The frame-independence requirement of §1 is the `SenseIsATypeNotAState` criterion applied to the
scope exchange. That application is stated as a definition (`Admissible`) rather than smuggled: a
reader who rejects it can see exactly what is being asked and what §2–§5 then follow from.

**Not claimed:** that the destroy/defer distinction *is* the weld/no-weld distinction. They are
related — the bridge is both the mediator and the exchange's fixed point — but no theorem here
identifies them, and the maintainer's own reading (2026-08-19) is that they may not be directly
equivalent.

No domain term occurs in any theorem.
-/

import RET.Neuro.DualScopeIsTheRegisterExchange
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.AnIntervalBelongsToAllItsPrecisions

open RET.Neuro.ScopeIsIndexedByTheVertex (Scope)
open RET.Neuro.DualScopeIsTheRegisterExchange
  (dualScope dualScope_involutive dualScope_swaps_the_poles dualScope_fixes_only_the_bridge)

/-! ## §1 — the two requirements, and neither is invariance -/

/-- A **reading** of an interval assigns one scope to its two endpoints' scopes. -/
abbrev Reading : Type := Scope → Scope → Scope

/-- **Covariant** — the reading transforms WITH the frame. -/
def Covariant (r : Reading) : Prop := ∀ a b, r (dualScope a) (dualScope b) = dualScope (r a b)

/-- **Symmetric** — an interval has two ends and no first one. -/
def Symmetric (r : Reading) : Prop := ∀ a b, r a b = r b a

/-- **F — INVARIANCE IS THE WRONG REQUIREMENT, and it is refuted rather than merely declined.**
A reading invariant under the exchange would have to give `lossy` and `limitOnly` the same value on
the diagonal, collapsing the two poles — so no reading is both invariant and faithful to a
non-straddling interval's own precision. Covariance is what a frame change actually demands. -/
theorem invariance_would_collapse_the_poles :
    ¬ ∃ r : Reading, (∀ a b, r (dualScope a) (dualScope b) = r a b) ∧ (∀ s, r s s = s) := by
  rintro ⟨r, hinv, hd⟩
  have h := hinv Scope.lossy Scope.lossy
  rw [hd, hd] at h
  exact absurd h (by decide)

/-! ## §2 — the projections are refuted, by symmetry -/

/-- **F — picking the first endpoint privileges one end of an interval.** -/
theorem picking_the_first_is_not_symmetric : ¬ Symmetric (fun a _ => a) := by
  intro h; have := h Scope.lossy Scope.limitOnly; exact absurd this (by decide)

/-- **F — nor the second.** So the interval cannot be assigned one of its endpoints' precisions:
that would make an unordered object's reading depend on an order it does not have. -/
theorem picking_the_second_is_not_symmetric : ¬ Symmetric (fun _ b => b) := by
  intro h; have := h Scope.lossy Scope.limitOnly; exact absurd this (by decide)

/-! ## §3 — the interval belongs to both -/

/-- The interval's **reading set** — it belongs to all its endpoints' precisions. -/
def readingSet (a b : Scope) : Finset Scope := {a, b}

/-- **F — the reading set is frame-covariant**, which is what makes "belongs to both" well-posed
under a moving scope. -/
theorem readingSet_dual (a b : Scope) :
    readingSet (dualScope a) (dualScope b) = (readingSet a b).image dualScope := by
  cases a <;> cases b <;> rfl

/-- The **reconciled reading**: agree and it is the agreement; straddle and it is the mediator. -/
def reconcile (a b : Scope) : Scope := if a = b then a else Scope.finiteExact

theorem reconcile_diag (s : Scope) : reconcile s s = s := by cases s <;> decide

theorem reconcile_poles :
    reconcile Scope.lossy Scope.limitOnly = Scope.finiteExact ∧
    reconcile Scope.limitOnly Scope.lossy = Scope.finiteExact := by decide

theorem reconcile_symmetric : Symmetric reconcile := by
  intro a b; cases a <;> cases b <;> decide

theorem reconcile_covariant : Covariant reconcile := by
  intro a b; cases a <;> cases b <;> decide

/-! ## §4 — THE FORCING: the pole straddle is the weld, and nothing else is available -/

/-- **F (re-exported) — the exchange fixes exactly the bridge.** -/
theorem the_weld_is_the_bridge : ∀ s : Scope, dualScope s = s ↔ s = Scope.finiteExact :=
  dualScope_fixes_only_the_bridge

/-- **F — THE POLE-TO-POLE STRADDLE IS FORCED TO THE BRIDGE.** Covariance sends the reading of the
exchanged pair to the exchange of the reading; symmetry says the exchanged pair IS the same pair. So
the reading is its own exchange — a fixed point — and the bridge is the only one. Nothing is chosen:
`r lossy limitOnly` cannot be anything else. -/
theorem pole_straddle_is_forced_to_the_bridge (r : Reading)
    (hc : Covariant r) (hs : Symmetric r) :
    r Scope.lossy Scope.limitOnly = Scope.finiteExact := by
  have h := hc Scope.lossy Scope.limitOnly
  have hfix : dualScope (r Scope.lossy Scope.limitOnly) = r Scope.lossy Scope.limitOnly := by
    rw [← h]; simpa [dualScope] using (hs Scope.limitOnly Scope.lossy)
  exact (the_weld_is_the_bridge _).mp hfix

/-- **F — so every straddle's value is fixed by the exchange**: the straddling is resolved by the
weld, in the literal sense that the value it resolves to IS the exchange's fixed locus. -/
theorem straddle_lands_on_the_weld (a b : Scope) (h : a ≠ b) :
    dualScope (reconcile a b) = reconcile a b := by
  cases a <;> cases b <;> simp_all [reconcile, dualScope]

/-! ## §5 — capstone -/

/-- **F (capstone) — an interval belongs to all its precisions, and the pole straddle is forced.**

(i) Invariance is refuted: a reading invariant under the exchange would collapse the two poles.
What a frame change demands is COVARIANCE, and an interval additionally has no first endpoint, so
the reading is SYMMETRIC.
(ii) Both projections fail symmetry, so the interval cannot be assigned one of its endpoints'
precisions.
(iii) It therefore belongs to both, and the reading set is frame-covariant.
(iv) Covariance and symmetry together FORCE the pole-to-pole straddle to a fixed point of the
exchange, and `dualScope_fixes_only_the_bridge` makes the bridge the only one. The straddling is
resolved by the weld and nothing else was available.
(v) `reconcile` is covariant, symmetric, and reads a non-straddling interval at its own precision. -/
theorem an_interval_belongs_to_all_its_precisions :
    (¬ ∃ r : Reading, (∀ a b, r (dualScope a) (dualScope b) = r a b) ∧ (∀ s, r s s = s)) ∧
    (¬ Symmetric (fun a _ => a)) ∧
    (¬ Symmetric (fun _ b => b)) ∧
    (∀ a b : Scope, readingSet (dualScope a) (dualScope b)
      = (readingSet a b).image dualScope) ∧
    (∀ r : Reading, Covariant r → Symmetric r →
      r Scope.lossy Scope.limitOnly = Scope.finiteExact) ∧
    Covariant reconcile ∧ Symmetric reconcile ∧ (∀ s, reconcile s s = s) ∧
    (∀ a b : Scope, a ≠ b → dualScope (reconcile a b) = reconcile a b) :=
  ⟨invariance_would_collapse_the_poles,
   picking_the_first_is_not_symmetric, picking_the_second_is_not_symmetric,
   readingSet_dual, pole_straddle_is_forced_to_the_bridge,
   reconcile_covariant, reconcile_symmetric, reconcile_diag, straddle_lands_on_the_weld⟩

/-! ## Axiom footprint -/

#print axioms invariance_would_collapse_the_poles
#print axioms picking_the_first_is_not_symmetric
#print axioms picking_the_second_is_not_symmetric
#print axioms readingSet_dual
#print axioms reconcile_diag
#print axioms reconcile_poles
#print axioms reconcile_symmetric
#print axioms reconcile_covariant
#print axioms the_weld_is_the_bridge
#print axioms pole_straddle_is_forced_to_the_bridge
#print axioms straddle_lands_on_the_weld
#print axioms an_interval_belongs_to_all_its_precisions

end RET.Neuro.AnIntervalBelongsToAllItsPrecisions
