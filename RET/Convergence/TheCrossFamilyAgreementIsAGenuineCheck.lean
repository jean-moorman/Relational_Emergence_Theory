/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCrossFamilyAgreementIsAGenuineCheck — the position family and the irreducibility family carry
  independent criteria for generation, so their agreement is a condition a domain can fail; it is
  exhibited holding on one process and failing on the same content under reversed arrows, and its
  sharp consequence is that reducible content must pass its output on

## Why this is the audit's content

`TheAmbientMakesGenerationPositional` derives generation **positionally** — the position whose output
leaves the passage — from an arena's step graph alone. `TheGluingFloorIsBoundedDetermination` derives
generation **by irreducibility** — the content the whole probe family determines and no bounded part
does — from a determination structure alone. Neither mentions the other, and each is computed from
its own data.

So `∀ p, arena.Generative p ↔ irred.Generative p` is not bookkeeping. It says the place a process
deposits outside itself is the place whose content no bounded probe reconstructs, and **a domain can
fail it**. §4 exhibits a failure: the same content, the same probes, the same determination bits, and
the arrows reversed — the process then deposits at the position whose content is determined by
nothing, and the agreement breaks. That is what makes the field a check and not a definition.

## The sharp consequence

From the two families together, with nothing else:

  > **`reducible_content_must_pass_its_output_on`** — a position of the passage whose content the
  > bounded family determines **sends within**.

Neither family says this alone. The irreducibility family says bounded-determined content does not
generate; the position family says what does not generate is not the sink; the agreement is what
joins them. It is the audit's one genuinely cross-family prediction, and it is falsifiable: exhibit a
process whose terminal step has pairwise-reconstructible content.

## What is proved for CA-0, and what is not

**Proved:** the shipped passage's positionally-generative coupling has the **limit-only scope**
(`ca0_generation_has_the_limit_only_scope`), composing `ca0_arena_agrees_with_the_shipped_criterion`
with `OnlyTheCascadeGenerates.limitOnly_follows`. That is the scope-level half of the agreement, and
it holds.

**Not proved, and the reason is located rather than asserted:** the `Determines`-level half. Lifting
a scope *label* to the two determination bits needs content borne at each position, and
`ScopeIsIndexedByTheVertex.ScopeContent` states the three scopes' contents on three different
carriers — `Int.fract` on `ℝ`, the bridge product on `ℂ`, and `SpectralCarrier` — so no single
`Content` type is shipped for `Position`. The missing datum is exactly a `borne : Position → Content
→ Prop` with a probe family, and nothing in the tree supplies one. This is a smaller and sharper
statement than the module's earlier "the two families live one stratum apart": what is absent is one
assignment, and it is nameable.

Accordingly the joint witness below is on the deck, where both families' data are shipped, rather
than on CA-0. That is honest about where the agreement is currently checkable.

## Honest scope

F (0-sorry, no `native_decide`, this module): the joint bundle; the consequences drawn across the two
families, including the sharp one; the deck's four-position arena in both orientations, with the
arena's fields closed by computation over the step graph; the four-position irreducibility
shape, with the ambient's profile derived from the shipped departing-leg witness; the agreement
holding on the forward orientation; **the agreement failing on the reversed one**; and the CA-0
scope-level half.

**NOT claimed:** the `Determines`-level agreement for CA-0 — see above. Nor that the forward
orientation of the deck is forced; it is the orientation on which the deck's own two legs are
traversed in order, and reversing it is what §4 uses. Nothing here derives a step graph from content.

No classical import enters any statement.
-/

import RET.Convergence.TheAmbientMakesGenerationPositional
import RET.Convergence.TheGluingFloorIsBoundedDetermination
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheCrossFamilyAgreementIsAGenuineCheck

open RET.Convergence.TheAmbientMakesGenerationPositional (Arena)
open RET.Convergence.TheGluingFloorIsBoundedDetermination
  (IrreducibilityShape deckAgree deckBounded deckWhole deckBounded_sub
   departing_neither anchor_boundedDetermined returning_limitOnly)
open RET.Neuro.DeterminationBitsMirrorThePositionBits (Determines determines_mono)
open RET.Neuro.DeckLegsCarryTheTwoScopes
  (Departing Returning Admissible departing_is_not_determined_by_the_whole)

/-! ## §1 — the joint bundle -/

/-- **A joint audit**: one carrier, an arena on it, an irreducibility shape on it, and the condition
that the two families' independently-derived generation predicates agree.

The two families share no data: the arena's is a step graph, the shape's is a probe family and borne
content. So the field is a condition on the domain, not a coherence patch. -/
structure JointAudit (Pos : Type) where
  /-- where generation sits. -/
  arena : Arena Pos
  /-- what is irreducible. -/
  irred : IrreducibilityShape Pos
  /-- the two criteria pick out the same position. -/
  generation_agrees : ∀ p, arena.Generative p ↔ irred.Generative p

namespace JointAudit

variable {Pos : Type} (J : JointAudit Pos)

/-- **F — the generative position is unique, deposits outside, and is irreducible.** Three facts
about one position, drawn across the two families: uniqueness and the deposit from the arena, the
determination bits from the shape. -/
theorem the_generator_is_unique_terminal_and_irreducible :
    (∃! p, J.arena.Generative p) ∧
    (∀ p, J.arena.Generative p → ¬ J.arena.Sends p) ∧
    (∀ p, J.arena.Generative p →
      ¬ J.irred.BoundedDetermined p ∧ J.irred.WholeDetermined p) := by
  refine ⟨J.arena.unique_generative, fun p hp => hp.2, fun p hp => ?_⟩
  exact (J.generation_agrees p).mp hp

/-- **F — THE SHARP CROSS-FAMILY CONSEQUENCE: reducible content must pass its output on.** A
position of the passage whose content the bounded family determines sends within — its output does
not leave the process.

Neither family gives this alone. The shape says bounded-determined content does not generate; the
arena says a non-generative position of the passage is not the sink; the agreement joins them. It is
falsifiable by a process whose terminal step has pairwise-reconstructible content. -/
theorem reducible_content_must_pass_its_output_on (p : Pos)
    (hp : p ≠ J.arena.ambient) (h : J.irred.BoundedDetermined p) : J.arena.Sends p := by
  by_contra hs
  have hgen : J.arena.Generative p := ⟨hp, hs⟩
  exact (J.irred.gluing_floor p h) ((J.generation_agrees p).mp hgen)

/-- **F — dually, the sink's content is irreducible.** The place the process deposits outside itself
is a place no bounded probe family reconstructs. -/
theorem the_sink_bears_irreducible_content (p : Pos) (hp : J.arena.Generative p) :
    ¬ J.irred.BoundedDetermined p :=
  ((J.generation_agrees p).mp hp).1

/-- **F — and the two families' unique positions are the same position.** -/
theorem the_two_poles_coincide :
    (∃! p, J.arena.Generative p) ∧ (∃! p, J.irred.Generative p) ∧
    (∀ p, J.arena.Generative p ↔ J.irred.Generative p) :=
  ⟨J.arena.unique_generative,
   by
    obtain ⟨p, hp, huniq⟩ := J.arena.unique_generative
    exact ⟨p, (J.generation_agrees p).mp hp, fun q hq => huniq q ((J.generation_agrees q).mpr hq)⟩,
   J.generation_agrees⟩

end JointAudit

/-! ## §2 — a four-position carrier: the deck's two legs, an anchor, and the ambient -/

/-- The deck's regions together with the ambient. -/
inductive DeckPosition
  | ambient | departing | anchor | returning
  deriving DecidableEq, Repr, Fintype

/-- What each position bears. The two legs and the singleton anchor are §6's regions of
`TheGluingFloorIsBoundedDetermination`; the ambient bears everything, being prior and posterior to
the passage rather than a region of it. -/
def borne : DeckPosition → ℝ → Prop
  | .ambient => fun _ => True
  | .departing => Departing
  | .anchor => fun D => D = 0
  | .returning => Returning

/-- **F — the ambient's content is determined by nothing.** Two distinct departing phases agree
under every admissible width, so the whole family does not separate them — and the bounded family
cannot either, by monotonicity. So the ambient carries the lossy profile and does not compete for the
irreducible position. -/
theorem ambient_whole_undetermined : ¬ Determines deckAgree deckWhole (borne .ambient) := by
  intro h
  obtain ⟨D₁, D₂, -, -, hne, hall⟩ := departing_is_not_determined_by_the_whole
  exact hne (h D₁ D₂ trivial trivial (fun w hw => hall w hw))

theorem ambient_bounded_undetermined : ¬ Determines deckAgree deckBounded (borne .ambient) :=
  fun h => ambient_whole_undetermined (determines_mono deckBounded_sub h)

/-- **The four-position irreducibility shape.** -/
def deckIrred : IrreducibilityShape DeckPosition where
  Content := ℝ
  Probe := ℝ
  agree := deckAgree
  bounded := deckBounded
  whole := deckWhole
  bounded_sub := deckBounded_sub
  borne := borne

/-- **F — its irreducible position is derived and unique**: the ambient and the departing leg fail
the whole-determination bit, the anchor fails the bounded one, and the returning leg is the only
position with the limit-only profile. -/
theorem deckIrred_unique_generative : ∃! p, deckIrred.Generative p := by
  refine ⟨DeckPosition.returning, returning_limitOnly, ?_⟩
  rintro y ⟨hy1, hy2⟩
  cases y with
  | ambient => exact absurd hy2 ambient_whole_undetermined
  | departing => exact absurd hy2 departing_neither.2
  | anchor => exact absurd anchor_boundedDetermined hy1
  | returning => rfl

/-! ## §3 — the forward orientation: the agreement HOLDS -/

/-- The forward passage: the ambient drives the departing leg, which crosses the anchor and returns.
The deck's own two legs, traversed in order. -/
def fwdStep : DeckPosition → DeckPosition → Prop
  | .ambient, .departing => True
  | .departing, .anchor => True
  | .anchor, .returning => True
  | _, _ => False

instance (p q : DeckPosition) : Decidable (fwdStep p q) := by
  cases p <;> cases q <;> unfold fwdStep <;> infer_instance

/-- The forward passage's numbering along its chain: departing, anchor, returning. -/
def fwdNumber : DeckPosition → ℕ
  | .ambient => 0 | .departing => 0 | .anchor => 1 | .returning => 2

theorem fwdNumber_lt : ∀ p, fwdNumber p < 3 := by decide

/-- **F — the forward passage is an arena**, its chain numbering checked by computation over the step
graph. -/
noncomputable def fwdArena : Arena DeckPosition where
  ambient := DeckPosition.ambient
  Step := fwdStep
  interior := 1
  place := Equiv.ofBijective (fun p => ⟨fwdNumber p.1, fwdNumber_lt p.1⟩) (by decide)
  step_within := by
    intro p q
    show fwdStep p.1 q.1 ↔ fwdNumber q.1 = fwdNumber p.1 + 1
    revert p q
    decide

/-- **F — its generative position is the return leg**, computed from the arrows alone with no
reference to any content. -/
theorem fwd_generative_is_returning (p : DeckPosition) :
    fwdArena.Generative p ↔ p = DeckPosition.returning := by
  have h : ∀ q : DeckPosition,
      (q ≠ DeckPosition.ambient ∧
        ¬ RET.Convergence.TheAmbientMakesGenerationPositional.SendsWithin
            DeckPosition.ambient fwdStep q) ↔ q = DeckPosition.returning := by decide
  exact h p

/-- **F — THE AGREEMENT HOLDS on the forward orientation.** The position the process deposits at is
the position whose content no bounded probe family determines — two computations that share no data,
agreeing. -/
theorem fwd_agreement (p : DeckPosition) : fwdArena.Generative p ↔ deckIrred.Generative p := by
  rw [fwd_generative_is_returning p]
  constructor
  · rintro rfl; exact returning_limitOnly
  · intro h
    obtain ⟨w, -, huniq⟩ := deckIrred_unique_generative
    rw [huniq p h, huniq DeckPosition.returning returning_limitOnly]

/-- **F — so the deck carries a joint audit.** -/
noncomputable def deckJointAudit : JointAudit DeckPosition where
  arena := fwdArena
  irred := deckIrred
  generation_agrees := fwd_agreement

/-! ## §4 — THE REFUTATION: reverse the arrows and the agreement FAILS -/

/-- The same three regions and the same ambient, with the passage reversed. -/
def revStep : DeckPosition → DeckPosition → Prop
  | .ambient, .returning => True
  | .returning, .anchor => True
  | .anchor, .departing => True
  | _, _ => False

instance (p q : DeckPosition) : Decidable (revStep p q) := by
  cases p <;> cases q <;> unfold revStep <;> infer_instance

/-- The reversed passage's numbering along its chain: returning, anchor, departing. -/
def revNumber : DeckPosition → ℕ
  | .ambient => 0 | .returning => 0 | .anchor => 1 | .departing => 2

theorem revNumber_lt : ∀ p, revNumber p < 3 := by decide

/-- **F — the reversed passage is also an arena.** It meets every condition the position family
imposes — a chain, so nothing isolated, one pure source, one pure sink. The position family cannot
tell the two orientations apart. -/
noncomputable def revArena : Arena DeckPosition where
  ambient := DeckPosition.ambient
  Step := revStep
  interior := 1
  place := Equiv.ofBijective (fun p => ⟨revNumber p.1, revNumber_lt p.1⟩) (by decide)
  step_within := by
    intro p q
    show revStep p.1 q.1 ↔ revNumber q.1 = revNumber p.1 + 1
    revert p q
    decide

/-- **F — but its generative position is the DEPARTING leg** — the one whose content is determined by
nothing at all. -/
theorem rev_generative_is_departing (p : DeckPosition) :
    revArena.Generative p ↔ p = DeckPosition.departing := by
  have h : ∀ q : DeckPosition,
      (q ≠ DeckPosition.ambient ∧
        ¬ RET.Convergence.TheAmbientMakesGenerationPositional.SendsWithin
            DeckPosition.ambient revStep q) ↔ q = DeckPosition.departing := by decide
  exact h p

/-- **F — THE AGREEMENT FAILS.** On the reversed passage the process deposits at the departing leg,
whose content no probe family determines — it is lossy, not limit-only — so the two families
disagree. The cross-family condition is therefore a genuine check: it is not satisfied by every
arena carrying an irreducibility shape, and the same content with the arrows turned round breaks
it. -/
theorem rev_agreement_fails : ¬ (∀ p, revArena.Generative p ↔ deckIrred.Generative p) := by
  intro h
  have hgen : revArena.Generative DeckPosition.departing :=
    (rev_generative_is_departing DeckPosition.departing).mpr rfl
  exact departing_neither.2 ((h DeckPosition.departing).mp hgen).2

/-- **F — so no joint audit exists on the reversed passage**, and the failure is located at the
second determination bit rather than anywhere in the step graph. -/
theorem no_joint_audit_on_the_reversed_passage :
    ¬ ∃ J : JointAudit DeckPosition, J.arena = revArena ∧ J.irred = deckIrred := by
  rintro ⟨J, ha, hi⟩
  exact rev_agreement_fails (by rw [← ha, ← hi]; exact J.generation_agrees)

/-- **F (assembled) — the check discriminates.** One content, one probe family, one set of
determination bits; two step graphs. The forward one agrees and the reversed one does not. -/
theorem the_agreement_discriminates :
    (∀ p, fwdArena.Generative p ↔ deckIrred.Generative p) ∧
    ¬ (∀ p, revArena.Generative p ↔ deckIrred.Generative p) :=
  ⟨fwd_agreement, rev_agreement_fails⟩

/-! ## §5 — the CA-0 half that IS available: the scope-level agreement -/

open RET.Convergence.CanonicalCouplingOrder (Coupling site scopeAtPosition)
open RET.Convergence.TheAmbientMakesGenerationPositional
  (ca0Arena ca0_arena_agrees_with_the_shipped_criterion)

/-- **F — THE SHIPPED PASSAGE'S GENERATIVE COUPLING HAS THE LIMIT-ONLY SCOPE.** Composing the arena's
positional criterion with `OnlyTheCascadeGenerates`'s scope clause: what deposits outside the CA-0
passage sits at the spectral pole.

This is the scope-level half of the cross-family agreement, and it holds. The `Determines`-level half
needs content borne at each position, which is not shipped — see the header. -/
theorem ca0_generation_has_the_limit_only_scope (c : Coupling)
    (h : ca0Arena.Generative (site c)) :
    scopeAtPosition (site c) = RET.Neuro.ScopeIsIndexedByTheVertex.Scope.limitOnly :=
  ((ca0_arena_agrees_with_the_shipped_criterion c).mp h).2.2

/-- **F (re-exported) — and the scope clause is itself a consequence of the two graph clauses**, so
the scope-level half is not an extra assumption: a coupling that acts on arrivals and deposits
outside already has the limit-only scope. -/
theorem ca0_scope_follows_from_the_graph (c : Coupling)
    (h1 : RET.Convergence.OnlyTheCascadeGenerates.ActsOnArrivals c)
    (h2 : RET.Convergence.OnlyTheCascadeGenerates.DepositsOutside c) :
    RET.Convergence.OnlyTheCascadeGenerates.LimitOnly c :=
  RET.Convergence.OnlyTheCascadeGenerates.limitOnly_follows c h1 h2

/-! ## §6 — capstone -/

/-- **F (capstone) — the cross-family agreement is a genuine check.**

(i) The two families derive generation from disjoint data — a step graph on one side, a probe family
and borne content on the other — so their agreement is a condition on a domain.
(ii) Together they give a prediction neither gives alone: **a position of the passage whose content
the bounded family determines must pass its output on**, and dually the sink's content is
irreducible.
(iii) The deck carries a joint audit: on the forward orientation the position the process deposits at
is exactly the position no bounded probe family determines.
(iv) **And the check can fail.** Reversing the arrows leaves every condition of the position family
satisfied and breaks the agreement, because the process then deposits at the leg whose content is
determined by nothing. So the field is not a definition.
(v) For CA-0 the scope-level half holds: what deposits outside the shipped passage sits at the
spectral pole, and that scope clause is itself a consequence of the two graph clauses. -/
theorem the_cross_family_agreement_is_a_genuine_check :
    (∀ {P : Type} (J : JointAudit P) (p : P), p ≠ J.arena.ambient →
      J.irred.BoundedDetermined p → J.arena.Sends p) ∧
    (∀ {P : Type} (J : JointAudit P) (p : P), J.arena.Generative p →
      ¬ J.irred.BoundedDetermined p) ∧
    (∀ p, fwdArena.Generative p ↔ deckIrred.Generative p) ∧
    (¬ ∀ p, revArena.Generative p ↔ deckIrred.Generative p) ∧
    (∀ c : Coupling, ca0Arena.Generative (site c) →
      scopeAtPosition (site c) = RET.Neuro.ScopeIsIndexedByTheVertex.Scope.limitOnly) :=
  ⟨fun J p hp h => J.reducible_content_must_pass_its_output_on p hp h,
   fun J p h => J.the_sink_bears_irreducible_content p h,
   fwd_agreement,
   rev_agreement_fails,
   ca0_generation_has_the_limit_only_scope⟩

/-! ## Axiom footprint -/

#print axioms JointAudit.the_generator_is_unique_terminal_and_irreducible
#print axioms JointAudit.reducible_content_must_pass_its_output_on
#print axioms JointAudit.the_sink_bears_irreducible_content
#print axioms JointAudit.the_two_poles_coincide
#print axioms ambient_whole_undetermined
#print axioms ambient_bounded_undetermined
#print axioms deckIrred
#print axioms deckIrred_unique_generative
#print axioms fwdArena
#print axioms fwd_generative_is_returning
#print axioms fwd_agreement
#print axioms deckJointAudit
#print axioms revArena
#print axioms rev_generative_is_departing
#print axioms rev_agreement_fails
#print axioms no_joint_audit_on_the_reversed_passage
#print axioms the_agreement_discriminates
#print axioms ca0_generation_has_the_limit_only_scope
#print axioms ca0_scope_follows_from_the_graph
#print axioms the_cross_family_agreement_is_a_genuine_check

end RET.Convergence.TheCrossFamilyAgreementIsAGenuineCheck
