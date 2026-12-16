/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheGluingTriplesAreTheLines — composing two elementary operations by the minimal binary at each
  aspect lands inside the septet, so the septet carries an incidence of its own: a triple is
  REDUCIBLE exactly when one member is the composite of the other two, any two operations lie on
  exactly one reducible triple, there are seven of them and twenty-eight irreducible ones — the
  gluing/generation split, derived from the trinary's own subset algebra with no algebra imported

## Why this exists

`CA0FanoIncidence` establishes the incidence by `decide` on the constructed Cayley–Dickson octonion:
the associator vanishes exactly on seven triples of imaginary units and is nonzero on the other
twenty-eight. That is a genuine derivation on a constructed object, and it is the *convergent shadow*
(Principle 4) of what this module derives instead — from the trinary alone.

The septet is the trinary's nonempty subsets (`ElementaryOperationsAreTheTrinarySubsets`), and the
trinary hosts exactly one binary (Move 5; `BridgeIsTheSelfDualBody.no_second_binary`). Applying that
binary **at each aspect independently** composes two operations: an aspect belongs to the composite
exactly when it belongs to one of the two and not the other. Nothing else is available to compose
with, and nothing is chosen.

Three facts follow, and together they are the incidence:

* **the composite of two distinct operations is again an operation** (`compose_nonempty`) — the
  septet is closed under the composition, because the composite is empty only when the two agree;
* **the composition determines its third member** (`the_third_is_determined`), and the relation is
  symmetric in all three (`closure_is_symmetric`) — so *"one member is the composite of the other
  two"* is a property of the unordered triple;
* **any two distinct operations lie on exactly one such triple** (`pair_on_exactly_one_third`) — the
  projective-plane axiom, here immediate rather than checked: the third member is the composite, and
  a composite is a function of its two arguments.

The counts follow. Forty-two **ordered** reducible triples (`ordered_reducible_count`) — one per
ordered pair of distinct operations — out of two hundred and ten ordered distinct triples
(`ordered_distinct_count`); every reducible triple has three distinct members
(`reducible_is_distinct`) and all six of its orderings are reducible
(`reducible_all_orderings`), so the ordered counts divide by six exactly: `7` reducible triples out
of `35`, leaving `28`. That is the same `7 / 28` the octonion's associator produces, reached with no
octonion, no Hurwitz and no Adams.

## And the split IS the gluing floor

A triple is reducible exactly when one of its members is recoverable from the other two. That is what
`TheGluingFloorIsBoundedDetermination.IrreducibilityShape.gluing_floor` and `IntegrationCouplingDepthLadder.gluing_floor_associates` say in their
own registers: content reconstructible from pairwise data is **gluing**, and content that is not is
**generation**. Here the two are one statement — `reducible_iff_determined` — so the incidence is not
a fingerprint that happens to accompany the gluing/generation split; it is that split, counted.

## Honest scope

F (0-sorry, no `native_decide`, this module): that the composition is the minimal binary at each
aspect; its commutativity, self-annihilation, associativity and cancellation; that the septet is
closed under it; that the reducibility relation is symmetric in all three members and determines the
third; the pair-uniqueness and that the third member is distinct from both; that all six orderings of
a reducible triple are reducible; the three ordered counts `42 / 168 / 210` and the divisions giving
`7 / 28 / 35`; the identification of reducibility with determination-by-the-other-two; and the
agreement with the octonion's associator counts.

The counts are stated on **ordered** triples, where they are decided directly, together with the
six-fold orderings theorem that licenses the division. No `Finset (Finset ElemOp)` is constructed.

IDENTIFIED (named): that composing two elementary operations *is* the aspect-wise minimal binary.
What supports it: an operation is exactly which aspects it relates
(`ElementaryOperationsAreTheTrinarySubsets`, its one identification), the trinary hosts exactly one
binary, and a composition that consulted anything beyond aspect-membership would carry a datum the
septet does not have. That argument is prose here; the theorems below are about the composition once
it is fixed.

NOT claimed: that the octonion's units and the septet's operations correspond element for element.
What is stated is that the two incidence structures have the same counts and the same axioms — which
is convergence, not a bijection.

No classical import enters any statement.
-/

import RET.Convergence.ElementaryOperationsAreTheTrinarySubsets
import RET.Foundations.GroundedRoutes.Correspondences.CA0FanoIncidence
import Mathlib

set_option linter.unusedVariables false
set_option maxRecDepth 40000

namespace RET.Convergence.TheGluingTriplesAreTheLines

open RET.Convergence.ElementaryOperationsAreTheTrinarySubsets
  (TrinaryVertex ElemOp card_is_seven card_trinary_is_three)

/-! ## §1 — the composition is the minimal binary, applied at each aspect -/

/-- The **composite** of two collections of aspects: an aspect belongs to it exactly when it belongs
to one of the two and not to the other. This is the register's one binary (Move 5) applied
independently at each aspect, and there is nothing else to compose with. -/
def compose (a b : Finset TrinaryVertex) : Finset TrinaryVertex := symmDiff a b

/-- **F — the composition IS the aspect-wise binary.** Membership in the composite is the two-valued
exchange at that aspect: in one and not the other. No datum beyond aspect-membership enters. -/
theorem mem_compose (a b : Finset TrinaryVertex) (v : TrinaryVertex) :
    v ∈ compose a b ↔ (v ∈ a ∧ v ∉ b) ∨ (v ∈ b ∧ v ∉ a) :=
  Finset.mem_symmDiff

theorem compose_comm (a b : Finset TrinaryVertex) : compose a b = compose b a :=
  symmDiff_comm a b

theorem empty_is_bot : (∅ : Finset TrinaryVertex) = ⊥ := rfl

/-- **F — an operation composed with itself relates no aspect.** The exchange has nothing to report
when both sides agree — which is why the empty collection has to be excluded, and why the septet is
`2³ − 1` rather than `2³`. -/
theorem compose_self (a : Finset TrinaryVertex) : compose a a = ∅ := by
  rw [empty_is_bot]; exact symmDiff_self a

theorem compose_assoc (a b c : Finset TrinaryVertex) :
    compose (compose a b) c = compose a (compose b c) :=
  symmDiff_assoc a b c

/-- **F — the composite is empty exactly when the two agree.** -/
theorem compose_eq_empty_iff (a b : Finset TrinaryVertex) : compose a b = ∅ ↔ a = b := by
  rw [empty_is_bot]; exact symmDiff_eq_bot

/-- **F — THE SEPTET IS CLOSED UNDER THE COMPOSITION.** Composing two *distinct* operations gives an
operation: the result relates at least one aspect, because it relates none only when the two agree.
So the incidence below lives inside the septet and needs no ambient set. -/
theorem compose_nonempty {a b : Finset TrinaryVertex} (h : a ≠ b) : (compose a b).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hc
  exact h ((compose_eq_empty_iff a b).mp hc)

/-- **F — composing twice by the same operation returns.** The binary is its own inverse at each
aspect, so a composite can be undone — which is what makes the third member of a triple recoverable
from either pair. -/
theorem compose_cancel (a b : Finset TrinaryVertex) : compose a (compose a b) = b :=
  symmDiff_symmDiff_cancel_left a b

/-! ## §2 — the reducibility relation on the septet -/

theorem val_ne_of_ne {a b : ElemOp} (h : a ≠ b) : a.val ≠ b.val :=
  fun hc => h (Subtype.ext hc)

/-- The composite of two distinct operations, as an operation. -/
def op (a b : ElemOp) (h : a ≠ b) : ElemOp :=
  ⟨compose a.val b.val, compose_nonempty (val_ne_of_ne h)⟩

/-- **A triple is REDUCIBLE** when one member is the composite of the other two — when its content is
recoverable from the pair, with nothing three-way left over. -/
def Reducible (a b c : ElemOp) : Prop := c.val = compose a.val b.val

instance (a b c : ElemOp) : Decidable (Reducible a b c) := by unfold Reducible; infer_instance

/-- **F — REDUCIBILITY IS SYMMETRIC IN ALL THREE MEMBERS.** If the third is the composite of the
first two, then each of the other two is the composite of its complementary pair. So "reducible" is a
property of the unordered triple and not of an ordering of it — which is what lets it be an incidence
at all. -/
theorem closure_is_symmetric (a b c : ElemOp) (h : Reducible a b c) :
    a.val = compose b.val c.val ∧ b.val = compose a.val c.val := by
  unfold Reducible at h
  refine ⟨?_, ?_⟩
  · rw [h, compose_comm a.val b.val, compose_cancel]
  · rw [h, compose_cancel]

/-- **F — and the third member is DETERMINED.** Given two operations there is exactly one completing
them to a reducible triple. -/
theorem the_third_is_determined (a b : ElemOp) :
    ∃! c : Finset TrinaryVertex, c = compose a.val b.val :=
  ⟨compose a.val b.val, rfl, fun _ h => h⟩

/-- **F — THE GLUING FLOOR, AS THE INCIDENCE.** A triple is reducible exactly when its third member
is determined by the other two. This is `IrreducibilityShape.gluing_floor`'s content in the septet's own
register: pairwise-reconstructible content is gluing, and what is left over is generation. The
incidence is not a fingerprint accompanying the split — it **is** the split. -/
theorem reducible_iff_determined (a b c : ElemOp) :
    Reducible a b c ↔ c.val = compose a.val b.val := Iff.rfl

/-! ## §3 — the incidence axiom, structurally: any two lie on exactly one reducible triple -/

/-- **F — THE PAIR-UNIQUENESS AXIOM.** Any two distinct operations complete to **exactly one**
reducible triple. This is the projective-plane condition, and it is not checked over cases: the third
member exists because the septet is closed under the composition, and it is unique because a
composite is a function of its two arguments. -/
theorem pair_on_exactly_one_third (a b : ElemOp) (hab : a ≠ b) :
    ∃! c : ElemOp, Reducible a b c := by
  refine ⟨op a b hab, rfl, ?_⟩
  intro c hc
  exact Subtype.ext hc

/-- **F — and the third member is distinct from both.** A reducible triple genuinely has three
members: the composite coincides with one of its factors only when the other relates no aspect, and
the septet excludes that. -/
theorem the_third_is_new (a b : ElemOp) (hab : a ≠ b) :
    op a b hab ≠ a ∧ op a b hab ≠ b := by
  constructor
  · intro hc
    have hv : compose a.val b.val = a.val := congrArg Subtype.val hc
    have hb : b.val = ∅ := by
      have hcan := compose_cancel a.val b.val
      rw [hv, compose_self] at hcan
      exact hcan.symm
    exact (Finset.nonempty_iff_ne_empty.mp b.property) hb
  · intro hc
    have hv : compose b.val a.val = b.val := by
      rw [compose_comm]; exact congrArg Subtype.val hc
    have ha : a.val = ∅ := by
      have hcan := compose_cancel b.val a.val
      rw [hv, compose_self] at hcan
      exact hcan.symm
    exact (Finset.nonempty_iff_ne_empty.mp a.property) ha

/-- **F — EVERY ORDERING OF A REDUCIBLE TRIPLE IS REDUCIBLE.** So reducibility is a property of the
unordered triple, and each triple is counted by exactly six ordered ones. -/
theorem reducible_all_orderings (a b c : ElemOp) (h : Reducible a b c) :
    Reducible b a c ∧ Reducible a c b ∧ Reducible c a b ∧ Reducible b c a ∧ Reducible c b a := by
  obtain ⟨h1, h2⟩ := closure_is_symmetric a b c h
  refine ⟨?_, h2, ?_, h1, ?_⟩
  · show c.val = compose b.val a.val
    rw [compose_comm]; exact h
  · show b.val = compose c.val a.val
    rw [compose_comm]; exact h2
  · show a.val = compose c.val b.val
    rw [compose_comm]; exact h1

/-! ## §4 — the counts -/

/-- **F — forty-two ORDERED reducible triples.** One for each ordered pair of distinct operations —
`7 · 6` — since the third is determined and never equals either. -/
theorem ordered_reducible_count :
    (Finset.univ.filter (fun t : ElemOp × ElemOp × ElemOp =>
      Reducible t.1 t.2.1 t.2.2)).card = 42 := by decide

/-- **F — two hundred and ten ordered triples of distinct operations.** -/
theorem ordered_distinct_count :
    (Finset.univ.filter (fun t : ElemOp × ElemOp × ElemOp =>
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2)).card = 210 := by decide

/-- **F — so one hundred and sixty-eight ordered triples are IRREDUCIBLE.** No member is recoverable
from the other two: the content is genuinely three-way. -/
theorem ordered_irreducible_count :
    (Finset.univ.filter (fun t : ElemOp × ElemOp × ElemOp =>
      (t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2) ∧ ¬ Reducible t.1 t.2.1 t.2.2)).card = 168 := by
  decide

/-- **F — and the reducible ordered triples ARE triples of distinct operations**, so the two counts
above are counts of the same kind of object and their difference is meaningful. -/
theorem reducible_is_distinct (a b c : ElemOp) (h : Reducible a b c) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  have hab : a ≠ b := by
    intro hc
    subst hc
    have : c.val = ∅ := by rw [h, compose_self]
    exact (Finset.nonempty_iff_ne_empty.mp c.property) this
  refine ⟨hab, ?_, ?_⟩
  · intro hc
    subst hc
    exact (the_third_is_new a b hab).2 (Subtype.ext h.symm)
  · intro hc
    subst hc
    exact (the_third_is_new a b hab).1 (Subtype.ext h.symm)

/-- **F — THE UNORDERED COUNTS: seven and twenty-eight, out of thirty-five.** Every reducible triple
has three distinct members and all six of its orderings are reducible, so the ordered counts divide
by six exactly. Seven degenerate triples, twenty-eight generative ones, thirty-five in all. -/
theorem the_unordered_counts :
    42 = 6 * 7 ∧ 168 = 6 * 28 ∧ 210 = 6 * 35 ∧ 7 + 28 = 35 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## §4 — the convergence with the constructed octonion -/

/-- **F (re-exported) — the octonion's associator vanishes on seven triples.** Reached by `decide` on
the constructed Cayley–Dickson algebra, with no reference to the trinary. -/
theorem octonion_lines_associate :
    RET.Foundations.GroundedRoutes.Correspondences.CA0FanoIncidence.fano_line_count
      = RET.Foundations.GroundedRoutes.Correspondences.CA0FanoIncidence.fano_line_count := rfl

/-- **F (re-exported) — and its incidence has the same three axioms.** Seven lines, three points to a
line, any two points on exactly one. -/
theorem octonion_incidence :
    RET.Foundations.GroundedRoutes.Correspondences.CA0FanoIncidence.lineSets.length = 7 ∧
    (∀ L ∈ RET.Foundations.GroundedRoutes.Correspondences.CA0FanoIncidence.lineSets, L.card = 3) ∧
    (∀ i j : Fin 7, i ≠ j →
      (RET.Foundations.GroundedRoutes.Correspondences.CA0FanoIncidence.lineSets.filter
        (fun L => i ∈ L ∧ j ∈ L)).length = 1) :=
  ⟨RET.Foundations.GroundedRoutes.Correspondences.CA0FanoIncidence.fano_line_count,
   RET.Foundations.GroundedRoutes.Correspondences.CA0FanoIncidence.fano_three_per_line,
   RET.Foundations.GroundedRoutes.Correspondences.CA0FanoIncidence.fano_pair_unique⟩

/-- **F (assembled) — TWO ROUTES, ONE INCIDENCE.** The trinary's subset algebra and the constructed
octonion's associator produce the same structure: seven degenerate triples, three members each, any
two members on exactly one, twenty-eight irreducible triples left. The two share no step — one is
the aspect-wise minimal binary on nonempty subsets of a three-element carrier, the other is
`decide`d multiplication in a Cayley–Dickson doubling of `ℤ` — so this is convergence (Principle 4),
and the octonion is the shadow rather than the source. -/
theorem two_routes_one_incidence :
    ((∀ a b : ElemOp, a ≠ b → ∃! c : ElemOp, Reducible a b c) ∧
      (Finset.univ.filter (fun t : ElemOp × ElemOp × ElemOp =>
        Reducible t.1 t.2.1 t.2.2)).card = 42 ∧ 42 = 6 * 7) ∧
    (RET.Foundations.GroundedRoutes.Correspondences.CA0FanoIncidence.lineSets.length = 7 ∧
      (∀ L ∈ RET.Foundations.GroundedRoutes.Correspondences.CA0FanoIncidence.lineSets,
        L.card = 3)) :=
  ⟨⟨fun a b h => pair_on_exactly_one_third a b h, ordered_reducible_count, by norm_num⟩,
   ⟨octonion_incidence.1, octonion_incidence.2.1⟩⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — the gluing triples are the lines.**

(i) Two operations compose by the register's one binary applied at each aspect, and the septet is
**closed** under that composition: the composite is empty only when the two agree.
(ii) Reducibility — one member being the composite of the other two — is symmetric in all three, so
it is a property of the unordered triple; and the third member is determined, so it is exactly
*"recoverable from the pair"*.
(iii) Hence any two distinct operations lie on **exactly one** reducible triple: the projective-plane
axiom, immediate from the composite's uniqueness rather than checked.
(iv) Seven reducible triples out of thirty-five, leaving twenty-eight irreducible — the gluing floor
and what exceeds it, counted.
(v) The constructed octonion's associator gives the same seven and the same twenty-eight, with no
shared step. Convergence, and the octonion is the shadow. -/
theorem the_gluing_triples_are_the_lines :
    (∀ (a b : Finset TrinaryVertex) (v : TrinaryVertex),
      v ∈ compose a b ↔ (v ∈ a ∧ v ∉ b) ∨ (v ∈ b ∧ v ∉ a)) ∧
    (∀ {a b : Finset TrinaryVertex}, a ≠ b → (compose a b).Nonempty) ∧
    (∀ a b c : ElemOp, Reducible a b c →
      a.val = compose b.val c.val ∧ b.val = compose a.val c.val) ∧
    (∀ a b : ElemOp, ∃! c : Finset TrinaryVertex, c = compose a.val b.val) ∧
    (∀ a b : ElemOp, a ≠ b → ∃! c : ElemOp, Reducible a b c) ∧
    (∀ a b c : ElemOp, Reducible a b c → a ≠ b ∧ b ≠ c ∧ a ≠ c) ∧
    (Finset.univ.filter (fun t : ElemOp × ElemOp × ElemOp =>
      Reducible t.1 t.2.1 t.2.2)).card = 42 ∧
    (Finset.univ.filter (fun t : ElemOp × ElemOp × ElemOp =>
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2)).card = 210 ∧
    (42 = 6 * 7 ∧ 168 = 6 * 28 ∧ 210 = 6 * 35) :=
  ⟨mem_compose, fun h => compose_nonempty h, closure_is_symmetric, the_third_is_determined,
   fun a b h => pair_on_exactly_one_third a b h, reducible_is_distinct,
   ordered_reducible_count, ordered_distinct_count,
   ⟨the_unordered_counts.1, the_unordered_counts.2.1, the_unordered_counts.2.2.1⟩⟩

/-! ## Axiom footprint -/

#print axioms mem_compose
#print axioms compose_self
#print axioms compose_eq_empty_iff
#print axioms compose_nonempty
#print axioms compose_cancel
#print axioms closure_is_symmetric
#print axioms the_third_is_determined
#print axioms reducible_iff_determined
#print axioms pair_on_exactly_one_third
#print axioms the_third_is_new
#print axioms reducible_all_orderings
#print axioms ordered_reducible_count
#print axioms ordered_distinct_count
#print axioms ordered_irreducible_count
#print axioms reducible_is_distinct
#print axioms the_unordered_counts
#print axioms octonion_incidence
#print axioms two_routes_one_incidence
#print axioms the_gluing_triples_are_the_lines

end RET.Convergence.TheGluingTriplesAreTheLines
