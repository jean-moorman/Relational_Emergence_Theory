/-
Copyright (c) 2026 RET program. GPL-3.0.

# DeterminationBitsMirrorThePositionBits — determining at a bounded stage determines a fortiori, so
  the fourth determination combination is empty; and that implication IS the position-side
  `mediates_implies_receives`, transported by `scopeAt`

`ScopeIsIndexedByTheVertex` separates the three vertices by two **position** bits and the three
scopes by two **determination** bits, and observes that the two classifications "have the same
shape": each has one of its four combinations empty. On the position side the emptiness is a
theorem — `no_isolated_trinary_vertex`, with `mediates_implies_receives` the implication behind it.
On the determination side it was carried in prose: *"the fourth combination is empty on this side
too, since determining at a bounded stage determines a fortiori."*

This module supplies it, and finds that it is not a second fact.

## The a-fortiori step, in general

Determination is **monotone in the probe family** (`determines_mono`): if agreement across a
sub-family already forces equality, then agreement across a larger family does too, because
agreeing on more is agreeing on less. One line, over an arbitrary agreement relation. The empty
combination follows immediately (`no_bounded_without_whole`): nothing can be determined by a
sub-family and undetermined by a family containing it.

## And on the scopes it is the position implication, transported

Reading `scopeAt`'s own branch structure, a scope's two determination bits are

  > `bounded = Mediates v`,  `whole = ReceivesFromWithin v`

(`bounded_bit_is_mediates`, `whole_bit_is_receives`), because `scopeAt` returns `finiteExact`
exactly when the vertex mediates and `limitOnly` exactly when it receives without mediating. So the
determination-side implication `bounded → whole` **is** `Mediates → ReceivesFromWithin`
(`the_mirror_is_the_transport`) — the shipped `mediates_implies_receives`, read through `scopeAt`.

The two classifications therefore do not merely have the same shape: the shape is the same object
seen twice, and each side's empty combination is the other's.

## Honest scope

F (0-sorry, no `native_decide`): the general monotonicity of determination in the probe family and
the emptiness it forces; the determination profile of each scope; that its two bits are `Mediates`
and `ReceivesFromWithin` at every vertex; the implication and the emptiness of `(true, false)`; the
transport identifying the two implications; that the other three combinations are realized, so the
statement is not vacuous; and the concrete instance on the deck, where the finite repertoire's five
widths are admissible so finite-determination implies whole-determination for **every** region.

The general theorem is about an arbitrary agreement relation and an arbitrary pair of nested probe
families; no domain term occurs in any statement.
-/

import RET.Neuro.ScopeIsIndexedByTheVertex
import RET.Neuro.DeckLegsCarryTheTwoScopes
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.DeterminationBitsMirrorThePositionBits

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Neuro.ScopeIsIndexedByTheVertex
  (Scope scopeAt Mediates ReceivesFromWithin SendsWithin mediates_implies_receives
   no_isolated_trinary_vertex scope_at_each_vertex)
open RET.Neuro.DeckLegsCarryTheTwoScopes
  (Fires Admissible Departing Returning DeterminedByFinite DeterminedByTheWhole
   departing_bits returning_bits)

/-! ## §1 — the a-fortiori step, over an arbitrary probe family -/

/-- A probe family `S` **determines** on a region `P` when agreement across every probe in `S`
forces equality. This is the shape both determination bits have: the first takes `S` a bounded
sub-family, the second takes `S` the whole. -/
def Determines {X ι : Type*} (agree : ι → X → X → Prop) (S : Set ι) (P : X → Prop) : Prop :=
  ∀ x y : X, P x → P y → (∀ i ∈ S, agree i x y) → x = y

/-- **F — DETERMINATION IS MONOTONE IN THE PROBE FAMILY.** If a sub-family already forces equality,
so does any family containing it: agreeing across the larger family entails agreeing across the
smaller, so the smaller family's conclusion is available. This is "determining at a bounded stage
determines a fortiori", with nothing about stages, bounds or scopes in it. -/
theorem determines_mono {X ι : Type*} {agree : ι → X → X → Prop} {S T : Set ι} {P : X → Prop}
    (hsub : S ⊆ T) (h : Determines agree S P) : Determines agree T P :=
  fun x y hx hy hagree => h x y hx hy (fun i hi => hagree i (hsub hi))

/-- **F — SO THE FOURTH COMBINATION IS EMPTY.** Nothing is determined by a sub-family and
undetermined by a family containing it. On the two determination bits with `S` bounded and `T` the
whole, this is exactly *(bounded yes, whole no) does not occur*. -/
theorem no_bounded_without_whole {X ι : Type*} {agree : ι → X → X → Prop} {S T : Set ι}
    {P : X → Prop} (hsub : S ⊆ T) :
    ¬ (Determines agree S P ∧ ¬ Determines agree T P) :=
  fun h => h.2 (determines_mono hsub h.1)

/-- **F — and the converse fails in general**, so the implication has a direction and the two bits
are genuinely two. Witness: on a two-element carrier, the empty probe family determines nothing
while the full family separates. -/
theorem whole_does_not_imply_bounded :
    ∃ (X ι : Type) (agree : ι → X → X → Prop) (S T : Set ι) (P : X → Prop),
      S ⊆ T ∧ Determines agree T P ∧ ¬ Determines agree S P := by
  refine ⟨Bool, Unit, fun _ x y => x = y, (∅ : Set Unit), Set.univ, fun _ => True,
    Set.empty_subset _, ?_, ?_⟩
  · intro x y _ _ h
    exact h () (Set.mem_univ ())
  · intro h
    exact absurd (h true false trivial trivial (by rintro i ⟨⟩)) (by decide)

/-! ## §2 — the determination profile of a scope -/

/-- The two **determination bits** of a scope: is the content determined at a bounded stage, and is
it determined by the whole. Read off `ScopeIsIndexedByTheVertex.ScopeContent`: the bridge answers
yes to both, the spectral no then yes, the discrete no then no. -/
def determinationProfile : Scope → Bool × Bool
  | .finiteExact => (true, true)
  | .limitOnly => (false, true)
  | .lossy => (false, false)

/-- **F — the three scopes carry three distinct determination profiles.** -/
theorem determination_profiles_distinct :
    determinationProfile Scope.lossy ≠ determinationProfile Scope.finiteExact ∧
    determinationProfile Scope.finiteExact ≠ determinationProfile Scope.limitOnly ∧
    determinationProfile Scope.lossy ≠ determinationProfile Scope.limitOnly := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — `finiteExact` IS THE UNIQUE SCOPE WHOSE BOUNDED BIT IS SET.** Exactly one of the three
scopes is determined at a bounded stage. Any reading that must be taken *now* and must *determine*
its value can therefore be carried only at the bridge — the lossy scope fails both bits and the
limit-only scope fails the first, so neither can host one, and not for the same reason. -/
theorem finiteExact_is_the_unique_bounded_scope (s : Scope) :
    (determinationProfile s).1 = true ↔ s = Scope.finiteExact := by
  cases s <;> decide

/-! ## §3 — the two bits ARE `Mediates` and `ReceivesFromWithin` -/

/-- **F — the determination profile of a vertex's scope is its (mediates, receives) pair.**
`scopeAt` returns `finiteExact` exactly when the vertex mediates and `limitOnly` exactly when it
receives without mediating, so its determination bits are those two predicates and nothing else. -/
theorem determination_profile_of_scopeAt (v : Vertex) :
    determinationProfile (scopeAt v) = (decide (Mediates v), decide (ReceivesFromWithin v)) := by
  revert v; decide

/-- **F — the bounded-stage bit is `Mediates`.** -/
theorem bounded_bit_is_mediates (v : Vertex) :
    (determinationProfile (scopeAt v)).1 = true ↔ Mediates v := by
  rw [determination_profile_of_scopeAt]
  simp

/-- **F — and the whole-family bit is `ReceivesFromWithin`.** -/
theorem whole_bit_is_receives (v : Vertex) :
    (determinationProfile (scopeAt v)).2 = true ↔ ReceivesFromWithin v := by
  rw [determination_profile_of_scopeAt]
  simp

/-! ## §4 — the mirror: bounded ⟹ whole, and it is the position implication -/

/-- **F — THE DETERMINATION-SIDE IMPLICATION.** A scope determined at a bounded stage is determined
by the whole. Stated on the scopes themselves, so it does not depend on any vertex. -/
theorem bounded_implies_whole (s : Scope) :
    (determinationProfile s).1 = true → (determinationProfile s).2 = true := by
  cases s <;> decide

/-- **F — SO THE FOURTH DETERMINATION COMBINATION IS EMPTY.** No scope answers yes to the bounded
question and no to the whole one — the mirror of `no_isolated_trinary_vertex`. -/
theorem fourth_determination_combination_empty (s : Scope) :
    determinationProfile s ≠ (true, false) := by
  cases s <;> decide

/-- **F — THE TRANSPORT: the determination implication IS the position implication.** At every
vertex, "bounded determines ⟹ whole determines" and "mediates ⟹ receives" are the same statement,
because the two determination bits are those two predicates. So the determination side's empty
combination is not a second fact about scopes — it is the shipped `mediates_implies_receives`, read
through `scopeAt`. -/
theorem the_mirror_is_the_transport (v : Vertex) :
    ((determinationProfile (scopeAt v)).1 = true → (determinationProfile (scopeAt v)).2 = true)
      ↔ (Mediates v → ReceivesFromWithin v) := by
  rw [bounded_bit_is_mediates, whole_bit_is_receives]

/-- **F — and it holds, by that transport.** The determination-side mirror discharged from the
position-side theorem rather than re-decided. -/
theorem bounded_implies_whole_at_each_vertex (v : Vertex) :
    (determinationProfile (scopeAt v)).1 = true → (determinationProfile (scopeAt v)).2 = true :=
  (the_mirror_is_the_transport v).mpr (mediates_implies_receives v)

/-! ## §5 — the statement is not vacuous: the other three combinations are realized -/

/-- **F — the three realized determination profiles**, one per trinary vertex. So the empty
combination is the only empty one, and the classification is a genuine 2-bit split with one
exclusion — the same shape as the position side. -/
theorem three_determination_combinations_realized :
    determinationProfile (scopeAt Vertex.D) = (false, false) ∧
    determinationProfile (scopeAt Vertex.B) = (true, true) ∧
    determinationProfile (scopeAt Vertex.S) = (false, true) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — and the excluded profile is carried by no vertex at all**, the ambient included. -/
theorem excluded_profile_is_not_realized (v : Vertex) :
    determinationProfile (scopeAt v) ≠ (true, false) :=
  fourth_determination_combination_empty _

/-! ## §6 — the concrete instance: on the deck, finite-determination implies whole-determination -/

/-- **F — the five repertoire widths are admissible.** `{0, ⅙, ¼, ⅓, ½}` all lie in the band
`ReturnLegConfinement` allows, which is what makes the finite repertoire a sub-family of the whole
admissible family. -/
theorem repertoire_widths_are_admissible :
    Admissible 0 ∧ Admissible (1 / 6) ∧ Admissible (1 / 4) ∧ Admissible (1 / 3) ∧
      Admissible (1 / 2) := by
  refine ⟨⟨le_refl 0, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, le_refl _⟩⟩

/-- **F — THE DECK INSTANCE.** For **every** region of the deck, determination by the finite
repertoire implies determination by the whole admissible family: agreement on all admissible widths
gives agreement on the five realized ones, which the hypothesis then converts into equality. The
a-fortiori step, concretely. -/
theorem determinedByFinite_implies_determinedByTheWhole (P : ℝ → Prop)
    (h : DeterminedByFinite P) : DeterminedByTheWhole P := by
  intro D₁ D₂ h1 h2 hall
  obtain ⟨a0, a6, a4, a3, a2⟩ := repertoire_widths_are_admissible
  exact h D₁ D₂ h1 h2 (hall 0 a0) (hall (1 / 6) a6) (hall (1 / 4) a4)
    (hall (1 / 3) a3) (hall (1 / 2) a2)

/-- **F — so no region of the deck is finite-determined and not whole-determined.** The fourth
combination is empty on the deck too, and for the same reason. -/
theorem no_deck_region_is_bounded_without_whole (P : ℝ → Prop) :
    ¬ (DeterminedByFinite P ∧ ¬ DeterminedByTheWhole P) :=
  fun h => h.2 (determinedByFinite_implies_determinedByTheWhole P h.1)

/-- **F — and the deck's two legs sit where they should.** The departing leg is `(no, no)` and the
returning leg `(no, yes)`; neither is the excluded `(yes, no)`, consistently with the general
theorem. -/
theorem the_legs_avoid_the_excluded_combination :
    (¬ DeterminedByFinite Departing ∧ ¬ DeterminedByTheWhole Departing) ∧
    (¬ DeterminedByFinite Returning ∧ DeterminedByTheWhole Returning) ∧
    (¬ (DeterminedByFinite Departing ∧ ¬ DeterminedByTheWhole Departing)) ∧
    (¬ (DeterminedByFinite Returning ∧ ¬ DeterminedByTheWhole Returning)) :=
  ⟨departing_bits, returning_bits,
   no_deck_region_is_bounded_without_whole Departing,
   no_deck_region_is_bounded_without_whole Returning⟩

/-! ## §7 — capstone -/

/-- **F (capstone) — the determination bits mirror the position bits, and the mirror is the same
implication.**

(i) Determination is monotone in the probe family: a sub-family that forces equality is subsumed by
any family containing it. So *bounded determines ⟹ whole determines* holds with no reference to
stages or scopes, and the `(yes, no)` combination is empty.
(ii) The converse fails in general, so the two bits are genuinely two.
(iii) A scope's two determination bits, read at a vertex, are exactly `Mediates` and
`ReceivesFromWithin` — `scopeAt`'s own branch conditions.
(iv) Hence the determination-side implication **is** the position-side `mediates_implies_receives`,
transported by `scopeAt`: the two classifications do not merely share a shape, the shape is one
object seen twice, and each side's empty combination is the other's.
(v) The other three combinations are realized, one per trinary vertex, so the exclusion is the only
one.
(vi) Concretely on the deck: the five repertoire widths are admissible, so finite-determination
implies whole-determination for every region, and neither leg occupies the excluded combination. -/
theorem determination_bits_mirror_the_position_bits :
    (∀ {X ι : Type} {agree : ι → X → X → Prop} {S T : Set ι} {P : X → Prop},
      S ⊆ T → Determines agree S P → Determines agree T P) ∧
    (∀ s : Scope, (determinationProfile s).1 = true → (determinationProfile s).2 = true) ∧
    (∀ s : Scope, determinationProfile s ≠ (true, false)) ∧
    (∀ v : Vertex,
      determinationProfile (scopeAt v) = (decide (Mediates v), decide (ReceivesFromWithin v))) ∧
    (∀ v : Vertex,
      ((determinationProfile (scopeAt v)).1 = true → (determinationProfile (scopeAt v)).2 = true)
        ↔ (Mediates v → ReceivesFromWithin v)) ∧
    (determinationProfile (scopeAt Vertex.D) = (false, false) ∧
      determinationProfile (scopeAt Vertex.B) = (true, true) ∧
      determinationProfile (scopeAt Vertex.S) = (false, true)) ∧
    (∀ P : ℝ → Prop, DeterminedByFinite P → DeterminedByTheWhole P) :=
  ⟨fun hsub h => determines_mono hsub h,
   bounded_implies_whole,
   fourth_determination_combination_empty,
   determination_profile_of_scopeAt,
   the_mirror_is_the_transport,
   three_determination_combinations_realized,
   determinedByFinite_implies_determinedByTheWhole⟩

/-! ## Axiom footprint -/

#print axioms determines_mono
#print axioms no_bounded_without_whole
#print axioms whole_does_not_imply_bounded
#print axioms determination_profiles_distinct
#print axioms determination_profile_of_scopeAt
#print axioms bounded_bit_is_mediates
#print axioms whole_bit_is_receives
#print axioms bounded_implies_whole
#print axioms fourth_determination_combination_empty
#print axioms the_mirror_is_the_transport
#print axioms bounded_implies_whole_at_each_vertex
#print axioms three_determination_combinations_realized
#print axioms excluded_profile_is_not_realized
#print axioms repertoire_widths_are_admissible
#print axioms determinedByFinite_implies_determinedByTheWhole
#print axioms no_deck_region_is_bounded_without_whole
#print axioms the_legs_avoid_the_excluded_combination
#print axioms determination_bits_mirror_the_position_bits

end RET.Neuro.DeterminationBitsMirrorThePositionBits
