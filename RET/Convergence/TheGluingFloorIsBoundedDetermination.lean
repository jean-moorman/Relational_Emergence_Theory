/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheGluingFloorIsBoundedDetermination — irreducibility founded on determination: the two shipped
  determination bits, the gluing floor in one line, the fourth combination a theorem, and generation
  the limit-only profile

## The founding

Artin's floor is not a count: any two elements generate an associative subalgebra, so pairwise data
is *reconstructible* and non-associativity is irreducibly three-way. Stated without the algebra, that
is **is the content determined by its bounded restrictions?** — which is exactly the spectral scope
(`TrinaryScopeFormalization`: no finite rung determines, the whole family does), and exactly the
vocabulary `DeterminationBitsMirrorThePositionBits` ships:

  > `Determines agree S P` — agreement across every probe in `S` forces equality,

over an **arbitrary** agreement relation and an arbitrary probe family, with `determines_mono` and
`no_bounded_without_whole` proved there in general. There is no arity, no numeral cap and no supplied
`generates`: `ArityIsThePresentation` derives arity as a binary — within one element or between two —
and `ElementaryOperationsAreTheTrinarySubsets.the_cap_is_the_trinary_cardinality` bounds it by the
trinary's cardinality.

## What follows

* **the gluing floor is one line** — content the bounded family determines is not generative
  (`gluing_floor`);
* **the fourth combination is a theorem** — nothing is bounded-determined and whole-undetermined,
  from `no_bounded_without_whole` and `bounded ⊆ whole`;
* **the three profiles are the three scopes** — `(no, no)` lossy, `(yes, ·)` finite-exact,
  `(no, yes)` limit-only — exhaustive and mutually exclusive, and generation is defined as the
  limit-only profile;
* **how many positions generate is the domain's** — in general two can (`uniqueness_is_not_generic`);
  when the positions sit injectively at vertices carrying the vertices' position bits
  (`ScopeIsIndexedByTheVertex`, `DeterminationBitsMirrorThePositionBits`) exactly one does, at `S`
  (`one_generative_when_indexed_by_the_vertex`), since exactly one vertex is limit-only
  (`exactly_one_vertex_is_limit_only`).

## The witness is the deck

`DeckLegsCarryTheTwoScopes` computes both bits for both legs of the deck: the departing leg is
`(no, no)` (`departing_bits`) and the returning leg `(no, yes)` (`returning_bits`), the latter
because `w = 1 − D` is admissible exactly on the return leg. So the shape is inhabited by shipped
content with its one irreducible position **derived** (`deck_unique_generative`).

The finite-exact profile is degenerate on the deck for a shipped reason:
`DeckLegsCarryTheTwoScopes.the_fixed_reading_has_no_deck_carrier` proves the two legs exhaust the deck
and neither is determined at a bounded stage, so no region of the deck is finite-exact. The anchor
region below is a singleton, bounded-determined trivially, and realises the third profile
(`the_deck_has_no_finite_exact_region`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Neuro.DeterminationBitsMirrorThePositionBits
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheGluingFloorIsBoundedDetermination

open RET.Neuro.DeterminationBitsMirrorThePositionBits
  (Determines determines_mono no_bounded_without_whole whole_does_not_imply_bounded
   repertoire_widths_are_admissible)
open RET.Neuro.DeckLegsCarryTheTwoScopes
  (Fires Admissible Departing Returning DeterminedByFinite DeterminedByTheWhole
   departing_bits returning_bits)

/-! ## §1 — the bundle -/

/-- **The irreducibility shape.** A domain's content, its probes, a bounded sub-family of them, and
what content each position bears.

No arity, no cap, no numeral, no supplied `generates`, and no uniqueness: §2 derives the
gluing/generation split from the two determination bits alone, and how many positions generate is a
fact about each domain (§4, §6). -/
structure IrreducibilityShape (Pos : Type) where
  /-- the content a position may bear. -/
  Content : Type
  /-- the probes by which content is compared. -/
  Probe : Type
  /-- what it is for two contents to agree under a probe. -/
  agree : Probe → Content → Content → Prop
  /-- a bounded family of probes. -/
  bounded : Set Probe
  /-- the whole family. -/
  whole : Set Probe
  /-- the bounded family is part of the whole — the only relation between them that is assumed. -/
  bounded_sub : bounded ⊆ whole
  /-- the content borne at each position. -/
  borne : Pos → Content → Prop

namespace IrreducibilityShape

variable {Pos : Type} (I : IrreducibilityShape Pos)

/-- **Bit one** — is the content forced by the bounded family? -/
def BoundedDetermined (p : Pos) : Prop := Determines I.agree I.bounded (I.borne p)

/-- **Bit two** — is it forced by the whole? -/
def WholeDetermined (p : Pos) : Prop := Determines I.agree I.whole (I.borne p)

/-- **Gluing**: the content is reconstructible from the bounded family. This is Artin's floor with
the algebra removed — pairwise-reconstructible content, stated about restrictions. -/
def Gluing (p : Pos) : Prop := I.BoundedDetermined p

/-- **Generation**: reached by the whole family and by no bounded part of it. The limit-only
profile, and the family's own criterion — nothing positional enters. -/
def Generative (p : Pos) : Prop := ¬ I.BoundedDetermined p ∧ I.WholeDetermined p

/-! ## §2 — the floor, and the empty combination -/

/-- **F — determination is monotone, so the bounded bit implies the whole bit.** Discharged by the
shipped general theorem from `bounded ⊆ whole`; nothing about this domain is used. -/
theorem bounded_implies_whole (p : Pos) : I.BoundedDetermined p → I.WholeDetermined p :=
  determines_mono I.bounded_sub

/-- **F — THE FOURTH COMBINATION IS EMPTY, as a theorem rather than a field.** No position is
bounded-determined and whole-undetermined: `no_bounded_without_whole`, applied. -/
theorem fourth_combination_empty (p : Pos) :
    ¬ (I.BoundedDetermined p ∧ ¬ I.WholeDetermined p) :=
  no_bounded_without_whole I.bounded_sub

/-- **F — THE GLUING FLOOR.** Content the bounded family determines does not generate. One line from
the definitions. -/
theorem gluing_floor (p : Pos) (h : I.Gluing p) : ¬ I.Generative p := fun hg => hg.1 h

/-- **F — and conversely, what generates is not glued.** -/
theorem generative_is_not_gluing (p : Pos) (h : I.Generative p) : ¬ I.Gluing p := h.1

/-! ## §3 — the two bits give the three scopes -/

/-- Determined by neither — the discrete pole's profile: the reading destroys its content. -/
def Lossy (p : Pos) : Prop := ¬ I.BoundedDetermined p ∧ ¬ I.WholeDetermined p

/-- Determined at a bounded stage — the bridge's profile. -/
def FiniteExact (p : Pos) : Prop := I.BoundedDetermined p

/-- Determined by the whole and by no bounded part — the spectral pole's profile, and generation. -/
def LimitOnly (p : Pos) : Prop := ¬ I.BoundedDetermined p ∧ I.WholeDetermined p

/-- **F — generation IS the limit-only profile.** Not a further condition on it: the same
proposition. This is `OnlyTheCascadeGenerates.LimitOnly` stated on restrictions instead of rungs. -/
theorem generative_iff_limitOnly (p : Pos) : I.Generative p ↔ I.LimitOnly p := Iff.rfl

/-- **F — the three profiles exhaust.** With the fourth combination empty, every position is lossy,
finite-exact or limit-only. -/
theorem three_scopes_exhaust (p : Pos) : I.Lossy p ∨ I.FiniteExact p ∨ I.LimitOnly p := by
  by_cases hb : I.BoundedDetermined p
  · exact Or.inr (Or.inl hb)
  · by_cases hw : I.WholeDetermined p
    · exact Or.inr (Or.inr ⟨hb, hw⟩)
    · exact Or.inl ⟨hb, hw⟩

/-- **F — and they are mutually exclusive**, so the classification is a genuine trichotomy. -/
theorem three_scopes_exclusive (p : Pos) :
    ¬ (I.Lossy p ∧ I.FiniteExact p) ∧
    ¬ (I.FiniteExact p ∧ I.LimitOnly p) ∧
    ¬ (I.Lossy p ∧ I.LimitOnly p) :=
  ⟨fun h => h.1.1 h.2, fun h => h.2.1 h.1, fun h => h.1.2 h.2.2⟩

/-! ## §4 — the bundle is constraining -/

/-- **F — REFUTATION: if the bounded family determines everything, nothing generates.** A domain
whose content is reconstructible from bounded probes throughout has no irreducible position. This is
the analogue of the process family's "if everything sends its output on, there is no sink". -/
theorem nothing_generates_when_bounded_determines_everything (h : ∀ p, I.BoundedDetermined p)
    (p : Pos) : ¬ I.Generative p :=
  fun hg => hg.1 (h p)

/-- **F — positions distinguished by their two determination bits have at most one generative
position.** -/
theorem at_most_one_generative
    (hidx : ∀ p q, (I.BoundedDetermined p ↔ I.BoundedDetermined q) →
      (I.WholeDetermined p ↔ I.WholeDetermined q) → p = q)
    {p q : Pos} (hp : I.Generative p) (hq : I.Generative q) : p = q :=
  hidx p q ⟨fun h => absurd h hp.1, fun h => absurd h hq.1⟩ ⟨fun _ => hq.2, fun _ => hp.2⟩

/-- **F — REFUTATION: a position determined by no probe at all does not generate.** The lossy pole
fails generation on the second bit rather than the first, so the two poles are excluded for
different reasons — the split is not one fact applied twice. -/
theorem lossy_does_not_generate (p : Pos) (h : I.Lossy p) : ¬ I.Generative p :=
  fun hg => h.2 hg.2

/-- **F (re-exported) — and the two bits are genuinely two.** The converse of monotonicity fails in
general: there is a carrier where the whole family determines and a sub-family does not, so
`bounded_implies_whole` has a direction. -/
theorem the_two_bits_are_two :
    ∃ (X ι : Type) (agree : ι → X → X → Prop) (S T : Set ι) (P : X → Prop),
      S ⊆ T ∧ Determines agree T P ∧ ¬ Determines agree S P :=
  whole_does_not_imply_bounded

end IrreducibilityShape

/-! ## §4b — how many positions generate is the domain's, and the vertex fixes it at one -/

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Neuro.ScopeIsIndexedByTheVertex (Mediates ReceivesFromWithin scopeAt Scope)

/-- **F — uniqueness is not a property of every shape**: two positions bearing the same content,
determined by the whole family (one probe separating everything) and by no bounded part (the empty
family), both generate. -/
theorem uniqueness_is_not_generic :
    ∃ I : IrreducibilityShape Bool, I.Generative true ∧ I.Generative false := by
  let I : IrreducibilityShape Bool :=
    { Content := Bool, Probe := Unit, agree := fun _ x y => x = y, bounded := ∅,
      whole := Set.univ, bounded_sub := Set.empty_subset _, borne := fun _ _ => True }
  have hgen : ∀ b, I.Generative b := fun b => by
    refine ⟨fun h => ?_, fun x y _ _ hxy => hxy () (Set.mem_univ _)⟩
    exact Bool.noConfusion (h true false trivial trivial (fun i hi => absurd hi (Set.notMem_empty i)))
  exact ⟨I, hgen true, hgen false⟩

/-- **F — exactly one vertex carries the limit-only scope**, computed by `scopeAt` from the two
position bits. -/
theorem exactly_one_vertex_is_limit_only : ∃! v : Vertex, scopeAt v = Scope.limitOnly := by
  refine ⟨Vertex.S, by decide, fun v hv => ?_⟩
  revert v; decide

/-- **F — a shape whose positions sit injectively at vertices, with its determination bits the
vertices' position bits (bounded = mediates, whole = receives from within), and reaching `S`, has
exactly one generative position: the one at `S`.** -/
theorem one_generative_when_indexed_by_the_vertex {Pos : Type} (I : IrreducibilityShape Pos)
    (v : Pos → Vertex) (hv : Function.Injective v)
    (hB : ∀ p, I.BoundedDetermined p ↔ Mediates (v p))
    (hW : ∀ p, I.WholeDetermined p ↔ ReceivesFromWithin (v p))
    (hS : ∃ p, v p = Vertex.S) :
    (∀ p, I.Generative p ↔ v p = Vertex.S) ∧ ∃! p, I.Generative p := by
  have key : ∀ p, I.Generative p ↔ v p = Vertex.S := by
    intro p
    show (¬ I.BoundedDetermined p ∧ I.WholeDetermined p) ↔ v p = Vertex.S
    rw [hB, hW]
    generalize v p = w
    revert w; decide
  obtain ⟨p, hp⟩ := hS
  exact ⟨key, p, (key p).mpr hp, fun q hq => hv (((key q).mp hq).trans hp.symm)⟩

/-! ## §5 — the deck's probe families, translated

`DeckLegsCarryTheTwoScopes` states its two determination bits with the five repertoire widths
written out. `Determines` quantifies over a probe set. The two are the same statement, and §6's
witness needs the translation. -/

/-- Two phases **agree under a width** when it fires them alike. -/
def deckAgree (w D₁ D₂ : ℝ) : Prop := Fires w D₁ ↔ Fires w D₂

/-- The bounded probe family: the five realised widths `{0, ⅙, ¼, ⅓, ½}`. -/
def deckBounded : Set ℝ := {0, 1/6, 1/4, 1/3, 1/2}

/-- The whole probe family: every admissible width. -/
def deckWhole : Set ℝ := {w | Admissible w}

/-- **F — the five realised widths are admissible**, so the bounded family really is part of the
whole. Discharged from the shipped `repertoire_widths_are_admissible`. -/
theorem deckBounded_sub : deckBounded ⊆ deckWhole := by
  obtain ⟨a0, a6, a4, a3, a2⟩ := repertoire_widths_are_admissible
  rintro w hw
  simp only [deckBounded, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact a0
  · exact a6
  · exact a4
  · exact a3
  · exact a2

/-- **F — `Determines` over the bounded family IS `DeterminedByFinite`.** -/
theorem determines_bounded_iff (P : ℝ → Prop) :
    Determines deckAgree deckBounded P ↔ DeterminedByFinite P := by
  constructor
  · intro h D₁ D₂ h1 h2 e0 e6 e4 e3 e2
    refine h D₁ D₂ h1 h2 ?_
    rintro w hw
    simp only [deckBounded, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact e0
    · exact e6
    · exact e4
    · exact e3
    · exact e2
  · intro h D₁ D₂ h1 h2 hall
    refine h D₁ D₂ h1 h2 ?_ ?_ ?_ ?_ ?_ <;>
      exact hall _ (by simp [deckBounded])

/-- **F — and over the whole family it IS `DeterminedByTheWhole`.** Membership of the whole family
is admissibility, so the two statements are the same one. -/
theorem determines_whole_iff (P : ℝ → Prop) :
    Determines deckAgree deckWhole P ↔ DeterminedByTheWhole P := Iff.rfl

/-! ## §6 — the deck witness -/

/-- Three regions of the deck: its two legs, and a singleton anchor. -/
inductive DeckRegion
  | departing | anchor | returning
  deriving DecidableEq, Repr

/-- What each region bears. The anchor is a singleton, and §6's note records why the deck cannot
supply a finite-exact region that is anything more. -/
def deckBorne : DeckRegion → ℝ → Prop
  | .departing => Departing
  | .anchor => fun D => D = 0
  | .returning => Returning

/-- **F — the anchor is bounded-determined**, trivially: a singleton has nothing to separate. -/
theorem anchor_boundedDetermined : Determines deckAgree deckBounded (deckBorne .anchor) := by
  intro x y hx hy _
  show x = y
  rw [show x = 0 from hx, show y = 0 from hy]

/-- **F — the departing leg is determined by neither family**, from the shipped computation. -/
theorem departing_neither :
    ¬ Determines deckAgree deckBounded (deckBorne .departing) ∧
    ¬ Determines deckAgree deckWhole (deckBorne .departing) := by
  refine ⟨fun h => departing_bits.1 ?_, fun h => departing_bits.2 ?_⟩
  · exact (determines_bounded_iff _).mp h
  · exact (determines_whole_iff _).mp h

/-- **F — and the returning leg is determined by the whole and by no bounded part.** The limit-only
profile, computed: `w = 1 − D` is admissible exactly on the return leg, which is what separates two
phases the five realised widths cannot. -/
theorem returning_limitOnly :
    ¬ Determines deckAgree deckBounded (deckBorne .returning) ∧
    Determines deckAgree deckWhole (deckBorne .returning) := by
  refine ⟨fun h => returning_bits.1 ((determines_bounded_iff _).mp h), ?_⟩
  exact (determines_whole_iff _).mpr returning_bits.2

/-- **The deck as an irreducibility shape.** -/
def deckIrreducibility : IrreducibilityShape DeckRegion where
  Content := ℝ
  Probe := ℝ
  agree := deckAgree
  bounded := deckBounded
  whole := deckWhole
  bounded_sub := deckBounded_sub
  borne := deckBorne

/-- **F — THE DECK HAS EXACTLY ONE GENERATIVE REGION.** Derived from the shipped leg computations
rather than named: the departing leg fails the second bit, the anchor fails the first, and the
returning leg is the only one with the limit-only profile. -/
theorem deck_unique_generative : ∃! p, deckIrreducibility.Generative p := by
  refine ⟨DeckRegion.returning, returning_limitOnly, ?_⟩
  rintro y ⟨hy1, hy2⟩
  cases y with
  | departing => exact absurd hy2 departing_neither.2
  | anchor => exact absurd anchor_boundedDetermined hy1
  | returning => rfl

/-- **F — so the deck's generative region is the return leg, and it is the only one.** -/
theorem deck_generative_is_the_return :
    deckIrreducibility.Generative DeckRegion.returning ∧
    ∃! p, deckIrreducibility.Generative p :=
  ⟨returning_limitOnly, deck_unique_generative⟩

/-- **F — and the deck realises all three profiles**, so the trichotomy of §3 is not a statement
about an empty classification. -/
theorem deck_realises_the_three_scopes :
    deckIrreducibility.Lossy DeckRegion.departing ∧
    deckIrreducibility.FiniteExact DeckRegion.anchor ∧
    deckIrreducibility.LimitOnly DeckRegion.returning :=
  ⟨departing_neither, anchor_boundedDetermined, returning_limitOnly⟩

/-- **F (re-exported) — the finite-exact profile is degenerate on the deck FOR A REASON.** The two
legs exhaust the deck and neither is determined at a bounded stage, so no region of the deck is
finite-exact. The anchor is a singleton because the deck cannot do better, and that is
`the_fixed_reading_has_no_deck_carrier`, not a shortcoming of this witness. -/
theorem the_deck_has_no_finite_exact_region :
    (∀ D : ℝ, 0 ≤ D → D < 1 → Departing D ∨ Returning D) ∧
    (∀ D : ℝ, ¬ (Departing D ∧ Returning D)) ∧
    (¬ DeterminedByFinite Departing) ∧ (¬ DeterminedByFinite Returning) :=
  ⟨RET.Neuro.DeckLegsCarryTheTwoScopes.legs_exhaust_the_deck,
   RET.Neuro.DeckLegsCarryTheTwoScopes.legs_are_disjoint,
   departing_bits.1, returning_bits.1⟩

/-! ## §7 — capstone -/

/-- **F (capstone) — the gluing floor is bounded determination.**

(i) The family is founded on `Determines` over an arbitrary agreement relation and an arbitrary
probe family — no arity, no cap, no numeral, and no supplied `generates`.
(ii) Determination is monotone, so the bounded bit implies the whole bit, and the fourth combination
is **empty as a theorem** — both discharged from the shipped general results rather than fielded.
(iii) The gluing floor is one line: content the bounded family determines does not generate.
(iv) The two bits give three profiles, exhaustive and exclusive, and **generation is the limit-only
one** — the same proposition, not a further condition.
(v) The bundle is constraining: if the bounded family determines everything nothing generates.
(vi) How many positions generate is the domain's: in general two can; positions distinguished by their
bits have at most one; and a shape whose positions sit injectively at vertices with the vertices'
position bits and reaching `S` has exactly one, at `S` (a conditional; no shape in the tree is yet
indexed by the vertices).
(vii) The deck inhabits it, with exactly one generative region, derived from the shipped leg
computations, and it realises all three profiles. -/
theorem the_gluing_floor_is_bounded_determination :
    (∀ {P : Type} (I : IrreducibilityShape P) (p : P),
      I.BoundedDetermined p → I.WholeDetermined p) ∧
    (∀ {P : Type} (I : IrreducibilityShape P) (p : P),
      ¬ (I.BoundedDetermined p ∧ ¬ I.WholeDetermined p)) ∧
    (∀ {P : Type} (I : IrreducibilityShape P) (p : P), I.Gluing p → ¬ I.Generative p) ∧
    (∀ {P : Type} (I : IrreducibilityShape P) (p : P), I.Generative p ↔ I.LimitOnly p) ∧
    (∀ {P : Type} (I : IrreducibilityShape P) (p : P),
      I.Lossy p ∨ I.FiniteExact p ∨ I.LimitOnly p) ∧
    (∀ {P : Type} (I : IrreducibilityShape P), (∀ p, I.BoundedDetermined p) → ∀ p, ¬ I.Generative p) ∧
    (∃ I : IrreducibilityShape Bool, I.Generative true ∧ I.Generative false) ∧
    (∀ {P : Type} (I : IrreducibilityShape P),
      (∀ p q, (I.BoundedDetermined p ↔ I.BoundedDetermined q) →
        (I.WholeDetermined p ↔ I.WholeDetermined q) → p = q) →
      ∀ p q, I.Generative p → I.Generative q → p = q) ∧
    (∀ {P : Type} (I : IrreducibilityShape P) (v : P → Vertex), Function.Injective v →
      (∀ p, I.BoundedDetermined p ↔ Mediates (v p)) →
      (∀ p, I.WholeDetermined p ↔ ReceivesFromWithin (v p)) → (∃ p, v p = Vertex.S) →
      ∃! p, I.Generative p) ∧
    (∃! p, deckIrreducibility.Generative p) ∧
    (deckIrreducibility.Lossy DeckRegion.departing ∧
      deckIrreducibility.FiniteExact DeckRegion.anchor ∧
      deckIrreducibility.LimitOnly DeckRegion.returning) :=
  ⟨fun I p => I.bounded_implies_whole p,
   fun I p => I.fourth_combination_empty p,
   fun I p h => I.gluing_floor p h,
   fun I p => I.generative_iff_limitOnly p,
   fun I p => I.three_scopes_exhaust p,
   fun I h => I.nothing_generates_when_bounded_determines_everything h,
   uniqueness_is_not_generic,
   fun I hidx p q hp hq => I.at_most_one_generative hidx hp hq,
   fun I v hv hB hW hS => (one_generative_when_indexed_by_the_vertex I v hv hB hW hS).2,
   deck_unique_generative,
   deck_realises_the_three_scopes⟩

/-! ## Axiom footprint -/

#print axioms IrreducibilityShape.bounded_implies_whole
#print axioms IrreducibilityShape.fourth_combination_empty
#print axioms IrreducibilityShape.gluing_floor
#print axioms IrreducibilityShape.generative_is_not_gluing
#print axioms IrreducibilityShape.at_most_one_generative
#print axioms uniqueness_is_not_generic
#print axioms exactly_one_vertex_is_limit_only
#print axioms one_generative_when_indexed_by_the_vertex
#print axioms deck_unique_generative
#print axioms IrreducibilityShape.generative_iff_limitOnly
#print axioms IrreducibilityShape.three_scopes_exhaust
#print axioms IrreducibilityShape.three_scopes_exclusive
#print axioms IrreducibilityShape.nothing_generates_when_bounded_determines_everything
#print axioms IrreducibilityShape.lossy_does_not_generate
#print axioms IrreducibilityShape.the_two_bits_are_two
#print axioms deckBounded_sub
#print axioms determines_bounded_iff
#print axioms determines_whole_iff
#print axioms anchor_boundedDetermined
#print axioms departing_neither
#print axioms returning_limitOnly
#print axioms deckIrreducibility
#print axioms deck_generative_is_the_return
#print axioms deck_realises_the_three_scopes
#print axioms the_deck_has_no_finite_exact_region
#print axioms the_gluing_floor_is_bounded_determination

end RET.Convergence.TheGluingFloorIsBoundedDetermination
