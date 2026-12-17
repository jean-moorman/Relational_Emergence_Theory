/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Convergence.IntrinsicRecursiveCoupling — the intrinsic recursive coupling: the self-relation of Nothing's
  arrow, its fixed point and its recurrence through the self-relation tower; at every carrier, the
  passage, the legs' distinction and the two traversals; the two self-composing cells; the four loci;
  and the carry from each rung's bedrock to the next

## §1 — the ambient's self-relation

The carrier `ircCarrier` is Nothing, the arrow `Source → Sink`. Its only endomorphism is the identity
(`ircSelfRelation_unique`, Q3), so every endomorphism fixes every point; the fixed-point object
`FixedPointSet ircSelfRelation` is equivalent to the carrier (`ircFixedPointSetEquiv`) and has one point,
the arrow (`ircFixedPoint_unique`), and it passes through Nothing (`ircFixedPointSet_passes_through_nothing`).
At every level of the self-relation tower `IterEndo ircCarrier n` the level is positive Nothing,
equivalent to the sink, with the identity its only self-relation (`the_irc_recurs`). The source is prior
to the carrier, the carrier is equivalent to the sink, and the passage from source to sink through any
carrier is the fixed point (`the_ambients_two_ends`). Each of these facts holds for any one-point type in
place of `ircCarrier`; what is particular here is that the carrier is the kernel's arrow.

## §2–§3 — at every carrier

At every carrier `β`, both legs reach `β`, each unique; every self-relation `f : β → β` keeps both legs
and, between the forward leg and the return leg, is the ambient's fixed point
(`every_carrier_self_relation_is_the_ambients_on_the_passage`, `every_carrier_self_relation_keeps_the_legs`);
both hold of every map `β → β`, because the maps out of the source and into the sink are unique.
Every distinction on `β` is `legStructure` pulled back along a map onto the legs, its sides are the legs,
and their permutations are `ℤ/2` (`TheTwoLegsAreTheMinimalBinary`). A self-relation of `β` keeps a
distinction's sides and reaches both exactly when, on the legs its points land on, it is the identity
everywhere or the reversal everywhere (`keeps_the_sides_iff_reinforces_or_reverses`), i.e. acts as one of
the two traversals (`a_carrier_self_relation_acts_as_a_traversal`); both occur (`both_modes_occur`). This
holds for any map respecting a two-colouring and reaching both colours; here the colours are the legs.
Assembled: `the_ambients_content_reaches_every_carrier`.

## §4 — the two self-composing cells

A cell composes with itself exactly when it is the ambient closure or the within closure, and then it is
its own self-composite (`the_self_relating_cells`); these are the cells the exchange of ends fixes, the
cells of degree `0`, and the legs' two composites; the leg cells do not compose with themselves; the
within closure alone mediates a within-step (`the_two_self_relations_of_the_trinary`).

## §5–§6 — the loci and the within-steps

The loci are the `2²` cells (`ircLocus_card`), one the ambient's (`the_loci_are_the_ambient_and_the_positions`);
`ircAt` is a bijection from the vertices (`ircAt_bijective`); any assignment of an endomorphism of the
ambient carrier to each IRC is the ambient's self-relation
(`every_endomorphism_assigned_to_an_irc_is_the_ambients`).
The immediate within-steps are `D → B` and `B → S`, composing to the mediated `D → S` (`immediate_steps`,
`the_immediate_steps_compose`); read at the IRCs: `ircD_steps_to_ircB`, `ircB_steps_to_ircS`,
`ircS_sends_nothing_within`, `ircA_is_the_ambient`.

## §7 — every forced advance, from bedrock to bedrock

`k` here is the stage depth of `TheCarryAndTheGluingAreForced` (`Stage k`, `2 ^ k` cells per rung,
unbounded), not `HopfTowerIsTheDoublingDepth.depth`. Every run of a `ForcedAdvance` from `bedrockAt k n`
reaches `bedrockAt k (n + 1)` at step `2 ^ k` and no `bedrockAt k n'` before
(`every_forced_run_goes_from_bedrock_to_bedrock`, through `the_advance_is_the_carry`); under every forced
advance the sink end of rung `n` advances to `bedrockAt k (n + 1)`, and the carry is a forced advance
(`the_forced_advances_from_bedrock_to_bedrock`). No theorem here relates `bedrockAt` to an `IRCCoupling`.

Capstone: `the_intrinsic_recursive_coupling`. 0-sorry, standard trio, no `native_decide`. No domain term
occurs in any statement.
-/

import RET.Philosophy.PriorityFromInitiality
import RET.Philosophy.IteratedSelfRelation
import RET.Philosophy.Q1ImpossibilityOfAbsencePositive
import RET.Philosophy.PassageThroughNothing
import RET.Philosophy.TheTwoLegsAreTheMinimalBinary
import RET.Foundations.SelfRelation
import RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
import RET.Convergence.TheCarryAndTheGluingAreForced

namespace RET.Convergence.IntrinsicRecursiveCoupling

open RET.Philosophy.PriorityFromInitiality
  (Source Sink Nothing theArrow initialMap terminalMap Prior nothing_is_the_arrow
   nothing_self_relation_is_identity source_prior_to_nothing passage_is_the_arrow nothing_nonempty
   nothing_subsingleton nothing_bears_no_distinguishing_structure)
open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped (DistinguishingStructure)
open RET.Philosophy.Q1ImpossibilityOfAbsencePositive (PositiveNothing positiveNothing_iff)
open RET.Philosophy.PriorityFromInitiality (positive_nothing_is_the_sink)
open RET.Philosophy.PassageThroughNothing (Passage a_passage_exists_iff_positive_nothing)
open RET.Philosophy.IteratedSelfRelation (IterEndo IterEndo_self_relation_canonical)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary
  (Leg legStructure sideLeg sideLeg_surjective Sides the_sides_are_the_legs the_sides_carry_z2
   every_distinction_bears_the_legs traversals reverseTraversal traversal_eq_one_or_reverse
   forward_leg_is_automatic return_leg_is_automatic the_legs_are_unique)
open RET.Foundations.SelfRelation (FixedPointSet)
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
  (Cell ambientCell sourceCell sinkCell bridgeCell closureAt rev comp legCell ends ends_bijective
   WithinStep Mediated MediatedBy the_ambient_has_no_within_step)
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Convergence.TheCarryAndTheGluingAreForced
  (Stage bedrockAt sinkEndAt next count count_next count_injective ForcedAdvance
   the_sink_end_passes_to_the_next_bedrock the_advance_is_the_carry next_is_a_forced_advance
   carryAdvance)

/-! ## §1 — the ambient's self-relation -/

/-- The IRC's ambient carrier: Nothing, the arrow `Source → Sink`. -/
abbrev ircCarrier : Type := Nothing.{0}

/-- The ambient's self-relation. -/
def ircSelfRelation : ircCarrier → ircCarrier := id

/-- **F — it is the only endomorphism of the ambient carrier** (Q3 on the arrow). -/
theorem ircSelfRelation_unique (f : ircCarrier → ircCarrier) : f = ircSelfRelation :=
  nothing_self_relation_is_identity f

/-- The ambient's fixed point: the arrow. -/
def ircFixedPoint : FixedPointSet ircSelfRelation := ⟨theArrow, rfl⟩

/-- **F — every endomorphism of the ambient carrier fixes every point.** -/
theorem every_endomorphism_fixes_everything (f : ircCarrier → ircCarrier) (x : ircCarrier) :
    x = f x := by
  rw [ircSelfRelation_unique f]; rfl

/-- **F — the fixed-point object of the ambient's self-relation is the ambient carrier** (as for the
identity on any type). -/
def ircFixedPointSetEquiv : FixedPointSet ircSelfRelation ≃ ircCarrier where
  toFun := Subtype.val
  invFun := fun x => ⟨x, rfl⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- **F — the ambient's fixed point is unique.** -/
instance ircFixedPoint_unique : Unique (FixedPointSet ircSelfRelation) where
  default := ircFixedPoint
  uniq := fun p => Subtype.ext (nothing_is_the_arrow p.val)

/-- **F — the fixed-point object passes through Nothing**: it is positive Nothing. -/
theorem ircFixedPointSet_passes_through_nothing :
    Nonempty (Passage (FixedPointSet ircSelfRelation)) :=
  (a_passage_exists_iff_positive_nothing _).mpr
    ((positiveNothing_iff _).mpr ⟨⟨ircFixedPoint⟩, inferInstance⟩)

/-- **F — every level of the self-relation tower over the ambient carrier is inhabited.** -/
theorem iterEndo_nonempty : ∀ n : ℕ, Nonempty (IterEndo ircCarrier n)
  | 0 => ⟨theArrow⟩
  | n + 1 => ⟨RET.Philosophy.IteratedSelfRelation.IterEndo.id n⟩

/-- **F — THE AMBIENT'S SELF-RELATION RECURS.** At every level `n` of the self-relation tower over the
ambient carrier, the level is positive Nothing, its self-relation is the identity and nothing else, and
it is equivalent to the arrow's sink. -/
theorem the_irc_recurs (n : ℕ) :
    PositiveNothing (IterEndo ircCarrier n) ∧
    (∀ f : IterEndo ircCarrier (n + 1), f = RET.Philosophy.IteratedSelfRelation.IterEndo.id n) ∧
    Nonempty (IterEndo ircCarrier n ≃ Sink.{0}) := by
  haveI : Subsingleton ircCarrier := nothing_subsingleton
  have hp : PositiveNothing (IterEndo ircCarrier n) :=
    (positiveNothing_iff _).mpr ⟨iterEndo_nonempty n, inferInstance⟩
  exact ⟨hp, IterEndo_self_relation_canonical n, positive_nothing_is_the_sink hp⟩

/-- **F — THE AMBIENT'S TWO ENDS.** The source is prior to the ambient carrier; the carrier is positive
Nothing, equivalent to the sink; the fixed-point object is equivalent to the carrier; at every carrier
`β` the map out of the source followed by the map into the sink is the fixed point; and the ambient cell
has both ends at Nothing, is the composite of the two leg cells, and is fixed by the exchange of its
ends. -/
theorem the_ambients_two_ends :
    Prior Source.{0} ircCarrier ∧
    Nonempty (ircCarrier ≃ Sink.{0}) ∧
    Nonempty (FixedPointSet ircSelfRelation ≃ ircCarrier) ∧
    (∀ β : Type, terminalMap β ∘ initialMap β = ircFixedPoint.val) ∧
    ((ambientCell.1 = false ∧ ambientCell.2 = false) ∧
      comp (legCell .forward) (legCell .back) rfl = ambientCell ∧
      rev ambientCell = ambientCell) := by
  haveI : Subsingleton ircCarrier := nothing_subsingleton
  refine ⟨source_prior_to_nothing,
    positive_nothing_is_the_sink ((positiveNothing_iff _).mpr ⟨nothing_nonempty, inferInstance⟩),
    ⟨ircFixedPointSetEquiv⟩, fun β => passage_is_the_arrow β, ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩

/-! ## §2 — the ambient's content at every carrier: the passage -/

/-- **F — every self-relation of a carrier sits inside the ambient's passage**: out of the source, the
carrier's self-relation, into the sink, is the ambient's fixed point — for every map `β → β`, since
`Source → Sink` has one element. -/
theorem every_carrier_self_relation_is_the_ambients_on_the_passage (β : Type) (f : β → β) :
    terminalMap β ∘ f ∘ initialMap β = ircFixedPoint.val :=
  nothing_is_the_arrow _

/-- **F — every self-relation of a carrier keeps both legs** (the legs are unique): composed after the
forward leg it is the forward leg, and the return leg composed after it is the return leg. -/
theorem every_carrier_self_relation_keeps_the_legs (β : Type) (f : β → β) :
    f ∘ initialMap β = initialMap β ∧ terminalMap β ∘ f = terminalMap β :=
  ⟨(RET.Philosophy.PriorityFromInitiality.initialMap_unique β).elim _ _,
   (RET.Philosophy.PriorityFromInitiality.terminalMap_unique β).elim _ _⟩

/-! ## §3 — the minimal binary at every carrier -/

/-- **F — A SELF-RELATION OF A CARRIER KEEPING A DISTINCTION'S SIDES REINFORCES OR REVERSES IT.** Let `f`
send points on one side of `D` to points on one side, and reach both sides. Then on the legs each point
lands on, `f` is the identity everywhere or the reversal everywhere. -/
theorem a_carrier_self_relation_reinforces_or_reverses {X : Type} (D : DistinguishingStructure X)
    (f : X → X) (hf : ∀ x y, (D.predicate x ↔ D.predicate y) → (D.predicate (f x) ↔ D.predicate (f y)))
    (hyes : ∃ x, D.predicate (f x)) (hno : ∃ x, ¬ D.predicate (f x)) :
    (∀ x, sideLeg D (f x) = sideLeg D x) ∨ (∀ x, sideLeg D (f x) = (sideLeg D x).reverse) := by
  classical
  obtain ⟨y, hy⟩ := D.yes_witness
  obtain ⟨n, hn⟩ := D.no_witness
  -- every point is on the side of `y` or of `n`
  have side : ∀ x, (D.predicate x ↔ D.predicate y) ∨ (D.predicate x ↔ D.predicate n) := by
    intro x; by_cases hx : D.predicate x
    · exact Or.inl ⟨fun _ => hy, fun _ => hx⟩
    · exact Or.inr ⟨fun h => absurd h hx, fun h => absurd h hn⟩
  -- `f y` and `f n` are on different sides, since both sides are reached
  have hdiff : ¬ (D.predicate (f y) ↔ D.predicate (f n)) := by
    intro hsame
    obtain ⟨a, ha⟩ := hyes
    obtain ⟨b, hb⟩ := hno
    have hab : ¬ (D.predicate (f a) ↔ D.predicate (f b)) := fun h => hb (h.mp ha)
    apply hab
    rcases side a with h1 | h1 <;> rcases side b with h2 | h2
    · exact (hf _ _ h1).trans (hf _ _ h2).symm
    · exact (hf _ _ h1).trans (hsame.trans (hf _ _ h2).symm)
    · exact (hf _ _ h1).trans (hsame.symm.trans (hf _ _ h2).symm)
    · exact (hf _ _ h1).trans (hf _ _ h2).symm
  by_cases hfy : D.predicate (f y)
  · left
    have hfn : ¬ D.predicate (f n) := fun h => hdiff ⟨fun _ => h, fun _ => hfy⟩
    intro x
    unfold sideLeg
    rcases side x with h | h
    · have hx : D.predicate x := h.mpr hy
      have hfx : D.predicate (f x) := (hf _ _ h).mpr hfy
      simp [hx, hfx]
    · have hx : ¬ D.predicate x := fun hx => hn (h.mp hx)
      have hfx : ¬ D.predicate (f x) := fun hfx => hfn ((hf _ _ h).mp hfx)
      simp [hx, hfx]
  · right
    have hfn : D.predicate (f n) := by
      by_contra hfn; exact hdiff ⟨fun h => absurd h hfy, fun h => absurd h hfn⟩
    intro x
    unfold sideLeg
    rcases side x with h | h
    · have hx : D.predicate x := h.mpr hy
      have hfx : ¬ D.predicate (f x) := fun hfx => hfy ((hf _ _ h).mp hfx)
      simp [hx, hfx]
    · have hx : ¬ D.predicate x := fun hx => hn (h.mp hx)
      have hfx : D.predicate (f x) := (hf _ _ h).mpr hfn
      simp [hx, hfx]

/-- **F — AND CONVERSELY**: a self-relation of a carrier that is the identity everywhere or the reversal
everywhere on the legs its points land on keeps the distinction's sides and reaches both. So keeping the
sides and reaching both is exactly reinforcing or reversing. -/
theorem keeps_the_sides_iff_reinforces_or_reverses {X : Type} (D : DistinguishingStructure X)
    (f : X → X) :
    ((∀ x y, (D.predicate x ↔ D.predicate y) → (D.predicate (f x) ↔ D.predicate (f y))) ∧
      (∃ x, D.predicate (f x)) ∧ (∃ x, ¬ D.predicate (f x))) ↔
    ((∀ x, sideLeg D (f x) = sideLeg D x) ∨ (∀ x, sideLeg D (f x) = (sideLeg D x).reverse)) := by
  have hp : ∀ x, D.predicate x ↔ sideLeg D x = .back := fun x =>
    (RET.Philosophy.TheTwoLegsAreTheMinimalBinary.distinction_is_the_legs_distinction D x).trans
      (RET.Philosophy.TheTwoLegsAreTheMinimalBinary.legStructure_predicate_iff _)
  have hs : ∀ x y, (D.predicate x ↔ D.predicate y) → sideLeg D x = sideLeg D y :=
    fun x y h => RET.Philosophy.TheTwoLegsAreTheMinimalBinary.sideLeg_respects D x y h
  constructor
  · rintro ⟨hf, hyes, hno⟩
    exact a_carrier_self_relation_reinforces_or_reverses D f hf hyes hno
  · intro h
    obtain ⟨b, hb⟩ := sideLeg_surjective D .back
    obtain ⟨w, hw⟩ := sideLeg_surjective D .forward
    rcases h with h | h
    · refine ⟨fun x y hxy => ?_, ⟨b, (hp _).mpr (by rw [h, hb])⟩,
        ⟨w, fun hc => by rw [hp, h, hw] at hc; exact Leg.forward_ne_back hc⟩⟩
      rw [hp, hp, h, h, hs x y hxy]
    · refine ⟨fun x y hxy => ?_, ⟨w, (hp _).mpr (by rw [h, hw]; rfl)⟩,
        ⟨b, fun hc => by rw [hp, h, hb] at hc; exact Leg.forward_ne_back hc⟩⟩
      rw [hp, hp, h, h, hs x y hxy]

/-- **F — so such a self-relation acts on the legs as a traversal**: one of the two traversals, the
identity or the reversal. -/
theorem a_carrier_self_relation_acts_as_a_traversal {X : Type} (D : DistinguishingStructure X)
    (f : X → X) (hf : ∀ x y, (D.predicate x ↔ D.predicate y) → (D.predicate (f x) ↔ D.predicate (f y)))
    (hyes : ∃ x, D.predicate (f x)) (hno : ∃ x, ¬ D.predicate (f x)) :
    ∃ t : traversals, ∀ x, sideLeg D (f x) = t.1 (sideLeg D x) := by
  rcases a_carrier_self_relation_reinforces_or_reverses D f hf hyes hno with h | h
  · exact ⟨1, fun x => h x⟩
  · exact ⟨reverseTraversal, fun x => h x⟩

/-- **F — both modes occur**: on the legs themselves, under their own distinction, the identity
reinforces and the reversal reverses. -/
theorem both_modes_occur :
    (∀ l : Leg, sideLeg legStructure (id l) = sideLeg legStructure l) ∧
    (∀ l : Leg, sideLeg legStructure (Leg.reverse l) = (sideLeg legStructure l).reverse) := by
  refine ⟨fun _ => rfl, fun l => ?_⟩
  have key : ∀ l : Leg, sideLeg legStructure l = l := by
    intro l
    unfold sideLeg
    by_cases h : legStructure.predicate l
    · rw [if_pos h]
      exact ((RET.Philosophy.TheTwoLegsAreTheMinimalBinary.legStructure_predicate_iff l).mp h).symm
    · rw [if_neg h]
      cases l
      · rfl
      · exact absurd ((RET.Philosophy.TheTwoLegsAreTheMinimalBinary.legStructure_predicate_iff _).mpr
          rfl) h
  rw [key, key]

/-- **F — THE AMBIENT'S CONTENT REACHES EVERY CARRIER.** At every carrier `β`:
(i) both legs reach `β`, each unique;
(ii) every self-relation of `β` sits inside the ambient's passage as its fixed point, and keeps both
legs;
(iii) every distinction on `β` is the legs' distinction carried onto it; its sides are the legs, and
their permutations are `ℤ/2`;
(iv) every self-relation of `β` keeping a distinction's sides and reaching both acts on the legs as one
of the two traversals. -/
theorem the_ambients_content_reaches_every_carrier (β : Type) :
    (Nonempty (Source.{0} → β) ∧ Nonempty (β → Sink.{0}) ∧
      Subsingleton (Source.{0} → β) ∧ Subsingleton (β → Sink.{0})) ∧
    (∀ f : β → β, terminalMap β ∘ f ∘ initialMap β = ircFixedPoint.val ∧
      f ∘ initialMap β = initialMap β ∧ terminalMap β ∘ f = terminalMap β) ∧
    (∀ D : DistinguishingStructure β,
      (∃ s : β → Leg, Function.Surjective s ∧ ∀ x, D.predicate x ↔ legStructure.predicate (s x)) ∧
      (∃ e : Sides D ≃ Leg, ∀ x : β, e (Quotient.mk _ x) = .back ↔ D.predicate x) ∧
      Nonempty (Equiv.Perm (Sides D) ≃* Multiplicative (ZMod 2))) ∧
    (∀ (D : DistinguishingStructure β) (f : β → β),
      (∀ x y, (D.predicate x ↔ D.predicate y) → (D.predicate (f x) ↔ D.predicate (f y))) →
      (∃ x, D.predicate (f x)) → (∃ x, ¬ D.predicate (f x)) →
      ∃ t : traversals, ∀ x, sideLeg D (f x) = t.1 (sideLeg D x)) :=
  ⟨⟨forward_leg_is_automatic β, return_leg_is_automatic β, (the_legs_are_unique β).1,
     (the_legs_are_unique β).2⟩,
   fun f => ⟨every_carrier_self_relation_is_the_ambients_on_the_passage β f,
     every_carrier_self_relation_keeps_the_legs β f⟩,
   fun D => ⟨every_distinction_bears_the_legs D, the_sides_are_the_legs D, the_sides_carry_z2 D⟩,
   fun D f hf hy hn => a_carrier_self_relation_acts_as_a_traversal D f hf hy hn⟩

/-! ## §4 — the trinary: the two self-relating cells -/

/-- **F — A CELL COMPOSES WITH ITSELF EXACTLY WHEN IT IS ONE OF THE TWO CLOSURES** — the ambient's
(both ends at Nothing) or the within closure (both ends within) — and then its self-composite is
itself. -/
theorem the_self_relating_cells (c : Cell) :
    (c.2 = c.1 ↔ c = ambientCell ∨ c = bridgeCell) ∧ ∀ h : c.2 = c.1, comp c c h = c := by
  refine ⟨?_, fun _ => rfl⟩
  obtain ⟨a, b⟩ := c; cases a <;> cases b <;> decide

/-- **F — THE TWO SELF-RELATIONS OF THE TRINARY.**
(i) The cells composing with themselves are exactly the ambient closure and the within closure, each
its own self-composite; they are exactly the cells the exchange of ends fixes, and exactly the cells of
degree `0`.
(ii) They are the legs' two composites: the forward leg then the return leg is the ambient closure, the
return leg then the forward leg is the within closure.
(iii) The leg cells do not compose with themselves.
(iv) The within closure is the only cell mediating a within-step.
(v) The cells other than the ambient closure number `2² − 1`. -/
theorem the_two_self_relations_of_the_trinary :
    (∀ c : Cell, (c.2 = c.1 ↔ c = ambientCell ∨ c = bridgeCell) ∧ (∀ h : c.2 = c.1, comp c c h = c) ∧
      (rev c = c ↔ c = ambientCell ∨ c = bridgeCell) ∧
      (rev c = c ↔ RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.cellDegree c = 0)) ∧
    (comp sourceCell sinkCell rfl = ambientCell ∧ comp sinkCell sourceCell rfl = bridgeCell) ∧
    (∀ l : Leg, (legCell l).2 ≠ (legCell l).1) ∧
    (∀ m p q : Cell, MediatedBy m p q → m = bridgeCell) ∧
    Fintype.card {c : Cell // c ≠ ambientCell} = 2 ^ 2 - 1 :=
  ⟨fun c => ⟨(the_self_relating_cells c).1, (the_self_relating_cells c).2,
     RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.rev_fixes_the_two_closures c,
     RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.rev_fixed_iff_degree_zero c⟩,
   RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.the_two_closures_are_the_two_composites,
   fun l => by cases l <;> decide,
   RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.the_mediator_is_unique,
   RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.positions_card⟩

/-! ## §5 — the loci -/

/-- The loci at which the IRC is instantiated: a relating's two end values. -/
abbrev IRCLocus := Cell

/-- **F — there are `2²` loci.** -/
theorem ircLocus_card : Fintype.card IRCLocus = 2 ^ 2 := by
  simp [IRCLocus, Cell, Fintype.card_prod, Fintype.card_bool]

/-- **F — exactly one locus has both ends at Nothing, the ambient's; the others number `2² − 1`.** -/
theorem the_loci_are_the_ambient_and_the_positions :
    (∀ c : IRCLocus, (c.1 = false ∧ c.2 = false) ↔ c = ambientCell) ∧
    Fintype.card {c : IRCLocus // c ≠ ambientCell} = 2 ^ 2 - 1 := by
  refine ⟨?_, RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.positions_card⟩
  intro c; obtain ⟨a, b⟩ := c; cases a <;> cases b <;> decide

/-- An **IRC**: the ambient's self-relation at a locus. -/
@[ext] structure IRCCoupling where
  locus : IRCLocus
  deriving DecidableEq

namespace IRCCoupling

/-- Its carrier. -/
abbrev carrier (_ : IRCCoupling) : Type := ircCarrier

/-- Its endomorphism. -/
def endomorphism (_ : IRCCoupling) : ircCarrier → ircCarrier := ircSelfRelation

/-- Its fixed point. -/
def fixedPointWitness (_ : IRCCoupling) : FixedPointSet ircSelfRelation := ircFixedPoint

end IRCCoupling

/-- IRCs are their loci. -/
def ircLocusEquiv : IRCCoupling ≃ IRCLocus where
  toFun := IRCCoupling.locus
  invFun := IRCCoupling.mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

instance : Fintype IRCCoupling := Fintype.ofEquiv _ ircLocusEquiv.symm

/-- **F — there are `2²` IRCs.** -/
theorem irc_card : Fintype.card IRCCoupling = 2 ^ 2 := by
  rw [Fintype.card_congr ircLocusEquiv, ircLocus_card]

/-- The IRC at a vertex: at the vertex's cell. -/
def ircAt (v : Vertex) : IRCCoupling := ⟨ends v⟩

/-- The IRC at `D`. -/
def ircD : IRCCoupling := ircAt .D
/-- The IRC at `B`. -/
def ircB : IRCCoupling := ircAt .B
/-- The IRC at `S`. -/
def ircS : IRCCoupling := ircAt .S
/-- The IRC at `A`. -/
def ircA : IRCCoupling := ircAt .A

/-- **F — every IRC is at exactly one vertex.** -/
theorem ircAt_bijective : Function.Bijective ircAt := by
  have h : ircAt = ircLocusEquiv.symm ∘ ends := rfl
  rw [h]; exact ircLocusEquiv.symm.bijective.comp ends_bijective

/-- **F — every endomorphism of the ambient carrier assigned to an IRC is the ambient's
self-relation** (`ircSelfRelation_unique`, at each IRC). -/
theorem every_endomorphism_assigned_to_an_irc_is_the_ambients (E : IRCCoupling → ircCarrier → ircCarrier)
    (i : IRCCoupling) : E i = ircSelfRelation :=
  ircSelfRelation_unique (E i)

/-! ## §6 — the within-steps between the loci -/

/-- An **immediate within-step**: a within-step no third cell mediates. -/
def ImmediateStep (p q : Cell) : Prop := WithinStep p q ∧ ¬ Mediated p q

instance (p q : Cell) : Decidable (ImmediateStep p q) := by unfold ImmediateStep; infer_instance

/-- **F — the immediate within-steps are exactly `D → B` and `B → S`.** -/
theorem immediate_steps (p q : Cell) :
    ImmediateStep p q ↔ (p = sourceCell ∧ q = bridgeCell) ∨ (p = bridgeCell ∧ q = sinkCell) := by
  revert q; revert p; decide

/-- **F — their composite is the mediated within-step `D → S`, and it is the only mediated one.** -/
theorem the_immediate_steps_compose :
    comp sourceCell bridgeCell rfl = sourceCell ∧ comp bridgeCell sinkCell rfl = sinkCell ∧
    comp (comp sourceCell bridgeCell rfl) sinkCell rfl = comp sourceCell sinkCell rfl ∧
    (∀ p q, (WithinStep p q ∧ Mediated p q) ↔ (p = sourceCell ∧ q = sinkCell)) :=
  ⟨rfl, rfl, rfl, RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.mediated_iff_source_to_sink⟩

/-- **F — `ircD` steps immediately to `ircB` and to nothing else.** -/
theorem ircD_steps_to_ircB (j : IRCCoupling) : ImmediateStep ircD.locus j.locus ↔ j = ircB := by
  rw [immediate_steps]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact IRCCoupling.ext h
    · exact absurd h (by decide)
  · rintro rfl; exact Or.inl ⟨rfl, rfl⟩

/-- **F — `ircB` steps immediately to `ircS` and to nothing else.** -/
theorem ircB_steps_to_ircS (j : IRCCoupling) : ImmediateStep ircB.locus j.locus ↔ j = ircS := by
  rw [immediate_steps]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h (by decide)
    · exact IRCCoupling.ext h
  · rintro rfl; exact Or.inr ⟨rfl, rfl⟩

/-- **F — `ircS` sends no within-step.** -/
theorem ircS_sends_nothing_within (c : Cell) : ¬ WithinStep ircS.locus c := by
  obtain ⟨a, b⟩ := c; cases a <;> cases b <;> decide

/-- **F — `ircA` is at the ambient cell: no within-step in or out, and the composite of the two leg
cells.** -/
theorem ircA_is_the_ambient :
    ircA.locus = ambientCell ∧
    (∀ c : Cell, ¬ WithinStep ircA.locus c ∧ ¬ WithinStep c ircA.locus) ∧
    comp (legCell .forward) (legCell .back) rfl = ircA.locus :=
  ⟨rfl, fun c => the_ambient_has_no_within_step c, rfl⟩

/-! ## §7 — every forced advance, from bedrock to bedrock -/

/-- **F — the carry's step adds one to the count, so `m` steps add `m`.** -/
theorem count_iterate_next {k : ℕ} (s : Stage k) (m : ℕ) : count (next^[m] s) = count s + m := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, count_next]; push_cast; ring

/-- **F — the count of `bedrockAt k n` is `n · 2 ^ k`.** -/
theorem count_bedrockAt (k : ℕ) (n : ℤ) : count (bedrockAt k n) = n * 2 ^ k := by
  simp [bedrockAt, count]

/-- **F — `next` iterated `2 ^ k` times carries `bedrockAt k n` to `bedrockAt k (n + 1)`, and no
positive number of steps below `2 ^ k` lands on any `bedrockAt k n'`.** -/
theorem next_iterate_from_bedrockAt (k : ℕ) (n : ℤ) :
    next^[2 ^ k] (bedrockAt k n) = bedrockAt k (n + 1) ∧
    ∀ m : ℕ, 0 < m → m < 2 ^ k → ∀ n' : ℤ, next^[m] (bedrockAt k n) ≠ bedrockAt k n' := by
  refine ⟨count_injective ?_, fun m h0 hm n' h => ?_⟩
  · rw [count_iterate_next, count_bedrockAt, count_bedrockAt]; push_cast; ring
  · have hc := congrArg count h
    rw [count_iterate_next, count_bedrockAt, count_bedrockAt] at hc
    have hP : (0 : ℤ) < 2 ^ k := by positivity
    have hm' : (m : ℤ) < 2 ^ k := by exact_mod_cast hm
    have h0' : (0 : ℤ) < m := by exact_mod_cast h0
    have h1 : n < n' := by
      by_contra hle; push Not at hle
      have := mul_le_mul_of_nonneg_right hle hP.le
      linarith
    have h2 : n' < n + 1 := by
      by_contra hle; push Not at hle
      have := mul_le_mul_of_nonneg_right hle hP.le
      nlinarith
    omega

/-- **F — EVERY RUN OF A FORCED ADVANCE FROM `bedrockAt k n` REACHES `bedrockAt k (n + 1)` AT STEP
`2 ^ k`, AND NO `bedrockAt k n'` BEFORE.** A run is a sequence of stages each of which the advance sends
to the next; by `the_advance_is_the_carry` each step is `next`. -/
theorem every_forced_run_goes_from_bedrock_to_bedrock {E : Type}
    {adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)} (h : ForcedAdvance E adv) (k : ℕ) (n : ℤ)
    (s : ℕ → Stage k) (h0 : s 0 = bedrockAt k n)
    (hs : ∀ i, adv k (s i) = some (Sum.inl (s (i + 1)))) :
    s (2 ^ k) = bedrockAt k (n + 1) ∧
    ∀ m : ℕ, 0 < m → m < 2 ^ k → ∀ n' : ℤ, s m ≠ bedrockAt k n' := by
  have hrun : ∀ i, s i = next^[i] (bedrockAt k n) := by
    intro i
    induction i with
    | zero => exact h0
    | succ i ih =>
      have hstep := (hs i).symm.trans (the_advance_is_the_carry h k (s i))
      have : s (i + 1) = next (s i) := Sum.inl.inj (Option.some.inj hstep)
      rw [this, ih, Function.iterate_succ_apply']
  refine ⟨by rw [hrun]; exact (next_iterate_from_bedrockAt k n).1, fun m h0m hm n' => ?_⟩
  rw [hrun]; exact (next_iterate_from_bedrockAt k n).2 m h0m hm n'

/-- **F — THE FORCED ADVANCES, FROM BEDROCK TO BEDROCK.** Under every forced advance the sink end of
rung `n` advances to `bedrockAt k (n + 1)`, and every run from `bedrockAt k n` reaches
`bedrockAt k (n + 1)` at step `2 ^ k`; and the carry is a forced advance. -/
theorem the_forced_advances_from_bedrock_to_bedrock :
    (∀ (E : Type) (adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)), ForcedAdvance E adv →
      ∀ k n, adv k (sinkEndAt k n) = some (Sum.inl (bedrockAt k (n + 1)))) ∧
    (∀ (E : Type) (adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)), ForcedAdvance E adv →
      ∀ (k : ℕ) (n : ℤ) (s : ℕ → Stage k), s 0 = bedrockAt k n →
        (∀ i, adv k (s i) = some (Sum.inl (s (i + 1)))) → s (2 ^ k) = bedrockAt k (n + 1)) ∧
    ForcedAdvance Empty carryAdvance :=
  ⟨fun _ _ h => the_sink_end_passes_to_the_next_bedrock h,
   fun _ _ h k n s h0 hs => (every_forced_run_goes_from_bedrock_to_bedrock h k n s h0 hs).1,
   next_is_a_forced_advance⟩

/-! ## §8 — capstone -/

/-- **F (capstone) — the intrinsic recursive coupling.**
(i) The ambient carrier's only endomorphism is its self-relation; the fixed-point object is equivalent
to the carrier with one point, the arrow; every level of the self-relation tower over it is positive
Nothing.
(ii) At every carrier, every self-relation sits inside the ambient's passage as its fixed point, every
distinction is the legs', and every self-relation keeping a distinction's sides acts on the legs as a
traversal.
(iii) The cells composing with themselves are exactly the ambient closure and the within closure, the
legs' two composites.
(iv) There are `2²` IRCs, at the four vertices, and every endomorphism of the ambient carrier assigned
to an IRC is the ambient's self-relation.
(v) The immediate within-steps are `D → B` and `B → S`.
(vi) Every run of a forced advance from `bedrockAt k n` reaches `bedrockAt k (n + 1)` at step `2 ^ k`. -/
theorem the_intrinsic_recursive_coupling :
    (∀ f : ircCarrier → ircCarrier, f = ircSelfRelation) ∧
    Nonempty (FixedPointSet ircSelfRelation ≃ ircCarrier) ∧
    (∀ p : FixedPointSet ircSelfRelation, p = ircFixedPoint) ∧
    (∀ n : ℕ, PositiveNothing (IterEndo ircCarrier n)) ∧
    (∀ (β : Type) (f : β → β), terminalMap β ∘ f ∘ initialMap β = ircFixedPoint.val) ∧
    (∀ (β : Type) (D : DistinguishingStructure β),
      ∃ s : β → Leg, Function.Surjective s ∧ ∀ x, D.predicate x ↔ legStructure.predicate (s x)) ∧
    (∀ (β : Type) (D : DistinguishingStructure β) (f : β → β),
      (∀ x y, (D.predicate x ↔ D.predicate y) → (D.predicate (f x) ↔ D.predicate (f y))) →
      (∃ x, D.predicate (f x)) → (∃ x, ¬ D.predicate (f x)) →
      ∃ t : traversals, ∀ x, sideLeg D (f x) = t.1 (sideLeg D x)) ∧
    (∀ c : Cell, c.2 = c.1 ↔ c = ambientCell ∨ c = bridgeCell) ∧
    Fintype.card IRCCoupling = 2 ^ 2 ∧
    Function.Bijective ircAt ∧
    (∀ (E : IRCCoupling → ircCarrier → ircCarrier) (i : IRCCoupling), E i = ircSelfRelation) ∧
    (∀ p q : Cell, ImmediateStep p q ↔
      (p = sourceCell ∧ q = bridgeCell) ∨ (p = bridgeCell ∧ q = sinkCell)) ∧
    (∀ (E : Type) (adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)), ForcedAdvance E adv →
      ∀ (k : ℕ) (n : ℤ) (s : ℕ → Stage k), s 0 = bedrockAt k n →
        (∀ i, adv k (s i) = some (Sum.inl (s (i + 1)))) → s (2 ^ k) = bedrockAt k (n + 1)) :=
  ⟨ircSelfRelation_unique, ⟨ircFixedPointSetEquiv⟩, fun _ => Subsingleton.elim _ _,
   fun n => (the_irc_recurs n).1,
   every_carrier_self_relation_is_the_ambients_on_the_passage,
   fun _ D => every_distinction_bears_the_legs D,
   fun _ D f hf hy hn => a_carrier_self_relation_acts_as_a_traversal D f hf hy hn,
   fun c => (the_self_relating_cells c).1, irc_card, ircAt_bijective,
   every_endomorphism_assigned_to_an_irc_is_the_ambients, immediate_steps,
   the_forced_advances_from_bedrock_to_bedrock.2.1⟩

#print axioms the_irc_recurs
#print axioms the_ambients_two_ends
#print axioms a_carrier_self_relation_reinforces_or_reverses
#print axioms keeps_the_sides_iff_reinforces_or_reverses
#print axioms both_modes_occur
#print axioms the_ambients_content_reaches_every_carrier
#print axioms the_two_self_relations_of_the_trinary
#print axioms next_iterate_from_bedrockAt
#print axioms every_forced_run_goes_from_bedrock_to_bedrock
#print axioms the_forced_advances_from_bedrock_to_bedrock
#print axioms the_intrinsic_recursive_coupling

end RET.Convergence.IntrinsicRecursiveCoupling
