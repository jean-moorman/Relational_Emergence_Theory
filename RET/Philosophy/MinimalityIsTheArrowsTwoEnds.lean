/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Philosophy.MinimalityIsTheArrowsTwoEnds — the degrees Move 5 excludes are exactly the two ends
  of the arrow `0 → 1`, so the minimal binary's cardinality is computed rather than supplied; and the
  two ways a carrier can be minimal — least among those separating the two legs, and hosting the legs
  and nothing else — each force the other

## The bound

A separation of the two legs, `(m : Leg → G) (hsep : m .forward ≠ m .back)`, gives `2 ≤ card G`
(`leg_carrier_card_ge_two`). This module relates the upper bound `card G ≤ 2` to the two minimality
conditions below: being minimal separating is equivalent to `card G = 2`
(`minimalSeparating_iff_card_two`), and, given a separation, hosting the legs and nothing else is
equivalent to being minimal separating (`the_two_minimalities_are_one`). The group of the legs'
permutations and the monoid of the reversal's iterates are `ℤ/2` with no hypothesis
(`TheTwoLegsAreTheMinimalBinary.legPerm_is_z2`, `the_traversal_monoid_is_z2`).

## The degrees Move 5 excludes are the arrow's two ends

`Move5MinimalBinary.move5_lower_bound` excludes `Fintype.card α ≤ 1`, and a carrier of degree at most
one is empty or a point — equivalent to the arrow's **source** (`card Source = 0`) or its **sink**
(`card Sink = 1`). So `trivial_degree_iff_is_an_end`: the excluded region is exactly *the carrier is
an end of Nothing's arrow*, and `nontrivial_self_relation_iff_not_an_end`: a carrier admits a
non-trivial self-relation exactly when it is neither end.

The first degree past the sink is the sink's plus the least step a count admits
(`two_is_the_sink_plus_the_step`).

## Both minimalities

A carrier **separates the legs** when the two legs land apart in it, which holds exactly when it is
neither end (`separates_iff_not_an_end`). It can then be minimal in two ways:

  * **least among separating carriers** (`MinimalSeparating`) — `minimal_separating_card` gives
    `card G = 2`;
  * **hosting the legs and nothing else** (`Exhausts`) — `exhausting_card_le_two` gives
    `card G ≤ 2`.

Each forces the other (`the_two_minimalities_are_one`), and both give `card G = 2` and the
isomorphism to `Multiplicative (ZMod 2)` with no cardinality input (`minimal_separating_forces_z2`,
`exhausting_forces_z2`).

No domain term occurs in any statement.
-/

import RET.Philosophy.TheTwoLegsAreTheMinimalBinary

namespace RET.Philosophy.MinimalityIsTheArrowsTwoEnds

open RET.Philosophy.PriorityFromInitiality
  (Source Sink Nothing nothing_subsingleton nothing_nonempty source_isEmpty sinkPoint sink_subsingleton)
open RET.Philosophy.Move5MinimalBinary (move5_lower_bound)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg leg_card leg_carrier_card_ge_two)
open RET.Philosophy.Move5MinimalGroup (two_element_group_iso_zmod_two)

universe u

/-! ## §1 — the arrow's two ends, and their degrees -/

/-- **F — the source's degree is `0`.** -/
theorem source_degree : Fintype.card Source.{u} = 0 := rfl

/-- **F — the sink's degree is `1`.** -/
theorem sink_degree : Fintype.card Sink.{u} = 1 := rfl

/-- **F (re-exported) — the arrow between them exists and is unique.** -/
theorem the_arrow_is_unique : Nonempty Nothing.{u} ∧ Subsingleton Nothing.{u} :=
  ⟨nothing_nonempty, nothing_subsingleton⟩

/-- **F — the two ends are genuinely two.** No equivalence carries the source to the sink: one is
empty and the other inhabited. -/
theorem the_ends_are_distinct : ¬ Nonempty (Source.{u} ≃ Sink.{u}) := by
  rintro ⟨e⟩
  exact (source_isEmpty.false (e.symm sinkPoint)).elim

/-! ## §2 — the trivial degrees ARE the ends -/

/-- A carrier **is an end of the arrow** when it is equivalent to the source or to the sink. -/
def IsAnEnd (α : Type u) : Prop := Nonempty (α ≃ Source.{u}) ∨ Nonempty (α ≃ Sink.{u})

/-- **F — THE TRIVIAL DEGREES ARE EXACTLY THE ENDS.** `Fintype.card α ≤ 1` — the region Move 5's
lower bound excludes — holds precisely when the carrier is equivalent to the arrow's source or to its
sink. -/
theorem trivial_degree_iff_is_an_end (α : Type u) [Fintype α] :
    Fintype.card α ≤ 1 ↔ IsAnEnd α := by
  unfold IsAnEnd
  rw [Fintype.card_le_one_iff_subsingleton]
  constructor
  · intro hsub
    rcases isEmpty_or_nonempty α with h | h
    · exact Or.inl ⟨Equiv.equivPEmpty α⟩
    · obtain ⟨x⟩ := h
      exact Or.inr ⟨⟨fun _ => sinkPoint, fun _ => x, fun a => hsub.elim x a,
        fun u => @Subsingleton.elim _ sink_subsingleton _ _⟩⟩
  · rintro (h | h)
    · obtain ⟨e⟩ := h
      exact ⟨fun a _ => (e a).elim⟩
    · obtain ⟨e⟩ := h
      exact ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩

/-- **F — SO ADMITTING A NON-TRIVIAL SELF-RELATION IS EXACTLY NOT BEING AN END.** -/
theorem nontrivial_self_relation_iff_not_an_end (α : Type u) [Fintype α] :
    (∃ f : α → α, f ≠ id) ↔ ¬ IsAnEnd α := by
  rw [← trivial_degree_iff_is_an_end]
  constructor
  · rintro ⟨f, hf⟩ hle
    have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hle
    exact hf (funext fun x => Subsingleton.elim (f x) (id x))
  · intro hgt
    have h1 : 1 < Fintype.card α := by omega
    haveI : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp h1
    obtain ⟨a, b, hab⟩ := exists_pair_ne α
    exact ⟨fun _ => a, fun hid => hab (congrFun hid b)⟩

/-- **F — at the base universe this is Move 5's own lower bound.** -/
theorem agrees_with_move5 (α : Type) [Fintype α] (f : α → α) (hf : f ≠ id) :
    2 ≤ Fintype.card α :=
  move5_lower_bound α f hf

/-! ## §3 — the value: the sink's degree, plus the least step -/

/-- **F — the least step past the sink.** -/
theorem least_step_past_the_sink {n : ℕ} (h : 1 < n) : Fintype.card Sink.{u} + 1 ≤ n := by
  rw [sink_degree]; omega

/-- **F — a carrier that is neither end has at least that degree.** -/
theorem minimal_non_end_degree (α : Type u) [Fintype α] (h : ¬ IsAnEnd α) :
    Fintype.card Sink.{u} + 1 ≤ Fintype.card α := by
  rw [← trivial_degree_iff_is_an_end] at h
  rw [sink_degree]
  omega

/-- **F — and that degree is `2`**: the sink's degree plus the least step. -/
theorem two_is_the_sink_plus_the_step : Fintype.card Sink.{u} + 1 = 2 := by
  rw [sink_degree]

/-! ## §4 — minimality (a): least among the carriers that separate the legs -/

/-- A carrier **separates the legs** when the forward and return legs land apart in it. -/
def Separates (H : Type u) : Prop := ∃ m : Leg → H, m .forward ≠ m .back

/-- **F — SEPARATING IS EXACTLY NOT BEING AN END.** -/
theorem separates_iff_not_an_end (H : Type u) [Fintype H] : Separates H ↔ ¬ IsAnEnd H := by
  rw [← trivial_degree_iff_is_an_end]
  constructor
  · rintro ⟨m, hm⟩
    have := leg_carrier_card_ge_two m hm
    omega
  · intro hgt
    have h1 : 1 < Fintype.card H := by omega
    haveI : Nontrivial H := Fintype.one_lt_card_iff_nontrivial.mp h1
    obtain ⟨a, b, hab⟩ := exists_pair_ne H
    exact ⟨fun l => match l with | .forward => a | .back => b, hab⟩

/-- The **two legs at a carrier's universe**. -/
abbrev Modes : Type u := ULift.{u} Leg

/-- **F — the legs separate.** -/
theorem modes_separates : Separates Modes.{u} :=
  ⟨fun l => ULift.up l, fun h => by have := congrArg ULift.down h; exact absurd this (by decide)⟩

/-- **F — and their degree is two.** -/
theorem modes_card : Fintype.card Modes.{u} = 2 := by
  rw [Fintype.card_ulift]; exact leg_card

/-- **F — THE JOINT: the legs' carrier is a non-end of least degree**, its degree the sink's plus
the least step. -/
theorem the_mode_index_realizes_the_minimal_degree :
    ¬ IsAnEnd Modes.{u} ∧
    Fintype.card Modes.{u} = Fintype.card Sink.{u} + 1 ∧
    ∀ (α : Type u) [Fintype α], ¬ IsAnEnd α → Fintype.card Modes.{u} ≤ Fintype.card α := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← trivial_degree_iff_is_an_end, modes_card]; omega
  · rw [modes_card, sink_degree]
  · intro α _ h
    have hb := minimal_non_end_degree α h
    rw [sink_degree] at hb
    rw [modes_card]
    omega

/-- A carrier is **minimal separating** when it separates the legs and no separating carrier is
smaller. -/
def MinimalSeparating (G : Type u) [Fintype G] : Prop :=
  Separates G ∧ ∀ (H : Type u) [Fintype H], Separates H → Fintype.card G ≤ Fintype.card H

/-- **F — MINIMALITY COMPUTES THE DEGREE.** A minimal separating carrier has exactly two elements. -/
theorem minimal_separating_card (G : Type u) [Fintype G] (h : MinimalSeparating G) :
    Fintype.card G = 2 := by
  obtain ⟨⟨m, hm⟩, hmin⟩ := h
  have hlo : 2 ≤ Fintype.card G := leg_carrier_card_ge_two m hm
  have hhi : Fintype.card G ≤ Fintype.card Modes.{u} := hmin Modes.{u} modes_separates
  rw [modes_card] at hhi
  omega

/-- **F — MINIMALITY IS EXACTLY THE TWO-ELEMENT DEGREE.** -/
theorem minimalSeparating_iff_card_two (G : Type u) [Fintype G] :
    MinimalSeparating G ↔ Fintype.card G = 2 := by
  constructor
  · exact minimal_separating_card G
  · intro hc
    have hsep : Separates G := by
      rw [separates_iff_not_an_end, ← trivial_degree_iff_is_an_end, hc]
      omega
    refine ⟨hsep, ?_⟩
    intro H _ hH
    obtain ⟨n, hn⟩ := hH
    have := leg_carrier_card_ge_two n hn
    omega

/-- **F — ROUTE (a): the minimal separating group is `ℤ/2`, with no cardinality hypothesis.** -/
theorem minimal_separating_forces_z2 (G : Type u) [Group G] [Fintype G] (h : MinimalSeparating G) :
    Fintype.card G = 2 ∧ Nonempty (G ≃* Multiplicative (ZMod 2)) :=
  ⟨minimal_separating_card G h, two_element_group_iso_zmod_two (minimal_separating_card G h)⟩

/-! ## §5 — minimality (b): hosting the legs and nothing else -/

/-- A map from the legs **exhausts** its carrier when every element is one of the two legs' images. -/
def Exhausts {H : Type u} (m : Leg → H) : Prop := Function.Surjective m

/-- **F — a carrier hosting the legs and nothing else has at most the legs' degree.** -/
theorem exhausting_card_le_two {H : Type u} [Fintype H] (m : Leg → H) (hs : Exhausts m) :
    Fintype.card H ≤ 2 := by
  have h := Fintype.card_le_of_surjective m hs
  rwa [leg_card] at h

/-- **F — ROUTE (b): a group hosting the two legs and nothing else is `ℤ/2`, with no cardinality
hypothesis.** -/
theorem exhausting_forces_z2 (G : Type u) [Group G] [Fintype G] (m : Leg → G)
    (hsep : m .forward ≠ m .back) (hs : Exhausts m) :
    Fintype.card G = 2 ∧ Nonempty (G ≃* Multiplicative (ZMod 2)) := by
  have hc : Fintype.card G = 2 :=
    le_antisymm (exhausting_card_le_two m hs) (leg_carrier_card_ge_two m hsep)
  exact ⟨hc, two_element_group_iso_zmod_two hc⟩

/-! ## §6 — the two minimalities force each other -/

/-- **F — exhaustion gives minimality.** -/
theorem exhausting_is_minimal (G : Type u) [Fintype G] (m : Leg → G)
    (hsep : m .forward ≠ m .back) (hs : Exhausts m) : MinimalSeparating G := by
  refine ⟨⟨m, hsep⟩, ?_⟩
  intro H _ hH
  obtain ⟨n, hn⟩ := hH
  have h2 : Fintype.card G ≤ 2 := exhausting_card_le_two m hs
  have hH2 : 2 ≤ Fintype.card H := leg_carrier_card_ge_two n hn
  omega

/-- **F — and minimality gives exhaustion.** A separation is injective out of the two legs, and an
injection between carriers of equal finite degree is onto. -/
theorem minimal_separation_exhausts (G : Type u) [Fintype G] (h : MinimalSeparating G)
    (m : Leg → G) (hsep : m .forward ≠ m .back) : Exhausts m := by
  have hc : Fintype.card G = 2 := minimal_separating_card G h
  have hinj : Function.Injective m := by
    intro a b hab
    cases a <;> cases b
    · rfl
    · exact absurd hab hsep
    · exact absurd hab.symm hsep
    · rfl
  have hcard : Fintype.card Leg = Fintype.card G := by rw [leg_card, hc]
  exact ((Fintype.bijective_iff_injective_and_card m).mpr ⟨hinj, hcard⟩).2

/-- **F — SO THE TWO MINIMALITIES ARE ONE FACT.** Given a separation, being least among separating
carriers and hosting the legs and nothing else are equivalent. -/
theorem the_two_minimalities_are_one (G : Type u) [Fintype G] (m : Leg → G)
    (hsep : m .forward ≠ m .back) :
    Exhausts m ↔ MinimalSeparating G :=
  ⟨fun hs => exhausting_is_minimal G m hsep hs,
   fun h => minimal_separation_exhausts G h m hsep⟩

/-- **F — either minimality gives `card G ≤ 2`.** -/
theorem card_le_two_of_minimal_or_exhausting (G : Type u) [Fintype G] :
    (MinimalSeparating G → Fintype.card G ≤ 2) ∧
    (∀ m : Leg → G, Exhausts m → Fintype.card G ≤ 2) :=
  ⟨fun h => le_of_eq (minimal_separating_card G h), fun m hs => exhausting_card_le_two m hs⟩

/-- **F — and the legs' carrier is itself minimal separating.** -/
theorem modes_is_minimal_separating : MinimalSeparating Modes.{u} :=
  exhausting_is_minimal Modes.{u} (fun l => ULift.up l)
    (fun h => by have := congrArg ULift.down h; exact absurd this (by decide))
    (fun y => ⟨y.down, rfl⟩)

/-! ## §7 — capstone -/

/-- **F (capstone) — minimality is the arrow's two ends.**

(i) The arrow's source has degree `0` and its sink degree `1`; the arrow between them exists and is
unique, and the two ends are distinct.
(ii) The degrees Move 5 excludes are exactly those of the two ends, and a carrier admits a
non-trivial self-relation exactly when it is neither.
(iii) So the minimal non-end degree is the sink's plus the least step, `1 + 1 = 2`; separating the
legs is exactly not being an end, and the legs' carrier realizes that minimum.
(iv) Both minimalities force that degree with no cardinality input, and each forces the other.
(v) Hence the minimal group separating the legs is `Multiplicative (ZMod 2)` by either route. -/
theorem minimality_is_the_arrows_two_ends :
    (Fintype.card Source.{u} = 0 ∧ Fintype.card Sink.{u} = 1) ∧
    (Nonempty Nothing.{u} ∧ Subsingleton Nothing.{u}) ∧
    (¬ Nonempty (Source.{u} ≃ Sink.{u})) ∧
    (∀ (α : Type u) [Fintype α], Fintype.card α ≤ 1 ↔ IsAnEnd α) ∧
    (∀ (α : Type u) [Fintype α], (∃ f : α → α, f ≠ id) ↔ ¬ IsAnEnd α) ∧
    (Fintype.card Sink.{u} + 1 = 2) ∧
    (∀ (H : Type u) [Fintype H], Separates H ↔ ¬ IsAnEnd H) ∧
    (∀ (α : Type u) [Fintype α], ¬ IsAnEnd α → Fintype.card Modes.{u} ≤ Fintype.card α) ∧
    (∀ (G : Type u) [Group G] [Fintype G], MinimalSeparating G →
      Fintype.card G = 2 ∧ Nonempty (G ≃* Multiplicative (ZMod 2))) ∧
    (∀ (G : Type u) [Group G] [Fintype G] (m : Leg → G), m .forward ≠ m .back → Exhausts m →
      Fintype.card G = 2 ∧ Nonempty (G ≃* Multiplicative (ZMod 2))) ∧
    (∀ (G : Type u) [Fintype G] (m : Leg → G), m .forward ≠ m .back →
      (Exhausts m ↔ MinimalSeparating G)) :=
  ⟨⟨source_degree, sink_degree⟩,
   the_arrow_is_unique,
   the_ends_are_distinct,
   fun α _ => trivial_degree_iff_is_an_end α,
   fun α _ => nontrivial_self_relation_iff_not_an_end α,
   two_is_the_sink_plus_the_step,
   fun H _ => separates_iff_not_an_end H,
   fun α _ h => the_mode_index_realizes_the_minimal_degree.2.2 α h,
   fun G _ _ h => minimal_separating_forces_z2 G h,
   fun G _ _ m hsep hs => exhausting_forces_z2 G m hsep hs,
   fun G _ m hsep => the_two_minimalities_are_one G m hsep⟩

/-! ## Axiom footprint -/

#print axioms source_degree
#print axioms sink_degree
#print axioms the_arrow_is_unique
#print axioms the_ends_are_distinct
#print axioms trivial_degree_iff_is_an_end
#print axioms nontrivial_self_relation_iff_not_an_end
#print axioms agrees_with_move5
#print axioms least_step_past_the_sink
#print axioms minimal_non_end_degree
#print axioms two_is_the_sink_plus_the_step
#print axioms separates_iff_not_an_end
#print axioms minimalSeparating_iff_card_two
#print axioms modes_separates
#print axioms modes_card
#print axioms the_mode_index_realizes_the_minimal_degree
#print axioms minimal_separating_card
#print axioms minimal_separating_forces_z2
#print axioms exhausting_card_le_two
#print axioms exhausting_forces_z2
#print axioms exhausting_is_minimal
#print axioms minimal_separation_exhausts
#print axioms the_two_minimalities_are_one
#print axioms card_le_two_of_minimal_or_exhausting
#print axioms modes_is_minimal_separating
#print axioms minimality_is_the_arrows_two_ends

end RET.Philosophy.MinimalityIsTheArrowsTwoEnds
