/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Philosophy.TheTwoLegsAreTheMinimalBinary — the legs are the automatic (end, direction) pairs of
  Nothing's arrow; there are two of them because exactly two pairs are automatic; the group of their
  permutations and the monoid of their traversals are each `ℤ/2` and are isomorphic, traversal by
  traversal; and every distinction on every carrier is the legs' distinction carried onto it

Nothing is the arrow `Source → Sink` (`PriorityFromInitiality`), with an empty end and an inhabited
end.

## Both legs are automatic at every carrier

The map from the source into a carrier `β`, `Source → β`, and the map from `β` into the sink,
`β → Sink`, exist and are unique at **every** carrier (`forward_leg_is_automatic`,
`return_leg_is_automatic`, `the_legs_are_unique`), and they compose to Nothing's arrow
(`the_passage_is_the_arrow`).

## The automatic pairs

A map between a carrier and an end of the arrow runs **out of** the end or **into** it. For an arbitrary
type `E`:

* maps out of `E` exist at every carrier **exactly when `E` is empty** (`out_automatic_iff_isEmpty`);
* maps into `E` exist at every carrier **exactly when `E` is inhabited** (`in_automatic_iff_nonempty`).

No type is both (`no_end_carries_both`). Of the arrow's four (end, direction) pairs exactly two are
automatic — out of the source and into the sink (`automatic_iff`) — and automaticity does not depend on
the universe of the carriers tested (`automatic_univ`). `automatic_iff` makes automaticity decidable.

## The legs are the automatic pairs

`Leg` is the type of automatic (end, direction) pairs. Its two named elements are `Leg.forward`, out of
the source, and `Leg.back`, into the sink; every leg is one of them (`Leg.recOnTwo`, the eliminator used by
`cases` and `induction`). `Leg.site` is the inclusion into the four pairs; it is injective and its image is
exactly the automatic pairs (`leg_bijective_onto_automatic`). The number of legs is computed by deciding
`automatic_iff` on the four pairs (`leg_card`).

## The legs are distinguished by their ends; Nothing bears no distinction

The forward leg's end is empty and the return leg's end is inhabited (`the_legs_ends_differ`), a
distinguishing structure on the legs (`legStructure`); Nothing bears none
(`the_binary_is_not_borne_by_nothing`).

## The group of the legs' permutations

A carrier on which the two legs land apart has at least two elements (`leg_carrier_card_ge_two`). The
permutations of the legs number `(card Leg)! = 2` (`legPerm_card`), and the multiplication table at two is
forced (`TheMinimalGroupLawIsTheReturn`), so the group of the legs' permutations is `ℤ/2`
(`legPerm_is_z2`). Its non-identity element moves every leg (`legPerm_ne_one_moves_each_leg`).

A group acting faithfully on the legs, with some element moving a leg, maps isomorphically onto that
permutation group, so it is `ℤ/2` (`legs_force_z2_of_faithful`); no finiteness of the group is assumed.
Faithfulness is what bounds the group: it embeds the group in the legs' two permutations.

## The step on the legs, and the traversals

Reversing end and direction at once preserves automaticity (`reversal_preserves_automatic`), so it
carries each leg to a leg: `Leg.reverse`, an involution (`Leg.reverse_involutive`) fixing no leg
(`Leg.reverse_ne_self`), and the only map of the legs fixing none (`fixedPointFree_is_reverse`).

Each leg departs from one place and arrives at another, read off its site: running out of its end, it
departs from the end and arrives at the carrier; running into its end, it departs from the carrier and
arrives at the end (`Leg.departure`, `Leg.arrival`). No leg departs from where it arrives
(`no_leg_follows_itself`). The one leg departing from where the forward leg arrives is the return leg
(`the_leg_after_the_forward_leg`); no leg departs from where the return leg arrives, the sink
(`nothing_departs_from_the_sink`). Given a carry on places that keeps the carrier and passes the sink end
to the source end, the leg departing from the carried place of each leg's arrival is its reversal
(`successor_is_reverse_of_carry`, `successor_unique_of_carry`).

A traversal of `k` legs returns to its leg exactly when `k` is even
(`reverse_traversal_closes_iff_even`), so the least closing traversal is two legs. The traversals — the
iterates of the reversal among the maps of the legs to themselves, under composition, with no inverse
adjoined — are the identity and the reversal (`traversal_eq_one_or_reverse`); each composed with itself
is the identity (`traversal_mul_self`), so they form a group of two elements (`traversal_card`), which is
`ℤ/2` by the forced table (`the_traversal_monoid_is_z2`). Reading each traversal as the permutation it is
gives an isomorphism onto the legs' permutation group (`the_traversals_are_the_permutations`,
`traversalsEquivPerm`).

## Every distinction is the legs' distinction

For a distinguishing structure `D` on a carrier `X` of any universe, sending each point to the return leg
where `D` holds and to the forward leg where it fails is a map onto the legs along which `D` is
`legStructure` pulled back (`every_distinction_bears_the_legs`); a carrier bears a distinction exactly when
it maps onto the legs (`distinction_iff_onto_the_legs`). The sides of `D` — `X` modulo agreement of the
predicate — are the two legs (`the_sides_are_the_legs`), by the only equivalence putting `D`'s side on the
return leg (`the_sides_are_the_legs_uniquely`), and their permutations are `ℤ/2`
(`the_sides_carry_z2`).

No domain term occurs in any statement.
-/

import RET.Philosophy.PriorityFromInitiality
import RET.Philosophy.Q3SelfRelation
import RET.Philosophy.Move5MinimalBinary
import RET.Philosophy.Move5MinimalGroup
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Action.Basic

namespace RET.Philosophy.TheTwoLegsAreTheMinimalBinary

universe u v

open RET.Philosophy.PriorityFromInitiality
  (Source Sink Nothing theArrow initialMap terminalMap initialMap_unique terminalMap_unique
   nothing_is_the_arrow nothing_bears_no_distinguishing_structure source_isEmpty sink_nonempty)
open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped (DistinguishingStructure)
open RET.Philosophy.Move5MinimalBinary (MinimalBinary move5_lower_bound)
open RET.Philosophy.Move5MinimalGroup (two_element_group_iso_zmod_two)

/-! ## §1 — both legs are automatic at every carrier -/

/-- **F — the forward leg exists at every carrier**: the map from the source. -/
theorem forward_leg_is_automatic (β : Type u) : Nonempty (Source.{u} → β) :=
  ⟨initialMap β⟩

/-- **F — the return leg exists at every carrier**: the map into the sink. -/
theorem return_leg_is_automatic (β : Type u) : Nonempty (β → Sink.{u}) :=
  ⟨terminalMap β⟩

/-- **F — each leg is unique at every carrier.** -/
theorem the_legs_are_unique (β : Type u) :
    Subsingleton (Source.{u} → β) ∧ Subsingleton (β → Sink.{u}) :=
  ⟨initialMap_unique β, terminalMap_unique β⟩

/-- **F — the forward leg followed by the return leg is Nothing's arrow**, at every carrier. -/
theorem the_passage_is_the_arrow (β : Type u) : terminalMap β ∘ initialMap β = theArrow :=
  nothing_is_the_arrow _

/-- **F — at each end, the leg is the arrow itself.** The forward leg into the sink and the return
leg out of the source are both Nothing's arrow. -/
theorem the_legs_at_the_ends_are_the_arrow :
    initialMap Sink.{u} = theArrow ∧ terminalMap Source.{u} = theArrow :=
  ⟨nothing_is_the_arrow _, nothing_is_the_arrow _⟩

/-! ## §2 — the automatic pairs: out of an empty end, into an inhabited end -/

/-- **F — maps out of `E` exist at every carrier exactly when `E` is empty.** Forward: take the
carrier to be the source, so `E` maps into an empty type. Backward: an empty type maps anywhere. -/
theorem out_automatic_iff_isEmpty (E : Type u) :
    (∀ β : Type u, Nonempty (E → β)) ↔ IsEmpty E := by
  constructor
  · intro h
    obtain ⟨f⟩ := h Source.{u}
    exact ⟨fun x => source_isEmpty.false (f x)⟩
  · intro hE β
    exact ⟨fun x => hE.elim x⟩

/-- **F — maps into `E` exist at every carrier exactly when `E` is inhabited.** Forward: take the
carrier to be the sink, so `E` receives a point. Backward: send everything to a point. -/
theorem in_automatic_iff_nonempty (E : Type u) :
    (∀ β : Type u, Nonempty (β → E)) ↔ Nonempty E := by
  constructor
  · intro h
    obtain ⟨f⟩ := h Sink.{u}
    obtain ⟨y⟩ := sink_nonempty.{u}
    exact ⟨f y⟩
  · rintro ⟨e⟩ β
    exact ⟨fun _ => e⟩

/-- **F — no type carries both automatic directions.** -/
theorem no_end_carries_both (E : Type u) :
    ¬ ((∀ β : Type u, Nonempty (E → β)) ∧ (∀ β : Type u, Nonempty (β → E))) := by
  rintro ⟨h1, h2⟩
  obtain ⟨e⟩ := (in_automatic_iff_nonempty E).mp h2
  exact ((out_automatic_iff_isEmpty E).mp h1).elim e

/-- The two ends of the arrow. -/
inductive End
  | source
  | sink
  deriving DecidableEq, Fintype

/-- The two directions a map can run relative to an end. -/
inductive Dir
  | out
  | into
  deriving DecidableEq, Fintype

/-- The carrier of each end. -/
abbrev endType : End → Type u
  | .source => Source.{u}
  | .sink => Sink.{u}

/-- A direction at an end is **automatic** when maps in that direction exist at every carrier. -/
def Automatic : End → Dir → Prop
  | e, .out => ∀ β : Type u, Nonempty (endType.{u} e → β)
  | e, .into => ∀ β : Type u, Nonempty (β → endType.{u} e)

/-- **F — OF THE FOUR (END, DIRECTION) PAIRS, EXACTLY TWO ARE AUTOMATIC**: out of the source and into
the sink. -/
theorem automatic_iff (e : End) (d : Dir) :
    Automatic.{u} e d ↔ (e = .source ∧ d = .out) ∨ (e = .sink ∧ d = .into) := by
  cases e <;> cases d
  · exact ⟨fun _ => Or.inl ⟨rfl, rfl⟩,
      fun _ => (out_automatic_iff_isEmpty _).mpr source_isEmpty⟩
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨e⟩ := (in_automatic_iff_nonempty _).mp h
      exact (source_isEmpty.false e).elim
    · rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨y⟩ := sink_nonempty.{u}
      exact (((out_automatic_iff_isEmpty _).mp h).false y).elim
    · rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
  · exact ⟨fun _ => Or.inr ⟨rfl, rfl⟩,
      fun _ => (in_automatic_iff_nonempty _).mpr sink_nonempty⟩

/-- **F — automaticity does not depend on the universe of the carriers tested.** -/
theorem automatic_univ (e : End) (d : Dir) : Automatic.{u} e d ↔ Automatic.{v} e d := by
  rw [automatic_iff, automatic_iff]

/-- Automaticity is decided by `automatic_iff`. -/
instance instDecidableAutomatic (e : End) (d : Dir) : Decidable (Automatic.{u} e d) :=
  decidable_of_iff _ (automatic_iff e d).symm

/-! ## §3 — the legs are the automatic pairs -/

/-- **The legs**: the automatic (end, direction) pairs of Nothing's arrow. -/
def Leg : Type := {p : End × Dir // Automatic.{0} p.1 p.2}

instance : DecidableEq Leg :=
  inferInstanceAs (DecidableEq {p : End × Dir // Automatic.{0} p.1 p.2})

/-- The legs are enumerated by deciding automaticity on the four pairs. -/
instance : Fintype Leg :=
  inferInstanceAs (Fintype {p : End × Dir // Automatic.{0} p.1 p.2})

/-- Each leg's end and direction. -/
def Leg.site (l : Leg) : End × Dir := l.1

/-- **The forward leg**: out of the source. -/
@[match_pattern] def Leg.forward : Leg := ⟨(.source, .out), (automatic_iff _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩

/-- **The return leg**: into the sink. -/
@[match_pattern] def Leg.back : Leg := ⟨(.sink, .into), (automatic_iff _ _).mpr (Or.inr ⟨rfl, rfl⟩)⟩

/-- **F — the two legs are distinct**: their sites differ. -/
@[simp] theorem Leg.forward_ne_back : Leg.forward ≠ Leg.back := by decide

/-- **F — the two legs are distinct**, the other way round. -/
@[simp] theorem Leg.back_ne_forward : Leg.back ≠ Leg.forward := by decide

/-- **Every leg is the forward leg or the return leg** — the two automatic pairs of `automatic_iff`.
This is the eliminator `cases` and `induction` use on `Leg`. -/
@[elab_as_elim, cases_eliminator, induction_eliminator]
def Leg.recOnTwo {motive : Leg → Sort*} (l : Leg) (forward : motive .forward)
    (back : motive .back) : motive l :=
  match l with
  | .forward => forward
  | .back => back

/-- The end each leg belongs to. -/
abbrev Leg.endCarrier (l : Leg) : Type u := endType.{u} l.site.1

/-- **F — each leg is automatic.** -/
theorem leg_is_automatic (l : Leg) : Automatic.{u} l.site.1 l.site.2 :=
  (automatic_univ _ _).mp l.2

/-- **F — THE LEGS ARE EXACTLY THE AUTOMATIC PAIRS.** Distinct legs have distinct sites, and every
automatic (end, direction) pair is the site of a leg. -/
theorem leg_bijective_onto_automatic :
    Function.Injective Leg.site ∧
    ∀ e d, Automatic.{u} e d → ∃ l : Leg, l.site = (e, d) :=
  ⟨Subtype.val_injective, fun e d h => ⟨⟨(e, d), (automatic_univ _ _).mp h⟩, rfl⟩⟩

/-- **F — the number of legs is the number of automatic pairs among the four.** -/
theorem leg_card_eq_automatic_pairs :
    Fintype.card Leg = (Finset.univ.filter (fun p : End × Dir => Automatic.{0} p.1 p.2)).card :=
  Fintype.card_subtype _

/-- **F — THERE ARE TWO LEGS**, computed by deciding `automatic_iff` on the four pairs. -/
theorem leg_card : Fintype.card Leg = 2 := by decide

/-! ## §4 — the legs are distinguished by their ends; Nothing bears no distinction -/

/-- **F — the forward leg's end is empty and the return leg's end is inhabited**: Q1's refuted
conception and its surviving one. -/
theorem the_legs_ends_differ :
    IsEmpty (Leg.endCarrier.{u} .forward) ∧ Nonempty (Leg.endCarrier.{u} .back) :=
  ⟨source_isEmpty, sink_nonempty⟩

/-- **F — THE LEGS CARRY A DISTINGUISHING STRUCTURE**: "the leg's end is inhabited" holds of the
return leg and fails of the forward leg. -/
def legStructure : DistinguishingStructure Leg where
  predicate := fun l => Nonempty (Leg.endCarrier.{0} l)
  yes_witness := ⟨.back, the_legs_ends_differ.2⟩
  no_witness := ⟨.forward, fun ⟨x⟩ => the_legs_ends_differ.1.elim x⟩

/-- **F — and it is not a structure on Nothing**, which bears none. -/
theorem the_binary_is_not_borne_by_nothing :
    ¬ Nonempty (DistinguishingStructure Nothing.{u}) :=
  nothing_bears_no_distinguishing_structure

/-! ## §5 — a carrier separating the legs has at least two elements, and two is attained -/

/-- **F — any finite carrier on which the two legs land apart has at least two elements.** -/
theorem leg_carrier_card_ge_two {M : Type v} [Fintype M] (m : Leg → M)
    (hsep : m .forward ≠ m .back) : 2 ≤ Fintype.card M := by
  by_contra hle
  have hcard : Fintype.card M ≤ 1 := by omega
  have hsub : Subsingleton M := Fintype.card_le_one_iff_subsingleton.mp hcard
  exact hsep (Subsingleton.elim _ _)

/-- **F — the same bound through Move 5's own route.** -/
theorem lower_bound_via_move5 : 2 ≤ Fintype.card MinimalBinary :=
  move5_lower_bound MinimalBinary MinimalBinary.swap
    RET.Philosophy.Move5MinimalBinary.MinimalBinary.swap_ne_id

/-- **F — the legs land apart on themselves**, so the bound is attained. -/
theorem legs_are_two :
    2 ≤ Fintype.card Leg ∧ Fintype.card Leg = 2 :=
  ⟨leg_carrier_card_ge_two id (by decide), leg_card⟩

/-! ## §6 — the group of the legs' permutations is `ℤ/2` -/

/-- **F — the permutations of the legs number two**: `(card Leg)! = 2! = 2`. -/
theorem legPerm_card : Fintype.card (Equiv.Perm Leg) = 2 := by
  rw [Fintype.card_perm, leg_card]; rfl

/-- **F — THE GROUP OF THE LEGS' PERMUTATIONS IS `ℤ/2`**, by the forced table at two. -/
theorem legPerm_is_z2 : Nonempty (Equiv.Perm Leg ≃* Multiplicative (ZMod 2)) :=
  two_element_group_iso_zmod_two legPerm_card

/-- **F — a permutation of the legs other than the identity moves every leg.** -/
theorem legPerm_ne_one_moves_each_leg (σ : Equiv.Perm Leg) (hσ : σ ≠ 1) (l : Leg) : σ l ≠ l := by
  intro hl
  apply hσ
  have hother : ∀ l' : Leg, l' ≠ l → σ l' = l' := by
    intro l' hl'
    have hne : σ l' ≠ l := fun h => hl' (σ.injective (h.trans hl.symm))
    revert hl' hne
    cases l <;> cases l' <;> generalize σ _ = x <;> cases x <;> simp
  ext l'
  by_cases h : l' = l
  · rw [h, hl]; rfl
  · rw [hother l' h]; rfl

/-- **F — A GROUP ACTING FAITHFULLY ON THE LEGS, WITH AN ELEMENT MOVING A LEG, IS `ℤ/2`.** Its action
is an injective map into the legs' permutations; an element moving a leg is sent to the non-identity
permutation, so the map is onto. No finiteness of `G` is assumed. -/
theorem legs_force_z2_of_faithful {G : Type v} [Group G] [MulAction G Leg] [FaithfulSMul G Leg]
    (hmove : ∃ g : G, ∃ l : Leg, g • l ≠ l) : Nonempty (G ≃* Multiplicative (ZMod 2)) := by
  obtain ⟨g, l, hgl⟩ := hmove
  let φ : G →* Equiv.Perm Leg := MulAction.toPermHom G Leg
  have hinj : Function.Injective φ := MulAction.toPerm_injective
  have hg : φ g ≠ 1 := fun h => hgl (by
    have := congrArg (fun σ : Equiv.Perm Leg => σ l) h
    simpa [φ] using this)
  have hsurj : Function.Surjective φ := by
    intro σ
    rcases RET.Philosophy.TheMinimalGroupLawIsTheReturn.eq_one_or_eq_the_other legPerm_card hg σ
      with h | h
    · exact ⟨1, by rw [h, map_one]⟩
    · exact ⟨g, h.symm⟩
  exact ⟨(MulEquiv.ofBijective φ ⟨hinj, hsurj⟩).trans
    (RET.Philosophy.TheMinimalGroupLawIsTheReturn.theIso legPerm_card)⟩

/-! ## §7 — the step on the legs: reversing end and direction -/

/-- The other end of the arrow. -/
def End.other : End → End
  | .source => .sink
  | .sink => .source

/-- The other direction. -/
def Dir.other : Dir → Dir
  | .out => .into
  | .into => .out

/-- **F — reversing end and direction at once preserves automaticity.** -/
theorem reversal_preserves_automatic (e : End) (d : Dir) :
    Automatic.{u} e d ↔ Automatic.{u} e.other d.other := by
  rw [automatic_iff, automatic_iff]
  cases e <;> cases d <;> simp [End.other, Dir.other]

/-- **The reversal of a leg**: the leg at the other end, running in the other direction. -/
def Leg.reverse (l : Leg) : Leg :=
  ⟨(l.site.1.other, l.site.2.other), (reversal_preserves_automatic _ _).mp l.2⟩

/-- **F — the reversal carries the forward leg to the return leg.** -/
@[simp] theorem Leg.reverse_forward : Leg.forward.reverse = Leg.back := rfl

/-- **F — and the return leg to the forward leg.** -/
@[simp] theorem Leg.reverse_back : Leg.back.reverse = Leg.forward := rfl

/-- **F — the reversal is an involution.** -/
theorem Leg.reverse_involutive : Function.Involutive Leg.reverse := by
  intro l; cases l <;> rfl

/-- **F — with no fixed leg.** -/
theorem Leg.reverse_ne_self (l : Leg) : l.reverse ≠ l := by
  cases l <;> decide

/-- **F — the reversal is the only map of the legs fixing no leg.** -/
theorem fixedPointFree_is_reverse (f : Leg → Leg) (hf : ∀ l, f l ≠ l) : f = Leg.reverse := by
  funext l
  have h := hf l
  revert h
  cases l <;> generalize f _ = x <;> cases x <;> simp

/-- **The place a leg departs from**: its end, when it runs out of the end; the carrier (`none`), when
it runs into the end. -/
def Leg.departure (l : Leg) : Option End :=
  match l.site.2 with
  | .out => some l.site.1
  | .into => none

/-- **The place a leg arrives at**: the carrier (`none`), when it runs out of its end; its end, when
it runs into the end. -/
def Leg.arrival (l : Leg) : Option End :=
  match l.site.2 with
  | .out => none
  | .into => some l.site.1

/-- **F — NO LEG FOLLOWS ITSELF**: no leg departs from the place it arrives at. -/
theorem no_leg_follows_itself (l : Leg) : l.departure ≠ l.arrival := by
  cases l <;> simp [Leg.departure, Leg.arrival, Leg.site, Leg.forward, Leg.back]

/-- **F — a leg departs from an end exactly when it is the forward leg, and that end is the source.** -/
theorem departure_eq_some_iff (l : Leg) (e : End) :
    l.departure = some e ↔ l = .forward ∧ e = .source := by
  cases l <;> cases e <;> simp [Leg.departure, Leg.site, Leg.forward, Leg.back]
  all_goals decide

/-- **F — a leg departs from the carrier exactly when it is the return leg.** -/
theorem departure_eq_none_iff (l : Leg) : l.departure = none ↔ l = .back := by
  cases l <;> simp [Leg.departure, Leg.site, Leg.forward, Leg.back]
  all_goals decide

/-- **F — THE LEG AFTER THE FORWARD LEG IS THE RETURN LEG.** The forward leg arrives at the carrier,
and the one leg departing from the carrier is the return leg. -/
theorem the_leg_after_the_forward_leg (l : Leg) :
    l.departure = Leg.forward.arrival ↔ l = .back :=
  departure_eq_none_iff l

/-- **F — no leg departs from where the return leg arrives**: the return leg arrives at the sink, and
running out of the sink is not automatic (`automatic_iff`). -/
theorem nothing_departs_from_the_sink (l : Leg) : l.departure ≠ Leg.back.arrival := by
  intro h
  have h' : l.departure = some .sink := h
  rw [departure_eq_some_iff] at h'
  exact absurd h'.2 (by decide)

/-- **F — under a carry, a leg departing from the carried place of `l`'s arrival is `l`'s reversal.**
A carry `c` on places keeps the carrier and passes the sink end of one passage to the source end of
the next. -/
theorem successor_unique_of_carry (c : Option End → Option End) (hc_carrier : c none = none)
    (hc_sink : c (some .sink) = some .source) (l l' : Leg) (h : l'.departure = c l.arrival) :
    l' = l.reverse := by
  cases l
  · rw [show Leg.forward.arrival = none from rfl, hc_carrier, departure_eq_none_iff] at h
    rw [h]; rfl
  · rw [show Leg.back.arrival = some .sink from rfl, hc_sink, departure_eq_some_iff] at h
    rw [h.1]; rfl

/-- **F — under such a carry, exactly one leg departs from the carried place of each leg's arrival,
and that leg is the reversal.** -/
theorem successor_is_reverse_of_carry (c : Option End → Option End) (hc_carrier : c none = none)
    (hc_sink : c (some .sink) = some .source) (l : Leg) :
    (∃! l' : Leg, l'.departure = c l.arrival) ∧
      ∀ l' : Leg, l'.departure = c l.arrival → l' = l.reverse := by
  have hex : l.reverse.departure = c l.arrival := by
    cases l
    · show Leg.back.departure = c Leg.forward.arrival
      rw [show Leg.forward.arrival = none from rfl, hc_carrier]; rfl
    · show Leg.forward.departure = c Leg.back.arrival
      rw [show Leg.back.arrival = some .sink from rfl, hc_sink]; rfl
  exact ⟨⟨l.reverse, hex, fun l' h => successor_unique_of_carry c hc_carrier hc_sink l l' h⟩,
    fun l' h => successor_unique_of_carry c hc_carrier hc_sink l l' h⟩

/-! ## §8 — the traversals: the reversal's iterates under composition, closing at two -/

/-- The reversal as a permutation of the legs. -/
def Leg.reversePerm : Equiv.Perm Leg :=
  ⟨Leg.reverse, Leg.reverse, Leg.reverse_involutive, Leg.reverse_involutive⟩

/-- **F — the reversal is not the identity permutation.** -/
theorem reversePerm_ne_one : Leg.reversePerm ≠ 1 := by
  intro h
  have : Leg.reversePerm Leg.forward = (1 : Equiv.Perm Leg) Leg.forward := by rw [h]
  exact Leg.reverse_ne_self Leg.forward this

/-- **F — a traversal of `k` legs returns to its starting leg exactly when `k` is even.** -/
theorem reverse_traversal_closes_iff_even (k : ℕ) (l : Leg) :
    Leg.reverse^[k] l = l ↔ Even k := by
  constructor
  · intro h
    rcases Nat.even_or_odd k with he | ho
    · exact he
    · rw [Leg.reverse_involutive.iterate_odd ho] at h
      exact absurd h (Leg.reverse_ne_self l)
  · intro he
    rw [Leg.reverse_involutive.iterate_even he]
    rfl

/-- **F — the least positive closing traversal is two legs.** -/
theorem reverse_minimal_closing_traversal (k : ℕ) (hk : 0 < k) (l : Leg)
    (h : Leg.reverse^[k] l = l) : 2 ≤ k := by
  obtain ⟨r, hr⟩ := (reverse_traversal_closes_iff_even k l).mp h
  omega

/-- The reversal as a map of the legs to themselves, under composition. -/
def Leg.reverseEnd : Function.End Leg := Leg.reverse

/-- **The traversals**: the iterates of the reversal among the maps of the legs to themselves, under
composition. No inverse is adjoined. -/
def traversals : Submonoid (Function.End Leg) := Submonoid.powers Leg.reverseEnd

/-- The reversal as a traversal. -/
def reverseTraversal : traversals := ⟨Leg.reverseEnd, Submonoid.mem_powers _⟩

/-- **F — two legs close**: the reversal composed with itself is the identity map. -/
theorem reverse_mul_reverse : Leg.reverseEnd * Leg.reverseEnd = 1 :=
  funext Leg.reverse_involutive

/-- **F — the `k`-leg traversal is the identity at even `k` and the reversal at odd `k`.** -/
theorem reverse_pow (k : ℕ) :
    Leg.reverseEnd ^ k = if Even k then 1 else Leg.reverseEnd := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    by_cases hn : Even n
    · have : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr hn.add_one
      rw [if_pos hn, if_neg this, one_mul]
    · have : Even (n + 1) := (Nat.not_even_iff_odd.mp hn).add_one
      rw [if_neg hn, if_pos this, reverse_mul_reverse]

/-- **F — EVERY TRAVERSAL IS THE IDENTITY OR THE REVERSAL.** -/
theorem traversal_eq_one_or_reverse (x : traversals) : x = 1 ∨ x = reverseTraversal := by
  obtain ⟨k, hk⟩ := x.2
  change Leg.reverseEnd ^ k = x.1 at hk
  rw [reverse_pow] at hk
  by_cases he : Even k
  · rw [if_pos he] at hk
    exact Or.inl (Subtype.ext hk.symm)
  · rw [if_neg he] at hk
    exact Or.inr (Subtype.ext hk.symm)

/-- **F — the two traversals differ.** -/
theorem reverseTraversal_ne_one : reverseTraversal ≠ 1 := by
  intro h
  have h' : Leg.reverseEnd = 1 := congrArg Subtype.val h
  exact Leg.reverse_ne_self Leg.forward (congrFun h' Leg.forward)

/-- **F — every traversal composed with itself is the identity**: the return closes. -/
theorem traversal_mul_self (x : traversals) : x * x = 1 := by
  rcases traversal_eq_one_or_reverse x with rfl | rfl
  · exact one_mul 1
  · exact Subtype.ext reverse_mul_reverse

/-- The traversals form a group, each its own inverse, because each composed with itself closes. -/
instance : Group traversals :=
  { (inferInstance : Monoid traversals) with
    inv := id
    inv_mul_cancel := traversal_mul_self }

instance : Finite traversals :=
  Finite.of_injective (β := Leg → Leg) (fun x : traversals => x.1) Subtype.val_injective

noncomputable instance : Fintype traversals := Fintype.ofFinite _

/-- **F — the traversals number two.** -/
theorem traversal_card : Fintype.card traversals = 2 := by
  classical
  rw [← Finset.card_univ, Finset.card_eq_two]
  refine ⟨1, reverseTraversal, reverseTraversal_ne_one.symm, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, true_iff]
  exact traversal_eq_one_or_reverse x

/-- **F — THE TRAVERSAL MONOID IS `ℤ/2`**, by the forced table at two. -/
theorem the_traversal_monoid_is_z2 : Nonempty (traversals ≃* Multiplicative (ZMod 2)) :=
  RET.Philosophy.Move5MinimalGroup.two_element_group_iso_zmod_two traversal_card

/-- A traversal as a permutation of the legs: it is its own inverse. -/
def traversalPerm : traversals →* Equiv.Perm Leg where
  toFun x := ⟨x.1, x.1, fun l => congrFun (congrArg Subtype.val (traversal_mul_self x)) l,
    fun l => congrFun (congrArg Subtype.val (traversal_mul_self x)) l⟩
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

/-- **F — THE TRAVERSALS ARE THE PERMUTATIONS OF THE LEGS.** Reading each traversal as the permutation
it is gives an isomorphism of the traversal monoid onto the legs' permutation group. -/
theorem the_traversals_are_the_permutations :
    Function.Bijective traversalPerm ∧ ∀ (x : traversals) (l : Leg), traversalPerm x l = x.1 l := by
  refine ⟨⟨fun x y h => Subtype.ext (funext fun l => by
      have := congrArg (fun σ : Equiv.Perm Leg => σ l) h
      simpa [traversalPerm] using this), ?_⟩,
    fun _ _ => by simp [traversalPerm]⟩
  intro σ
  rcases RET.Philosophy.TheMinimalGroupLawIsTheReturn.eq_one_or_eq_the_other legPerm_card
      reversePerm_ne_one σ with h | h
  · exact ⟨1, by rw [h]; rfl⟩
  · exact ⟨reverseTraversal, by rw [h]; rfl⟩

/-- **F — so the traversal monoid and the permutation group are isomorphic**, traversal by
traversal. -/
noncomputable def traversalsEquivPerm : traversals ≃* Equiv.Perm Leg :=
  MulEquiv.ofBijective traversalPerm the_traversals_are_the_permutations.1

/-! ## §9 — every distinction, at every universe, is the legs' distinction carried onto a carrier -/

section Distinctions

variable {X : Type u}

open Classical in
/-- The leg a point of `X` lands on under a distinction: the return leg on the side where the
predicate holds — the side where `legStructure`'s predicate holds — and the forward leg on the other. -/
noncomputable def sideLeg (D : DistinguishingStructure X) (x : X) : Leg :=
  if D.predicate x then .back else .forward

/-- **F — `legStructure`'s predicate holds of the return leg and fails of the forward leg.** -/
theorem legStructure_predicate_iff (l : Leg) : legStructure.predicate l ↔ l = .back := by
  cases l
  · exact ⟨fun ⟨x⟩ => (the_legs_ends_differ.{0}.1.elim x), fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => rfl, fun _ => the_legs_ends_differ.{0}.2⟩

/-- **F — a distinction's predicate is `legStructure`'s predicate at the leg each point lands on.** -/
theorem distinction_is_the_legs_distinction (D : DistinguishingStructure X) (x : X) :
    D.predicate x ↔ legStructure.predicate (sideLeg D x) := by
  rw [legStructure_predicate_iff]
  unfold sideLeg
  by_cases h : D.predicate x
  · simp [h]
  · simp [h]

/-- **F — and every leg is landed on**: the yes-witness on the return leg, the no-witness on the
forward leg. -/
theorem sideLeg_surjective (D : DistinguishingStructure X) : Function.Surjective (sideLeg D) := by
  intro l
  cases l
  · obtain ⟨x, hx⟩ := D.no_witness
    exact ⟨x, by simp [sideLeg, hx]⟩
  · obtain ⟨x, hx⟩ := D.yes_witness
    exact ⟨x, by simp [sideLeg, hx]⟩

/-- **F — EVERY DISTINCTION IS THE LEGS' DISTINCTION CARRIED ONTO THE CARRIER.** On a carrier of any
universe, a distinguishing structure is `legStructure` pulled back along a map onto the legs. -/
theorem every_distinction_bears_the_legs (D : DistinguishingStructure X) :
    ∃ s : X → Leg, Function.Surjective s ∧ ∀ x, D.predicate x ↔ legStructure.predicate (s x) :=
  ⟨sideLeg D, sideLeg_surjective D, distinction_is_the_legs_distinction D⟩

/-- **F — a carrier bears a distinction exactly when it maps onto the legs.** -/
theorem distinction_iff_onto_the_legs :
    Nonempty (DistinguishingStructure X) ↔ ∃ s : X → Leg, Function.Surjective s := by
  constructor
  · rintro ⟨D⟩
    exact ⟨sideLeg D, sideLeg_surjective D⟩
  · rintro ⟨s, hs⟩
    obtain ⟨y, hy⟩ := hs .back
    obtain ⟨n, hn⟩ := hs .forward
    exact ⟨{ predicate := fun x => legStructure.predicate (s x)
             yes_witness := ⟨y, by rw [hy]; exact (legStructure_predicate_iff _).mpr rfl⟩
             no_witness := ⟨n, by rw [hn, legStructure_predicate_iff]; decide⟩ }⟩

/-- Two points are on the same side of a distinction when the predicate agrees on them. -/
def sameSide (D : DistinguishingStructure X) : Setoid X where
  r x y := D.predicate x ↔ D.predicate y
  iseqv := ⟨fun _ => Iff.rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- **The sides of a distinction.** -/
abbrev Sides (D : DistinguishingStructure X) : Type u := Quotient (sameSide D)

theorem sideLeg_respects (D : DistinguishingStructure X) (x y : X) (h : sameSide D x y) :
    sideLeg D x = sideLeg D y := by
  have h' : D.predicate x ↔ D.predicate y := h
  unfold sideLeg
  by_cases hx : D.predicate x
  · simp [hx, h'.mp hx]
  · have hy : ¬ D.predicate y := fun hy => hx (h'.mpr hy)
    simp [hx, hy]

/-- The leg each side lands on. -/
noncomputable def Sides.toLeg (D : DistinguishingStructure X) : Sides D → Leg :=
  Quotient.lift (sideLeg D) (sideLeg_respects D)

/-- **The sides of a distinction are the legs.** -/
noncomputable def sidesEquivLegs (D : DistinguishingStructure X) : Sides D ≃ Leg :=
  Equiv.ofBijective (Sides.toLeg D)
    ⟨by
      intro a b hab
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      rename_i x y
      apply Quotient.sound
      show D.predicate x ↔ D.predicate y
      have hab' : sideLeg D x = sideLeg D y := hab
      rw [distinction_is_the_legs_distinction D x, distinction_is_the_legs_distinction D y, hab'],
     fun l => by
      obtain ⟨x, hx⟩ := sideLeg_surjective D l
      exact ⟨Quotient.mk _ x, hx⟩⟩

/-- **F — THE SIDES OF EVERY DISTINCTION ARE THE TWO LEGS**, the predicate's side on the return leg. -/
theorem the_sides_are_the_legs (D : DistinguishingStructure X) :
    ∃ e : Sides D ≃ Leg, ∀ x : X, e (Quotient.mk _ x) = .back ↔ D.predicate x :=
  ⟨sidesEquivLegs D, fun x => by
    rw [distinction_is_the_legs_distinction D x, legStructure_predicate_iff]; rfl⟩

/-- **F — and that identification is unique.** Two equivalences of the sides with the legs that both
put the predicate's side on the return leg are equal. -/
theorem the_sides_are_the_legs_uniquely (D : DistinguishingStructure X) (e₁ e₂ : Sides D ≃ Leg)
    (h₁ : ∀ x : X, e₁ (Quotient.mk _ x) = .back ↔ D.predicate x)
    (h₂ : ∀ x : X, e₂ (Quotient.mk _ x) = .back ↔ D.predicate x) : e₁ = e₂ := by
  apply Equiv.ext
  intro q
  induction q using Quotient.inductionOn
  rename_i x
  have k₁ := h₁ x
  have k₂ := h₂ x
  generalize e₁ (Quotient.mk _ x) = a at k₁ ⊢
  generalize e₂ (Quotient.mk _ x) = b at k₂ ⊢
  by_cases hx : D.predicate x
  · rw [k₁.mpr hx, k₂.mpr hx]
  · have ha : a ≠ .back := fun h => hx (k₁.mp h)
    have hb : b ≠ .back := fun h => hx (k₂.mp h)
    revert ha hb
    cases a <;> cases b <;> simp

/-- **F — the permutations of every distinction's sides are `ℤ/2`.** -/
theorem the_sides_carry_z2 (D : DistinguishingStructure X) :
    Nonempty (Equiv.Perm (Sides D) ≃* Multiplicative (ZMod 2)) :=
  ⟨(sidesEquivLegs D).permCongrHom.trans
    (RET.Philosophy.TheMinimalGroupLawIsTheReturn.theIso legPerm_card)⟩

end Distinctions

/-! ## §10 — capstone -/

/-- **F (capstone) — the forward and return legs are the minimal binary.**

(i) Both legs exist and are unique at every carrier, and compose to Nothing's arrow; at each end the
leg is the arrow itself.
(ii) Maps out of a type exist at every carrier exactly when it is empty, maps into it exactly when it
is inhabited; of the arrow's four (end, direction) pairs exactly two are automatic.
(iii) The legs are the automatic pairs, and there are two of them.
(iv) The legs are distinguished by their ends, and Nothing bears no distinction.
(v) The group of the legs' permutations has two elements and is `ℤ/2`; a group acting faithfully on
the legs with an element moving one is `ℤ/2`.
(vi) No leg departs from where it arrives; the one leg departing from where the forward leg arrives is
the return leg, and none departs from the sink. The traversals — the reversal's iterates under
composition — are `ℤ/2` and are the legs' permutations, traversal by traversal.
(vii) Every distinction on a carrier of any universe is `legStructure` pulled back along a map onto
the legs, and its sides are the legs. -/
theorem the_two_legs_are_the_minimal_binary :
    (∀ β : Type u, Nonempty (Source.{u} → β) ∧ Nonempty (β → Sink.{u})) ∧
    (∀ β : Type u, terminalMap β ∘ initialMap β = theArrow) ∧
    (initialMap Sink.{u} = theArrow ∧ terminalMap Source.{u} = theArrow) ∧
    (∀ E : Type u, (∀ β : Type u, Nonempty (E → β)) ↔ IsEmpty E) ∧
    (∀ E : Type u, (∀ β : Type u, Nonempty (β → E)) ↔ Nonempty E) ∧
    (∀ e d, Automatic.{u} e d ↔ (e = .source ∧ d = .out) ∨ (e = .sink ∧ d = .into)) ∧
    (Function.Injective Leg.site ∧ ∀ e d, Automatic.{u} e d → ∃ l : Leg, l.site = (e, d)) ∧
    Fintype.card Leg = 2 ∧
    Nonempty (DistinguishingStructure Leg) ∧
    (¬ Nonempty (DistinguishingStructure Nothing.{u})) ∧
    Fintype.card (Equiv.Perm Leg) = 2 ∧
    Nonempty (Equiv.Perm Leg ≃* Multiplicative (ZMod 2)) ∧
    (∀ (G : Type v) (_ : Group G) (_ : MulAction G Leg) (_ : FaithfulSMul G Leg),
      (∃ g : G, ∃ l : Leg, g • l ≠ l) → Nonempty (G ≃* Multiplicative (ZMod 2))) ∧
    (∀ l : Leg, l.departure ≠ l.arrival) ∧
    (∀ l : Leg, l.departure = Leg.forward.arrival ↔ l = .back) ∧
    (∀ l : Leg, l.departure ≠ Leg.back.arrival) ∧
    Nonempty (traversals ≃* Multiplicative (ZMod 2)) ∧
    (Function.Bijective traversalPerm ∧ ∀ (x : traversals) (l : Leg), traversalPerm x l = x.1 l) ∧
    (∀ (X : Type u) (D : DistinguishingStructure X),
      ∃ s : X → Leg, Function.Surjective s ∧ ∀ x, D.predicate x ↔ legStructure.predicate (s x)) ∧
    (∀ (X : Type u) (D : DistinguishingStructure X),
      ∃ e : Sides D ≃ Leg, ∀ x : X, e (Quotient.mk _ x) = .back ↔ D.predicate x) :=
  ⟨fun β => ⟨forward_leg_is_automatic β, return_leg_is_automatic β⟩,
   the_passage_is_the_arrow, the_legs_at_the_ends_are_the_arrow,
   out_automatic_iff_isEmpty, in_automatic_iff_nonempty, automatic_iff,
   leg_bijective_onto_automatic, leg_card,
   ⟨legStructure⟩, the_binary_is_not_borne_by_nothing,
   legPerm_card, legPerm_is_z2,
   fun _ _ _ _ h => legs_force_z2_of_faithful h,
   no_leg_follows_itself, the_leg_after_the_forward_leg, nothing_departs_from_the_sink,
   the_traversal_monoid_is_z2, the_traversals_are_the_permutations,
   fun _ D => every_distinction_bears_the_legs D, fun _ D => the_sides_are_the_legs D⟩

/-! ## Axiom footprint -/

#print axioms forward_leg_is_automatic
#print axioms return_leg_is_automatic
#print axioms the_legs_are_unique
#print axioms the_passage_is_the_arrow
#print axioms the_legs_at_the_ends_are_the_arrow
#print axioms out_automatic_iff_isEmpty
#print axioms in_automatic_iff_nonempty
#print axioms no_end_carries_both
#print axioms automatic_iff
#print axioms automatic_univ
#print axioms Leg.forward_ne_back
#print axioms leg_is_automatic
#print axioms leg_bijective_onto_automatic
#print axioms leg_card_eq_automatic_pairs
#print axioms leg_card
#print axioms the_legs_ends_differ
#print axioms the_binary_is_not_borne_by_nothing
#print axioms leg_carrier_card_ge_two
#print axioms legs_are_two
#print axioms legPerm_card
#print axioms legPerm_is_z2
#print axioms legPerm_ne_one_moves_each_leg
#print axioms legs_force_z2_of_faithful
#print axioms reversal_preserves_automatic
#print axioms Leg.reverse_involutive
#print axioms Leg.reverse_ne_self
#print axioms fixedPointFree_is_reverse
#print axioms no_leg_follows_itself
#print axioms departure_eq_some_iff
#print axioms departure_eq_none_iff
#print axioms the_leg_after_the_forward_leg
#print axioms nothing_departs_from_the_sink
#print axioms successor_is_reverse_of_carry
#print axioms successor_unique_of_carry
#print axioms reversePerm_ne_one
#print axioms reverse_traversal_closes_iff_even
#print axioms reverse_minimal_closing_traversal
#print axioms reverse_mul_reverse
#print axioms reverse_pow
#print axioms traversal_eq_one_or_reverse
#print axioms reverseTraversal_ne_one
#print axioms traversal_mul_self
#print axioms traversal_card
#print axioms the_traversal_monoid_is_z2
#print axioms traversalPerm
#print axioms the_traversals_are_the_permutations
#print axioms traversalsEquivPerm
#print axioms legStructure_predicate_iff
#print axioms distinction_is_the_legs_distinction
#print axioms sideLeg_surjective
#print axioms every_distinction_bears_the_legs
#print axioms distinction_iff_onto_the_legs
#print axioms sidesEquivLegs
#print axioms the_sides_are_the_legs
#print axioms the_sides_are_the_legs_uniquely
#print axioms the_sides_carry_z2
#print axioms the_two_legs_are_the_minimal_binary

end RET.Philosophy.TheTwoLegsAreTheMinimalBinary
