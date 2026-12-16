/-
Copyright (c) 2026 RET program. GPL-3.0.

# PriorityFromInitiality — Nothing is the arrow from the initial object to the terminal object;
  it is inhabited, undifferentiated, and has an arrow from its source into every carrier and from
  every carrier into its sink; priority is derived from the source's initiality

Part IX fixes what Nothing is: the arrow from the initial object to the terminal object, `0 → 1`.
So Nothing has two ends — the **source** `Source := PEmpty`, initial, and the **sink**
`Sink := PUnit`, terminal — and Nothing is the arrow between them:

  > **`Nothing := Source → Sink`.**

**Nothing is inhabited and undifferentiated.** The arrow exists (`theArrow`), and there is exactly
one (`nothing_subsingleton`): `Unique Nothing` (`nothing_unique`). Its one self-relation is the
identity (`nothing_self_relation_is_identity`, Q3), and it bears no distinguishing structure
because its inhabitants are all equal (`nothing_bears_no_distinguishing_structure`, via
`Q3SelfRelation.Q3_no_DistinguishingStructure_under_undetermined`).

**Every carrier sits on the arrow.** There is exactly one map from the source into any carrier
(`initialMap`, `initialMap_unique`) and exactly one map from any carrier into the sink
(`terminalMap`, `terminalMap_unique`), and the passage through any carrier composes to Nothing's
arrow (`passage_is_the_arrow`).

**Priority.** `Prior α β` is *a map `α → β` and none back*. Irreflexivity, asymmetry and
transitivity are theorems (`prior_isStrictOrder`). The source is prior to every inhabited carrier
(`source_prior_of_inhabited`), and in particular to every carrier bearing a distinguishing
structure (`source_prior_to_distinguishing`). Nothing's priority to distinguishing structure is
therefore its source's initiality.

**Two readings of Part I's sentence, both proved and different:** the internal reading (Nothing
bears no distinguishing structure) and the order reading (Nothing's source is prior to every carrier
that bears one) — `internal_and_order_readings`.
-/

import RET.Philosophy.Q1ImpossibilityOfAbsenceTyped
import RET.Philosophy.Q3SelfRelation
import Mathlib.Logic.IsEmpty.Basic
import Mathlib.Logic.Unique
import Mathlib.Tactic

namespace RET.Philosophy.PriorityFromInitiality

universe u

open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped (DistinguishingStructure)

/-! ## §1 — the arrow's two ends, and Nothing as the arrow between them -/

/-- **The source** of the arrow: the initial object. -/
abbrev Source : Type u := PEmpty.{u + 1}

/-- **The sink** of the arrow: the terminal object. -/
abbrev Sink : Type u := PUnit.{u + 1}

/-- **Nothing**: the arrow from the initial object to the terminal object (Part IX). -/
abbrev Nothing : Type u := Source.{u} → Sink.{u}

/-- **The arrow.** -/
def theArrow : Nothing.{u} := fun e => e.elim

/-- **F — Nothing is inhabited.** -/
theorem nothing_nonempty : Nonempty Nothing.{u} := ⟨theArrow⟩

/-- **F — there is exactly one arrow from the source to the sink.** -/
theorem nothing_subsingleton : Subsingleton Nothing.{u} :=
  ⟨fun _ _ => funext fun e => e.elim⟩

/-- **F — Nothing is a unique arrow: inhabited and undifferentiated.** -/
instance nothing_unique : Unique Nothing.{u} where
  default := theArrow
  uniq := fun _ => funext fun e => e.elim

/-- **F — every element of Nothing is the arrow.** -/
theorem nothing_is_the_arrow (f : Nothing.{u}) : f = theArrow := Subsingleton.elim _ _

/-- **F — Nothing's one self-relation is the identity** (Q3, on an inhabited carrier). -/
theorem nothing_self_relation_is_identity (f : Nothing.{u} → Nothing.{u}) : f = id :=
  RET.Philosophy.Q3SelfRelation.Q3_self_relation_is_identity f

/-! ## §2 — every carrier sits on the arrow -/

/-- The unique map from the source into a carrier. -/
def initialMap (α : Type u) : Source.{u} → α := fun e => e.elim

/-- **F — the map from the source is unique** — initiality. -/
theorem initialMap_unique (α : Type u) : Subsingleton (Source.{u} → α) :=
  ⟨fun _ _ => funext fun e => e.elim⟩

/-- The unique map from a carrier into the sink. -/
def terminalMap (α : Type u) : α → Sink.{u} := fun _ => PUnit.unit

/-- **F — the map into the sink is unique** — terminality. -/
theorem terminalMap_unique (α : Type u) : Subsingleton (α → Sink.{u}) :=
  ⟨fun _ _ => funext fun _ => rfl⟩

/-- **F — the passage through any carrier is Nothing's arrow.** Source into the carrier, carrier into
the sink: the composite is the one arrow `0 → 1`. -/
theorem passage_is_the_arrow (α : Type u) : terminalMap α ∘ initialMap α = theArrow :=
  nothing_is_the_arrow _

/-- **F — both maps exist at every carrier.** -/
theorem both_maps_exist (α : Type u) :
    Nonempty (Source.{u} → α) ∧ Nonempty (α → Sink.{u}) :=
  ⟨⟨initialMap α⟩, ⟨terminalMap α⟩⟩

/-! ## §3 — priority, and its properties as theorems -/

/-- **Structural priority.** `α` is prior to `β` when there is a map `α → β` and none back. -/
def Prior (α β : Type u) : Prop := Nonempty (α → β) ∧ IsEmpty (β → α)

/-- **F — irreflexivity.** The identity map always runs back. -/
theorem prior_irrefl (α : Type u) : ¬ Prior α α := by
  rintro ⟨-, hempty⟩
  exact hempty.elim id

/-- **F — asymmetry.** -/
theorem prior_asymm {α β : Type u} (h : Prior α β) : ¬ Prior β α := by
  rintro ⟨⟨f⟩, -⟩
  exact h.2.elim f

/-- **F — transitivity.** A backward map `γ → α` would compose with `α → β` to contradict
`IsEmpty (γ → β)`. -/
theorem prior_trans {α β γ : Type u} (hab : Prior α β) (hbc : Prior β γ) : Prior α γ := by
  obtain ⟨⟨f⟩, -⟩ := hab
  obtain ⟨⟨g⟩, hcb⟩ := hbc
  exact ⟨⟨g ∘ f⟩, ⟨fun h => hcb.elim (f ∘ h)⟩⟩

/-- **F — priority is a strict order.** -/
theorem prior_isStrictOrder :
    (∀ α : Type u, ¬ Prior α α) ∧
    (∀ {α β : Type u}, Prior α β → ¬ Prior β α) ∧
    (∀ {α β γ : Type u}, Prior α β → Prior β γ → Prior α γ) :=
  ⟨prior_irrefl, prior_asymm, prior_trans⟩

/-! ## §4 — the source is prior to whatever is inhabited -/

/-- **F — an inhabited carrier has no map into the source.** -/
theorem isEmpty_map_to_source {α : Type u} (x : α) : IsEmpty (α → Source.{u}) :=
  ⟨fun f => (f x).elim⟩

/-- **F — the source is prior to every inhabited carrier.** -/
theorem source_prior_of_inhabited {α : Type u} (x : α) : Prior Source.{u} α :=
  ⟨⟨initialMap α⟩, isEmpty_map_to_source x⟩

/-- **F — so the source is prior to Nothing**, which is inhabited by its arrow. -/
theorem source_prior_to_nothing : Prior Source.{u} Nothing.{u} :=
  source_prior_of_inhabited theArrow

/-! ## §5 — the two readings of Part I's sentence -/

/-- **F — the order reading.** A distinguishing structure carries a `yes_witness`, so its carrier is
inhabited, so Nothing's source is prior to it. -/
theorem source_prior_to_distinguishing {α : Type u}
    (h : Nonempty (DistinguishingStructure α)) : Prior Source.{u} α := by
  obtain ⟨ds⟩ := h
  obtain ⟨x, -⟩ := ds.yes_witness
  exact source_prior_of_inhabited x

/-- **F — the internal reading.** Nothing bears no distinguishing structure: it is inhabited, and
all its inhabitants are equal, so no predicate separates a yes-side from a no-side. -/
theorem nothing_bears_no_distinguishing_structure :
    ¬ Nonempty (DistinguishingStructure Nothing.{u}) :=
  RET.Philosophy.Q3SelfRelation.Q3_no_DistinguishingStructure_under_undetermined

/-- **F — the two readings are different claims.** The internal one is about structure *on*
Nothing; the order one relates Nothing's source to *other* carriers. -/
theorem internal_and_order_readings {α : Type u}
    (h : Nonempty (DistinguishingStructure α)) :
    (¬ Nonempty (DistinguishingStructure Nothing.{u})) ∧ Prior Source.{u} α :=
  ⟨nothing_bears_no_distinguishing_structure, source_prior_to_distinguishing h⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — Nothing is the arrow, and priority comes from its source.**
(i) Nothing is the arrow `Source → Sink`: inhabited, with exactly one element, whose one
self-relation is the identity.
(ii) Every carrier has exactly one map from the source and exactly one into the sink, and the passage
through it is Nothing's arrow.
(iii) Priority — a map one way and none back — is a strict order.
(iv) The source is prior to every carrier bearing a distinguishing structure, and Nothing bears
none. -/
theorem priority_from_initiality :
    Nonempty Nothing.{u} ∧ Subsingleton Nothing.{u} ∧
    (∀ f : Nothing.{u} → Nothing.{u}, f = id) ∧
    (∀ α : Type u, Subsingleton (Source.{u} → α) ∧ Subsingleton (α → Sink.{u})) ∧
    (∀ α : Type u, terminalMap α ∘ initialMap α = theArrow) ∧
    ((∀ α : Type u, ¬ Prior α α) ∧
      (∀ {α β : Type u}, Prior α β → ¬ Prior β α) ∧
      (∀ {α β γ : Type u}, Prior α β → Prior β γ → Prior α γ)) ∧
    (∀ {α : Type u}, Nonempty (DistinguishingStructure α) → Prior Source.{u} α) ∧
    (¬ Nonempty (DistinguishingStructure Nothing.{u})) :=
  ⟨nothing_nonempty, nothing_subsingleton, nothing_self_relation_is_identity,
   fun α => ⟨initialMap_unique α, terminalMap_unique α⟩, passage_is_the_arrow,
   prior_isStrictOrder, fun h => source_prior_to_distinguishing h,
   nothing_bears_no_distinguishing_structure⟩

#print axioms nothing_unique
#print axioms nothing_is_the_arrow
#print axioms nothing_self_relation_is_identity
#print axioms initialMap_unique
#print axioms terminalMap_unique
#print axioms passage_is_the_arrow
#print axioms prior_irrefl
#print axioms prior_asymm
#print axioms prior_trans
#print axioms source_prior_of_inhabited
#print axioms source_prior_to_nothing
#print axioms source_prior_to_distinguishing
#print axioms nothing_bears_no_distinguishing_structure
#print axioms priority_from_initiality

end RET.Philosophy.PriorityFromInitiality
