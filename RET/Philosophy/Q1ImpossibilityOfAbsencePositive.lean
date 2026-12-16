/-
Copyright (c) 2026 RET program. GPL-3.0.

# Q1ImpossibilityOfAbsencePositive — the positive form of Q1: the privative conception of Nothing is
  emptiness, the source of the arrow; the positive conception is the inhabited undifferentiated sink

## §1 — the privative conception is emptiness

The typed premises of `Q1ImpossibilityOfAbsenceTyped` read as follows. `Predication α` holds of every
type, through the feature every inhabitant carries (`predication_holds`). `Privation α` holds exactly
when `α` is empty (`privation_iff_empty`). So the typed `Q1` concludes emptiness because its premise
`Privation` already is emptiness: what it refutes is the privative conception, and the privative
conception has no inhabitant. The arrow's source satisfies it (`source_is_privative`).

## §2 — the positive conception

`PositivelyCharacterized α`: some inhabitant of `α` bears a feature. It refutes `Privation α`
(`positive_refutes_privation`) and is exactly inhabitation (`positivelyCharacterized_iff_nonempty`).

`PositiveNothing α`: `α` is positively characterized and bears no distinguishing structure. Then:

* `α` is inhabited and undifferentiated (`positive_nothing_is_inhabited`,
  `positive_nothing_is_undifferentiated`, through `Q2_no_DS_implies_Undifferentiated`);
* its only self-relation is the identity (`positive_nothing_self_relation_is_identity`, Q3);
* every carrier has exactly one map into it (`positive_nothing_is_terminal`);
* it is equivalent to the arrow's sink (`positive_nothing_is_the_sink`).

Conversely an inhabited undifferentiated type satisfies both clauses (`positiveNothing_iff`), so the
two clauses say exactly "inhabited and undifferentiated" and nothing more. The arrow's sink satisfies
them (`sink_is_positive_nothing`); a two-element type does not (`bool_is_not_positive_nothing`).

## §3 — capstone

The privative conception is the empty source, the positive conception is the inhabited
undifferentiated sink, and every positive Nothing is equivalent to that sink
(`the_two_conceptions_are_the_arrows_two_ends`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Philosophy.Q1ImpossibilityOfAbsenceTyped
import RET.Philosophy.Q2Undifferentiated
import RET.Philosophy.Q3SelfRelation
import RET.Philosophy.PriorityFromInitiality

namespace RET.Philosophy.Q1ImpossibilityOfAbsencePositive

open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped
open RET.Philosophy.Q2Undifferentiated (Q2_no_DS_implies_Undifferentiated)
open RET.Philosophy.Q3SelfRelation
  (Q3_self_relation_is_identity Q3_no_DistinguishingStructure_under_undetermined)
open RET.Philosophy.PriorityFromInitiality (Source Sink)

universe u v

/-! ## §1 — the privative conception is emptiness -/

/-- The feature every inhabitant carries. -/
def trivialFeature (α : Type u) : Feature α := ⟨fun _ => True⟩

/-- **F — `Predication` holds of every type.** -/
theorem predication_holds (α : Type u) : Predication α :=
  fun _ => ⟨trivialFeature α, trivial⟩

/-- **F — `Privation` is exactly emptiness.** -/
theorem privation_iff_empty (α : Type u) : Privation α ↔ (α → False) :=
  ⟨fun h x => h (trivialFeature α) x trivial, fun h _ x _ => h x⟩

/-- **F — the arrow's source satisfies the privative conception.** -/
theorem source_is_privative : Privation Source.{u} :=
  (privation_iff_empty _).mpr fun e => e.elim

/-! ## §2 — the positive conception -/

/-- **Positively characterized**: some inhabitant bears a feature. -/
def PositivelyCharacterized (α : Type u) : Prop := ∃ x : α, ∃ f : Feature α, f.carries x

/-- **F — a positive characterization is exactly inhabitation.** -/
theorem positivelyCharacterized_iff_nonempty (α : Type u) :
    PositivelyCharacterized α ↔ Nonempty α :=
  ⟨fun ⟨x, _⟩ => ⟨x⟩, fun ⟨x⟩ => ⟨x, trivialFeature α, trivial⟩⟩

/-- **F — a positive characterization refutes the privative one.** -/
theorem positive_refutes_privation {α : Type u} (h : PositivelyCharacterized α) :
    ¬ Privation α := by
  intro hp
  obtain ⟨x, f, hf⟩ := h
  exact hp f x hf

/-- **F — the arrow's source is not positively characterized.** -/
theorem source_is_not_positive : ¬ PositivelyCharacterized Source.{u} := by
  rintro ⟨e, _⟩
  exact e.elim

/-- **Positive Nothing**: positively characterized, and bearing no distinguishing structure. -/
structure PositiveNothing (α : Type u) : Prop where
  positive : PositivelyCharacterized α
  undistinguished : ¬ Nonempty (DistinguishingStructure α)

section
variable {α : Type u} (h : PositiveNothing α)
include h

/-- **F — positive Nothing is inhabited.** -/
theorem positive_nothing_is_inhabited : Nonempty α :=
  (positivelyCharacterized_iff_nonempty α).mp h.positive

/-- **F — positive Nothing is undifferentiated.** -/
theorem positive_nothing_is_undifferentiated : Subsingleton α :=
  Q2_no_DS_implies_Undifferentiated α h.undistinguished

/-- **F — its only self-relation is the identity.** -/
theorem positive_nothing_self_relation_is_identity : ∀ f : α → α, f = id := by
  haveI := positive_nothing_is_undifferentiated h
  exact Q3_self_relation_is_identity

/-- **F — every carrier has exactly one map into positive Nothing.** -/
theorem positive_nothing_is_terminal (β : Type v) : ∃ g : β → α, ∀ k : β → α, k = g := by
  obtain ⟨x⟩ := positive_nothing_is_inhabited h
  haveI := positive_nothing_is_undifferentiated h
  exact ⟨fun _ => x, fun k => funext fun _ => Subsingleton.elim _ _⟩

/-- **F — positive Nothing is equivalent to the arrow's sink.** -/
theorem positive_nothing_is_the_sink : Nonempty (α ≃ Sink.{u}) := by
  obtain ⟨x⟩ := positive_nothing_is_inhabited h
  haveI := positive_nothing_is_undifferentiated h
  exact ⟨{ toFun := fun _ => PUnit.unit
           invFun := fun _ => x
           left_inv := fun _ => Subsingleton.elim _ _
           right_inv := fun _ => rfl }⟩

end

/-- **F — the two clauses say exactly "inhabited and undifferentiated".** -/
theorem positiveNothing_iff (α : Type u) : PositiveNothing α ↔ Nonempty α ∧ Subsingleton α := by
  constructor
  · intro h
    exact ⟨positive_nothing_is_inhabited h, positive_nothing_is_undifferentiated h⟩
  · rintro ⟨hn, hs⟩
    haveI := hs
    exact ⟨(positivelyCharacterized_iff_nonempty α).mpr hn,
      Q3_no_DistinguishingStructure_under_undetermined⟩

/-- **F — the arrow's sink is positive Nothing.** -/
theorem sink_is_positive_nothing : PositiveNothing Sink.{u} :=
  (positiveNothing_iff _).mpr ⟨⟨PUnit.unit⟩, inferInstance⟩

/-- **F — a two-element type is not positive Nothing.** -/
theorem bool_is_not_positive_nothing : ¬ PositiveNothing Bool := by
  intro h
  exact Bool.noConfusion ((positive_nothing_is_undifferentiated h).elim true false)

/-! ## §3 — capstone -/

/-- **F (capstone) — THE TWO CONCEPTIONS ARE THE ARROW'S TWO ENDS.**

(i) `Predication` holds of every type, and `Privation` is exactly emptiness.
(ii) The arrow's source satisfies the privative conception and is not positively characterized.
(iii) Positive Nothing is exactly an inhabited undifferentiated type.
(iv) The arrow's sink is positive Nothing, and every positive Nothing is equivalent to it, has the
identity as its only self-relation, and receives exactly one map from every carrier. -/
theorem the_two_conceptions_are_the_arrows_two_ends :
    (∀ α : Type u, Predication α) ∧
    (∀ α : Type u, Privation α ↔ (α → False)) ∧
    (Privation Source.{u} ∧ ¬ PositivelyCharacterized Source.{u}) ∧
    (∀ α : Type u, PositiveNothing α ↔ Nonempty α ∧ Subsingleton α) ∧
    PositiveNothing Sink.{u} ∧
    (∀ α : Type u, PositiveNothing α →
      Nonempty (α ≃ Sink.{u}) ∧ (∀ f : α → α, f = id) ∧
      (∀ β : Type u, ∃ g : β → α, ∀ k : β → α, k = g)) :=
  ⟨predication_holds, privation_iff_empty, ⟨source_is_privative, source_is_not_positive⟩,
   positiveNothing_iff, sink_is_positive_nothing,
   fun _ h => ⟨positive_nothing_is_the_sink h, positive_nothing_self_relation_is_identity h,
     fun β => positive_nothing_is_terminal h β⟩⟩

/-! ## Axiom footprint -/

#print axioms privation_iff_empty
#print axioms positive_refutes_privation
#print axioms positive_nothing_is_undifferentiated
#print axioms positive_nothing_is_terminal
#print axioms positive_nothing_is_the_sink
#print axioms positiveNothing_iff
#print axioms the_two_conceptions_are_the_arrows_two_ends

end RET.Philosophy.Q1ImpossibilityOfAbsencePositive
