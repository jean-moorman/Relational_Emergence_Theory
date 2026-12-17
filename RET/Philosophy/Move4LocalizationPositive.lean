/-
Copyright (c) 2026 RET program. GPL-3.0.

# Move4LocalizationPositive — the positive form of Move 4: positive Nothing admits no informative
  localization in any modality, by its own undifferentiation; whatever passes through Nothing inherits
  this; and every carrier sits on Nothing's arrow, reached by the forward leg and returning by the return
  leg

## §1 — the privative reading is the empty source

`Move4Localization.Move4_no_informative_localization` takes `Privation` and `Predication`; `Privation` is
exactly emptiness (`Q1ImpossibilityOfAbsencePositive.privation_iff_empty`), and the arrow's source
satisfies it, so the source admits no informative localization (`the_source_localizes_nothing`).

## §2 — positive Nothing admits no informative localization

An informative localization of a carrier into a modality lifts to a distinguishing structure on the
carrier (`Move4Localization.InformativeLocalization.toDistinguishingStructure`); positive Nothing bears
none. So positive Nothing admits no informative localization into any modality
(`positive_nothing_admits_no_informative_localization`), the arrow's sink included
(`the_sink_localizes_nothing`). A carrier passed through Nothing is positive Nothing
(`PassageThroughNothing.the_passed_carrier_is_positive_nothing`), so it admits none either
(`a_passed_carrier_admits_no_informative_localization`).

## §3 — every carrier sits on the arrow

Every carrier receives exactly one map from the source and gives exactly one map into the sink, and the
two compose to Nothing's arrow (`every_carrier_sits_on_the_arrow`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Philosophy.Move4Localization
import RET.Philosophy.PassageThroughNothing
import RET.Philosophy.TheTwoLegsAreTheMinimalBinary

namespace RET.Philosophy.Move4LocalizationPositive

open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped (DistinguishingStructure)
open RET.Philosophy.Move4Localization (InformativeLocalization)
open RET.Philosophy.Q1ImpossibilityOfAbsencePositive (PositiveNothing)
open RET.Philosophy.PriorityFromInitiality (source_is_privative sink_is_positive_nothing)
open RET.Philosophy.PassageThroughNothing (Passage the_passed_carrier_is_positive_nothing)
open RET.Philosophy.PriorityFromInitiality
  (Source Sink theArrow initialMap terminalMap initialMap_unique terminalMap_unique)

universe u

/-! ## §1 — the privative reading is the empty source -/

/-- **F — the arrow's source admits no informative localization.** -/
theorem the_source_localizes_nothing (M : Type u) (loc : DistinguishingStructure M) :
    ¬ Nonempty (InformativeLocalization Source.{u} M loc) := by
  rintro ⟨iloc⟩
  obtain ⟨e, _⟩ := iloc.yes_inhabitant
  exact e.elim

/-! ## §2 — positive Nothing admits no informative localization -/

/-- **F — POSITIVE NOTHING ADMITS NO INFORMATIVE LOCALIZATION** into any modality. -/
theorem positive_nothing_admits_no_informative_localization {α : Type u} (h : PositiveNothing α)
    (M : Type u) (loc : DistinguishingStructure M) :
    ¬ Nonempty (InformativeLocalization α M loc) :=
  fun ⟨iloc⟩ => h.undistinguished ⟨iloc.toDistinguishingStructure⟩

/-- **F — the arrow's sink admits no informative localization.** -/
theorem the_sink_localizes_nothing (M : Type u) (loc : DistinguishingStructure M) :
    ¬ Nonempty (InformativeLocalization Sink.{u} M loc) :=
  positive_nothing_admits_no_informative_localization sink_is_positive_nothing M loc

/-- **F — a carrier passed through Nothing admits no informative localization.** -/
theorem a_passed_carrier_admits_no_informative_localization {X : Type u} (P : Passage X)
    (M : Type u) (loc : DistinguishingStructure M) :
    ¬ Nonempty (InformativeLocalization X M loc) :=
  positive_nothing_admits_no_informative_localization (the_passed_carrier_is_positive_nothing P) M loc

/-! ## §3 — every carrier sits on the arrow -/

/-- **F — every carrier sits on Nothing's arrow**: one map from the source, one map into the sink,
composing to the arrow. -/
theorem every_carrier_sits_on_the_arrow (β : Type u) :
    (∀ f g : Source.{u} → β, f = g) ∧ (∀ f g : β → Sink.{u}, f = g) ∧
      terminalMap β ∘ initialMap β = theArrow :=
  ⟨fun f g => (initialMap_unique β).elim f g, fun f g => (terminalMap_unique β).elim f g,
    RET.Philosophy.TheTwoLegsAreTheMinimalBinary.the_passage_is_the_arrow β⟩

/-! ## §4 — capstone -/

/-- **F (capstone) — THE POSITIVE FORM OF MOVE 4.**

(i) The empty source admits no informative localization.
(ii) Positive Nothing — and so the arrow's sink, and every carrier passed through Nothing — admits no
informative localization into any modality.
(iii) Every carrier sits on Nothing's arrow. -/
theorem the_positive_form_of_move_four :
    (∀ (M : Type u) (loc : DistinguishingStructure M),
      ¬ Nonempty (InformativeLocalization Source.{u} M loc)) ∧
    (∀ (α : Type u), PositiveNothing α → ∀ (M : Type u) (loc : DistinguishingStructure M),
      ¬ Nonempty (InformativeLocalization α M loc)) ∧
    (∀ (M : Type u) (loc : DistinguishingStructure M),
      ¬ Nonempty (InformativeLocalization Sink.{u} M loc)) ∧
    (∀ (X : Type u), Passage X → ∀ (M : Type u) (loc : DistinguishingStructure M),
      ¬ Nonempty (InformativeLocalization X M loc)) ∧
    (∀ β : Type u, (∀ f g : Source.{u} → β, f = g) ∧ (∀ f g : β → Sink.{u}, f = g) ∧
      terminalMap β ∘ initialMap β = theArrow) :=
  ⟨the_source_localizes_nothing, fun _ h => positive_nothing_admits_no_informative_localization h,
    the_sink_localizes_nothing, fun _ P => a_passed_carrier_admits_no_informative_localization P,
    every_carrier_sits_on_the_arrow⟩

#print axioms the_source_localizes_nothing
#print axioms positive_nothing_admits_no_informative_localization
#print axioms a_passed_carrier_admits_no_informative_localization
#print axioms every_carrier_sits_on_the_arrow
#print axioms the_positive_form_of_move_four

end RET.Philosophy.Move4LocalizationPositive
