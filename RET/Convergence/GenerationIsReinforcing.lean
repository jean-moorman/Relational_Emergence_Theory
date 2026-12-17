/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Convergence.GenerationIsReinforcing — a generative pointing into a fixed locus exists exactly
  when the locus is inhabited; the pointing runs from Nothing's sink, so it is a section of the
  locus's return leg; and exactly one of a carrier's two legs splits

## The predicate and the pointing

`Reinforcing Fix := Nonempty Fix` — the fixed locus is inhabited. The **generative pointing** into it
is a map from Nothing's sink, `GenerativePointing Fix := Sink → Fix`. A pointing exists exactly when
the locus is inhabited (`generation_iff_reinforcing`), and an empty locus admits none
(`nonReinforcing_no_generation`).

## The pointing is a section of the return leg

Every carrier has its return leg into the sink (`TheTwoLegsAreTheMinimalBinary.return_leg_is_automatic`).
A pointing followed by the return leg is the identity on the sink, because the sink has one element
(`pointing_is_a_section_of_the_return_leg`). So a generative pointing is exactly a section of the
locus's return leg (`generation_iff_the_return_leg_splits`).

Dually, the forward leg out of the source has a retraction exactly when the carrier is empty
(`forward_leg_splits_iff_isEmpty`), and of a carrier's two legs exactly one splits
(`exactly_one_leg_splits`).

No domain term occurs in any statement.
-/

import RET.Philosophy.TheTwoLegsAreTheMinimalBinary
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.GenerationIsReinforcing

open RET.Philosophy.PriorityFromInitiality (Source Sink initialMap terminalMap terminalMap_unique)

/-- **The fixed locus is inhabited.** -/
def Reinforcing (Fix : Type) : Prop := Nonempty Fix

/-- The **generative pointing** into a fixed locus: a map from Nothing's sink into it. -/
def GenerativePointing (Fix : Type) : Type := Sink.{0} → Fix

/-- **F — a generative pointing exists exactly when the locus is inhabited.** -/
theorem generation_iff_reinforcing (Fix : Type) :
    Nonempty (GenerativePointing Fix) ↔ Reinforcing Fix :=
  ⟨fun ⟨f⟩ => ⟨f RET.Philosophy.PriorityFromInitiality.sinkPoint⟩, fun ⟨a⟩ => ⟨fun _ => a⟩⟩

/-- **F — an empty locus admits no generative pointing.** -/
theorem nonReinforcing_no_generation (Fix : Type) (h : IsEmpty Fix) :
    IsEmpty (GenerativePointing Fix) :=
  ⟨fun f => h.false (f RET.Philosophy.PriorityFromInitiality.sinkPoint)⟩

/-- **F (assembled).** -/
theorem generation_is_reinforcing :
    (∀ Fix : Type, Nonempty (GenerativePointing Fix) ↔ Reinforcing Fix) ∧
      (∀ Fix : Type, IsEmpty Fix → IsEmpty (GenerativePointing Fix)) :=
  ⟨generation_iff_reinforcing, nonReinforcing_no_generation⟩

/-! ## §2 — the pointing is a section of the return leg -/

/-- **F — a generative pointing followed by the return leg is the identity on the sink.** -/
theorem pointing_is_a_section_of_the_return_leg {Fix : Type} (p : GenerativePointing Fix) :
    terminalMap Fix ∘ p = id :=
  (terminalMap_unique Sink.{0}).elim _ _

/-- **F — a generative pointing exists exactly when the locus's return leg has a section.** -/
theorem generation_iff_the_return_leg_splits (Fix : Type) :
    Nonempty (GenerativePointing Fix) ↔ ∃ s : Sink.{0} → Fix, terminalMap Fix ∘ s = id :=
  ⟨fun ⟨p⟩ => ⟨p, pointing_is_a_section_of_the_return_leg p⟩, fun ⟨s, _⟩ => ⟨s⟩⟩

/-- **F — the forward leg has a retraction exactly when the carrier is empty.** -/
theorem forward_leg_splits_iff_isEmpty (β : Type) :
    (∃ r : β → Source.{0}, r ∘ initialMap β = id) ↔ IsEmpty β := by
  constructor
  · rintro ⟨r, -⟩
    exact ⟨fun x => (r x).elim⟩
  · intro h
    exact ⟨fun x => h.elim x, funext fun e => e.elim⟩

/-- **F — the return leg has a section exactly when the carrier is inhabited.** -/
theorem return_leg_splits_iff_nonempty (β : Type) :
    (∃ s : Sink.{0} → β, terminalMap β ∘ s = id) ↔ Nonempty β :=
  (generation_iff_the_return_leg_splits β).symm.trans (generation_iff_reinforcing β)

/-- **F — of a carrier's two legs, exactly one splits.** -/
theorem exactly_one_leg_splits (β : Type) :
    ((∃ r : β → Source.{0}, r ∘ initialMap β = id) ↔
      ¬ ∃ s : Sink.{0} → β, terminalMap β ∘ s = id) := by
  rw [forward_leg_splits_iff_isEmpty, return_leg_splits_iff_nonempty]
  exact (not_nonempty_iff).symm

/-! ## §3 — capstone -/

/-- **F (capstone).**
(i) A generative pointing into a fixed locus exists exactly when the locus is inhabited, and an empty
locus admits none.
(ii) The pointing runs from Nothing's sink and is a section of the locus's return leg; a pointing
exists exactly when the return leg splits.
(iii) The forward leg splits exactly when the carrier is empty, the return leg exactly when it is
inhabited, and exactly one of the two splits. -/
theorem generation_is_reinforcing_capstone :
    (∀ Fix : Type, Nonempty (GenerativePointing Fix) ↔ Reinforcing Fix) ∧
    (∀ Fix : Type, IsEmpty Fix → IsEmpty (GenerativePointing Fix)) ∧
    (∀ (Fix : Type) (p : GenerativePointing Fix), terminalMap Fix ∘ p = id) ∧
    (∀ β : Type, (∃ r : β → Source.{0}, r ∘ initialMap β = id) ↔ IsEmpty β) ∧
    (∀ β : Type, (∃ s : Sink.{0} → β, terminalMap β ∘ s = id) ↔ Nonempty β) ∧
    (∀ β : Type, (∃ r : β → Source.{0}, r ∘ initialMap β = id) ↔
      ¬ ∃ s : Sink.{0} → β, terminalMap β ∘ s = id) :=
  ⟨generation_iff_reinforcing, nonReinforcing_no_generation,
   fun _ p => pointing_is_a_section_of_the_return_leg p,
   forward_leg_splits_iff_isEmpty, return_leg_splits_iff_nonempty, exactly_one_leg_splits⟩

#print axioms generation_is_reinforcing
#print axioms pointing_is_a_section_of_the_return_leg
#print axioms generation_iff_the_return_leg_splits
#print axioms forward_leg_splits_iff_isEmpty
#print axioms return_leg_splits_iff_nonempty
#print axioms exactly_one_leg_splits
#print axioms generation_is_reinforcing_capstone

end RET.Convergence.GenerationIsReinforcing
