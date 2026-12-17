/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.KernelIndex — the kernel's structural fields, each indexed to the shipped theorem that states
  its content

`RET.Kernel` records its framework-class and central-thesis fields as `Unit` attestations. This
module leaves that file untouched and supplies, for each field whose content a shipped theorem
states, that theorem — re-exported under the field's name and assembled into one statement the
kernel checks, in the manner of `GeometricClosureCapstone`. Nothing new is proved here.

| `RET.Kernel` field | shipped theorem |
|---|---|
| `hasInitialTerminal` | `PriorityFromInitiality.both_maps_exist`, `initialMap_unique`, `terminalMap_unique` |
| `nonLocalizable` | `Move4Localization.Move4_no_informative_localization` |
| `binaryGroupInvariants` | `NothingForcesZTwo.nothing_forces_z2`, `nothing_forces_z2_cardinality` |
| `universePolymorphism` | `MinimalityIsTheArrowsTwoEnds.nontrivial_self_relation_iff_not_an_end`, `agrees_with_move5` |
| `nothingAsInitialTerminalArrow` | `PriorityFromInitiality.Nothing`, `nothing_nonempty`, `nothing_subsingleton`, `passage_is_the_arrow` |
| `somethingFromStabilizedSelfRelation` | `PriorityFromInitiality.nothing_self_relation_is_identity`, `nothing_bears_no_distinguishing_structure`; `MinimalityIsTheArrowsTwoEnds.the_ends_are_distinct`; `TheMinimalGroupLawIsTheReturn.perm_card`, `swapPerm_ne_one`, `swapPerm_sq`, `eq_one_or_eq_the_other`, `perm_of_the_minimal_binary_is_z2` |
| `firstNonTrivialInvariantIsZTwo` | `NothingForcesZTwo.nothing_forces_z2`, `nothing_forces_z2_by_traversal` |

Axioms `{propext, Classical.choice, Quot.sound}` or less; no `native_decide`.
-/

import RET.Kernel
import RET.Philosophy.PriorityFromInitiality
import RET.Philosophy.Move4Localization
import RET.Philosophy.NothingForcesZTwo
import RET.Philosophy.MinimalityIsTheArrowsTwoEnds
import RET.Philosophy.TheTwoLegsAreTheMinimalBinary
import RET.Philosophy.TheMinimalGroupLawIsTheReturn

set_option linter.unusedVariables false

namespace RET.KernelIndex

universe u

open RET.Philosophy.PriorityFromInitiality
  (Source Sink Nothing theArrow initialMap terminalMap)
open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped (Privation Predication DistinguishingStructure)
open RET.Philosophy.Move4Localization (InformativeLocalization)
open RET.Philosophy.MinimalityIsTheArrowsTwoEnds (IsAnEnd)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (End Leg traversals)
open RET.Philosophy.Move5MinimalBinary (MinimalBinary)
open RET.Philosophy.TheMinimalGroupLawIsTheReturn (swapPerm)

/-! ## Framework class -/

/-- **`hasInitialTerminal`** — the source is initial and the sink terminal: at every carrier the map
out of the source and the map into the sink exist and are unique. -/
theorem hasInitialTerminal :
    (∀ α : Type u, Nonempty (Source.{u} → α) ∧ Subsingleton (Source.{u} → α)) ∧
    (∀ α : Type u, Nonempty (α → Sink.{u}) ∧ Subsingleton (α → Sink.{u})) :=
  ⟨fun α => ⟨(RET.Philosophy.PriorityFromInitiality.both_maps_exist α).1,
     RET.Philosophy.PriorityFromInitiality.initialMap_unique α⟩,
   fun α => ⟨(RET.Philosophy.PriorityFromInitiality.both_maps_exist α).2,
     RET.Philosophy.PriorityFromInitiality.terminalMap_unique α⟩⟩

/-- **`nonLocalizable`** — under Privation and Predication a carrier admits no informative
localization into any modality carrying a distinguishing structure. -/
theorem nonLocalizable :
    ∀ (α M : Type u) (loc : DistinguishingStructure M),
      Privation α → Predication α → ¬ Nonempty (InformativeLocalization α M loc) :=
  RET.Philosophy.Move4Localization.Move4_no_informative_localization

/-- **`binaryGroupInvariants`** — the group of the permutations of the two legs has two elements
and is `Multiplicative (ZMod 2)`. -/
theorem binaryGroupInvariants :
    Fintype.card (Equiv.Perm Leg) = 2 ∧ Nonempty (Equiv.Perm Leg ≃* Multiplicative (ZMod 2)) :=
  ⟨RET.Philosophy.NothingForcesZTwo.nothing_forces_z2_cardinality,
   RET.Philosophy.NothingForcesZTwo.nothing_forces_z2⟩

/-- **`universePolymorphism`** — at every universe, a finite carrier admits a non-trivial
self-relation exactly when it is neither end of the arrow; at the base universe this is Move 5's
lower bound. -/
theorem universePolymorphism :
    (∀ (α : Type u) [Fintype α], (∃ f : α → α, f ≠ id) ↔ ¬ IsAnEnd α) ∧
    (∀ (α : Type) [Fintype α] (f : α → α), f ≠ id → 2 ≤ Fintype.card α) :=
  ⟨fun α _ => RET.Philosophy.MinimalityIsTheArrowsTwoEnds.nontrivial_self_relation_iff_not_an_end α,
   fun α _ f hf => RET.Philosophy.MinimalityIsTheArrowsTwoEnds.agrees_with_move5 α f hf⟩

/-! ## Central thesis -/

/-- **`nothingAsInitialTerminalArrow`** — Nothing is the arrow from the initial object to the terminal
object: it has exactly one element, and the passage through every carrier is that arrow. -/
theorem nothingAsInitialTerminalArrow :
    Nothing.{u} = (Source.{u} → Sink.{u}) ∧
    Nonempty Nothing.{u} ∧ Subsingleton Nothing.{u} ∧
    (∀ α : Type u, terminalMap α ∘ initialMap α = theArrow) :=
  ⟨rfl, RET.Philosophy.PriorityFromInitiality.nothing_nonempty,
   RET.Philosophy.PriorityFromInitiality.nothing_subsingleton,
   RET.Philosophy.PriorityFromInitiality.passage_is_the_arrow⟩

/-- **`somethingFromStabilizedSelfRelation`** —
(i) Nothing's one self-relation is the identity, and Nothing bears no distinguishing structure;
(ii) the arrow's two ends are the minimal binary: they are distinct, the source empty and the sink
inhabited, and there are two of them;
(iii) on the minimal binary the self-relations are exactly the identity and the swap, the swap
composed with itself is the identity, and they form `ℤ/2`. -/
theorem somethingFromStabilizedSelfRelation :
    (∀ f : Nothing.{u} → Nothing.{u}, f = id) ∧
    (¬ Nonempty (DistinguishingStructure Nothing.{u})) ∧
    (¬ Nonempty (Source.{u} ≃ Sink.{u}) ∧ IsEmpty Source.{u} ∧ Nonempty Sink.{u} ∧
      Fintype.card End = 2) ∧
    (Fintype.card (Equiv.Perm MinimalBinary) = 2 ∧ swapPerm ≠ 1 ∧
      (∀ g : Equiv.Perm MinimalBinary, g = 1 ∨ g = swapPerm) ∧
      swapPerm * swapPerm = 1 ∧
      Nonempty (Equiv.Perm MinimalBinary ≃* Multiplicative (ZMod 2))) :=
  ⟨RET.Philosophy.PriorityFromInitiality.nothing_self_relation_is_identity,
   RET.Philosophy.PriorityFromInitiality.nothing_bears_no_distinguishing_structure,
   ⟨RET.Philosophy.MinimalityIsTheArrowsTwoEnds.the_ends_are_distinct,
    RET.Philosophy.PriorityFromInitiality.source_isEmpty,
    RET.Philosophy.PriorityFromInitiality.sink_nonempty, rfl⟩,
   ⟨RET.Philosophy.TheMinimalGroupLawIsTheReturn.perm_card,
    RET.Philosophy.TheMinimalGroupLawIsTheReturn.swapPerm_ne_one,
    fun g => RET.Philosophy.TheMinimalGroupLawIsTheReturn.eq_one_or_eq_the_other
      RET.Philosophy.TheMinimalGroupLawIsTheReturn.perm_card
      RET.Philosophy.TheMinimalGroupLawIsTheReturn.swapPerm_ne_one g,
    RET.Philosophy.TheMinimalGroupLawIsTheReturn.swapPerm_sq,
    RET.Philosophy.TheMinimalGroupLawIsTheReturn.perm_of_the_minimal_binary_is_z2⟩⟩

/-- **`firstNonTrivialInvariantIsZTwo`** — the headline capstone: the group of the legs' permutations
and the monoid of the reversal's iterates under composition are each `ℤ/2`. -/
theorem firstNonTrivialInvariantIsZTwo :
    Nonempty (Equiv.Perm Leg ≃* Multiplicative (ZMod 2)) ∧
    Nonempty (traversals ≃* Multiplicative (ZMod 2)) :=
  ⟨RET.Philosophy.NothingForcesZTwo.nothing_forces_z2,
   RET.Philosophy.NothingForcesZTwo.nothing_forces_z2_by_traversal⟩

/-! ## The index -/

/-- **F (index) — the kernel's structural fields, as one statement.** Each conjunct is the shipped
theorem indexed above under its field's name. -/
theorem kernel_index :
    ((∀ α : Type u, Nonempty (Source.{u} → α) ∧ Subsingleton (Source.{u} → α)) ∧
      (∀ α : Type u, Nonempty (α → Sink.{u}) ∧ Subsingleton (α → Sink.{u}))) ∧
    (∀ (α M : Type u) (loc : DistinguishingStructure M),
      Privation α → Predication α → ¬ Nonempty (InformativeLocalization α M loc)) ∧
    (Fintype.card (Equiv.Perm Leg) = 2 ∧ Nonempty (Equiv.Perm Leg ≃* Multiplicative (ZMod 2))) ∧
    ((∀ (α : Type u) [Fintype α], (∃ f : α → α, f ≠ id) ↔ ¬ IsAnEnd α) ∧
      (∀ (α : Type) [Fintype α] (f : α → α), f ≠ id → 2 ≤ Fintype.card α)) ∧
    (Nothing.{u} = (Source.{u} → Sink.{u}) ∧
      Nonempty Nothing.{u} ∧ Subsingleton Nothing.{u} ∧
      (∀ α : Type u, terminalMap α ∘ initialMap α = theArrow)) ∧
    ((∀ f : Nothing.{u} → Nothing.{u}, f = id) ∧
      (¬ Nonempty (DistinguishingStructure Nothing.{u})) ∧
      (¬ Nonempty (Source.{u} ≃ Sink.{u}) ∧ IsEmpty Source.{u} ∧ Nonempty Sink.{u} ∧
        Fintype.card End = 2) ∧
      (Fintype.card (Equiv.Perm MinimalBinary) = 2 ∧ swapPerm ≠ 1 ∧
        (∀ g : Equiv.Perm MinimalBinary, g = 1 ∨ g = swapPerm) ∧
        swapPerm * swapPerm = 1 ∧
        Nonempty (Equiv.Perm MinimalBinary ≃* Multiplicative (ZMod 2)))) ∧
    (Nonempty (Equiv.Perm Leg ≃* Multiplicative (ZMod 2)) ∧
      Nonempty (traversals ≃* Multiplicative (ZMod 2))) :=
  ⟨hasInitialTerminal, nonLocalizable, binaryGroupInvariants, universePolymorphism,
   nothingAsInitialTerminalArrow, somethingFromStabilizedSelfRelation,
   firstNonTrivialInvariantIsZTwo⟩

/-! ## Axiom footprint -/

#print axioms hasInitialTerminal
#print axioms nonLocalizable
#print axioms binaryGroupInvariants
#print axioms universePolymorphism
#print axioms nothingAsInitialTerminalArrow
#print axioms somethingFromStabilizedSelfRelation
#print axioms firstNonTrivialInvariantIsZTwo
#print axioms kernel_index

end RET.KernelIndex
