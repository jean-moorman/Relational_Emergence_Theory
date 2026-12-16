/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# CA-0 — the 22 coupling names label `TheCouplingsAreTheDerivedEdges.DerivedEdge` bijectively; the
  count, the F5-b suppression and the stratified counts are read off the derived edges

`Coupling` is a list of 22 names. `label` sends each to a derived edge
(`TheCouplingsAreTheDerivedEdges`): `IRC_T` to the loop at `T` reading `ambientCell`, `C1_T`/`C2_T`/`C3_T`
to the loops at `T` reading `bridgeCell`/`sourceCell`/`sinkCell`, `σ_T`/`I_T` to the drives into `T` with
index `false` / `true`, `X_DB`/`X_BS`/`GCC` to the steps `sourceCell → bridgeCell`, `bridgeCell → sinkCell`,
`sourceCell → sinkCell`; the views `D, B, S` are the cells `sourceCell, bridgeCell, sinkCell`. `label` is a
bijection (`label_bijective`), so `card Coupling` is `card DerivedEdge` (`baseCardinality_eq_22`), and
every count read through `card_filter_label` is the same for any bijection.

The assignment of `C1_T`, `C2_T`, `C3_T` to the three position readings at `T` is a convention of the
table: nothing derived distinguishes those names. In particular `C1_T ↦ bridgeCell` is part of the
labelling, and it is what makes `C2_D, C3_D` (and not `C1_D`) the suppressed names below; the count of
suppressed names (4) does not depend on the labelling.

`suppressedAtF5b c` is `Suppressed (label c)`: `label c` lands on `sourceCell` and carries a relating
that is not a closure. Under the labelling its four are `σ_D, C2_D, C3_D, I_D`
(`f5b_suppression_set_exhaustive`).

`stratifiedCount` reads four cardinalities off the derived edges: `DerivedEdge`, its unsuppressed
part, `ExtendedEdge` (the derived edges with the one step through Nothing), and its unsuppressed part.
-/

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.DeriveFintype
import RET.Foundations.SelfRelation       -- WS12 Tier 1
import RET.Foundations.BridgeLemma1Cat    -- WS12 Tier 1
import RET.Convergence.TheCouplingsAreTheDerivedEdges

namespace RET.Architecture.CA0

open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
  (Cell ambientCell sourceCell sinkCell bridgeCell WithinStep)
open RET.Convergence.TheCouplingsAreTheDerivedEdges
  (Available DerivedEdge ExtendedEdge Suppressed SuppressedExt derivedEdge_card
   unsuppressed_card suppressed_card extendedEdge_card extended_unsuppressed_card
   extended_suppressed_card)

/-! ## §1 — the names -/

/-- The 22 coupling names. -/
inductive Coupling : Type
  | C1_D | C2_D | C3_D
  | C1_B | C2_B | C3_B
  | C1_S | C2_S | C3_S
  | σ_D | σ_B | σ_S
  | X_DB | X_BS
  | GCC
  | I_D | I_B | I_S
  | IRC_D | IRC_B | IRC_S | IRC_A
  deriving DecidableEq, Repr, Fintype

/-! ## §2 — each name labels one derived edge -/

/-- The loop at `loc` reading `d`. -/
def loopAt (loc d : Cell) (h : Available loc d.1 ∧ Available loc d.2) : DerivedEdge :=
  .inl ⟨loc, ⟨d, h⟩⟩

/-- The drive into the position `c` with index `via`. -/
def driveAt (c : Cell) (h : c ≠ ambientCell) (via : Bool) : DerivedEdge :=
  .inr (.inl (⟨c, h⟩, via))

/-- The step `p → q` at the within end. -/
def stepAt (p q : Cell) (h : RET.Convergence.TheCouplingsAreTheDerivedEdges.StepAt true p q) :
    DerivedEdge :=
  .inr (.inr ⟨(p, q), h⟩)

/-- The derived edge each name labels. -/
def label : Coupling → DerivedEdge
  | .C1_D => loopAt sourceCell bridgeCell (by decide)
  | .C2_D => loopAt sourceCell sourceCell (by decide)
  | .C3_D => loopAt sourceCell sinkCell (by decide)
  | .C1_B => loopAt bridgeCell bridgeCell (by decide)
  | .C2_B => loopAt bridgeCell sourceCell (by decide)
  | .C3_B => loopAt bridgeCell sinkCell (by decide)
  | .C1_S => loopAt sinkCell bridgeCell (by decide)
  | .C2_S => loopAt sinkCell sourceCell (by decide)
  | .C3_S => loopAt sinkCell sinkCell (by decide)
  | .σ_D => driveAt sourceCell (by decide) false
  | .σ_B => driveAt bridgeCell (by decide) false
  | .σ_S => driveAt sinkCell (by decide) false
  | .X_DB => stepAt sourceCell bridgeCell (by decide)
  | .X_BS => stepAt bridgeCell sinkCell (by decide)
  | .GCC => stepAt sourceCell sinkCell (by decide)
  | .I_D => driveAt sourceCell (by decide) true
  | .I_B => driveAt bridgeCell (by decide) true
  | .I_S => driveAt sinkCell (by decide) true
  | .IRC_D => loopAt sourceCell ambientCell (by decide)
  | .IRC_B => loopAt bridgeCell ambientCell (by decide)
  | .IRC_S => loopAt sinkCell ambientCell (by decide)
  | .IRC_A => loopAt ambientCell ambientCell (by decide)

/-- **F — every derived edge carries exactly one name.** -/
theorem label_bijective : Function.Bijective label := by
  refine ⟨?_, ?_⟩
  · show ∀ a b : Coupling, label a = label b → a = b
    decide
  · show ∀ d : DerivedEdge, ∃ c : Coupling, label c = d
    decide

/-- The labelling, as an equivalence. -/
noncomputable def labelEquiv : Coupling ≃ DerivedEdge := Equiv.ofBijective label label_bijective

/-- **F — a filtered count of names is the corresponding count of derived edges.** -/
theorem card_filter_label (P : Coupling → Prop) [DecidablePred P] (Q : DerivedEdge → Prop)
    [DecidablePred Q] (h : ∀ c, P c ↔ Q (label c)) :
    (Finset.univ.filter P).card = Fintype.card {d : DerivedEdge // Q d} := by
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (labelEquiv.subtypeEquiv h)

/-- **F — the names number the derived edges.** -/
theorem card_eq_derived : Fintype.card Coupling = Fintype.card DerivedEdge :=
  Fintype.card_congr labelEquiv

/-- **F — 22 names.** -/
theorem baseCardinality_eq_22 : (Finset.univ : Finset Coupling).card = 22 := by
  rw [Finset.card_univ, card_eq_derived, derivedEdge_card]

/-! ## §3 — the F5-b suppression, read off the derived edges -/

/-- The two regimes of the stratified count: the derived edges, and the derived edges with the step
through Nothing. -/
inductive DualizabilityRegime | dualizable | nonDualizable
  deriving DecidableEq, Repr

/-- The two columns of the stratified count: all edges, and the unsuppressed ones. -/
inductive ReinforcingCompatibility | reinforcing | pureNonReinforcing
  deriving DecidableEq, Repr

/-- A name is suppressed when the edge it labels is `Suppressed`. -/
def suppressedAtF5b (c : Coupling) : Bool := decide (Suppressed (label c))

/-- **F — under the labelling, the suppressed names are `σ_D, C2_D, C3_D, I_D`** (`C1_D ↦ bridgeCell`
is part of the labelling). -/
theorem f5b_suppression_set_exhaustive :
    ∀ c : Coupling, suppressedAtF5b c = true ↔
      c = .σ_D ∨ c = .C2_D ∨ c = .C3_D ∨ c = .I_D := by
  decide

/-- **F — four names are suppressed** (`TheCouplingsAreTheDerivedEdges.suppressed_card`). -/
theorem f5b_suppression_count :
    (Finset.univ.filter (fun c => suppressedAtF5b c = true)).card = 4 := by
  rw [card_filter_label _ Suppressed (fun c => by simp [suppressedAtF5b]), suppressed_card]

/-- **F — eighteen are not** (`TheCouplingsAreTheDerivedEdges.unsuppressed_card`). -/
theorem f5b_unsuppressed_count :
    (Finset.univ.filter (fun c => suppressedAtF5b c = false)).card = 18 := by
  rw [card_filter_label _ (fun d => ¬ Suppressed d) (fun c => by simp [suppressedAtF5b]),
    unsuppressed_card]

/-! ## §4 — the stratified count -/

/-- The four cardinalities: the derived edges and their unsuppressed part; the derived edges with the
step through Nothing, and their unsuppressed part. -/
def stratifiedCount : DualizabilityRegime → ReinforcingCompatibility → Nat
  | .dualizable,    .reinforcing         => Fintype.card DerivedEdge
  | .dualizable,    .pureNonReinforcing  => Fintype.card {d : DerivedEdge // ¬ Suppressed d}
  | .nonDualizable, .reinforcing         => Fintype.card ExtendedEdge
  | .nonDualizable, .pureNonReinforcing  => Fintype.card {e : ExtendedEdge // ¬ SuppressedExt e}

theorem stratifiedCount_22 : stratifiedCount .dualizable .reinforcing = 22 := derivedEdge_card

theorem stratifiedCount_18 : stratifiedCount .dualizable .pureNonReinforcing = 18 :=
  unsuppressed_card

theorem stratifiedCount_23 : stratifiedCount .nonDualizable .reinforcing = 23 := extendedEdge_card

theorem stratifiedCount_19 : stratifiedCount .nonDualizable .pureNonReinforcing = 19 :=
  extended_unsuppressed_card

/-- **F — the dualizable, reinforcing cell is the number of names.** -/
theorem stratifiedCount_dualizable_reinforcing_eq_card :
    stratifiedCount .dualizable .reinforcing = Fintype.card Coupling := card_eq_derived.symm

/-- **F — the unsuppressed cell is the names less the suppressed ones.** -/
theorem stratifiedCount_F5b_via_suppression :
    stratifiedCount .dualizable .pureNonReinforcing
      = Fintype.card Coupling
        - (Finset.univ.filter (fun c => suppressedAtF5b c = true)).card := by
  rw [stratifiedCount_18, f5b_suppression_count, card_eq_derived, derivedEdge_card]

/-- **F — the extension adds one edge** (`extendedEdge_card_formula`, `nothingStep_card`). -/
theorem stratifiedCount_nonDualizable_reinforcing_eq_succ :
    stratifiedCount .nonDualizable .reinforcing = stratifiedCount .dualizable .reinforcing + 1 := by
  rw [stratifiedCount_23, stratifiedCount_22]

/-- **F — the unsuppressed cell of the extension is its card less its suppressed edges.** -/
theorem stratifiedCount_nonDualizable_pureNonReinforcing_composes :
    stratifiedCount .nonDualizable .pureNonReinforcing
      = stratifiedCount .nonDualizable .reinforcing
        - Fintype.card {e : ExtendedEdge // SuppressedExt e} := by
  rw [stratifiedCount_19, stratifiedCount_23, extended_suppressed_card]

#print axioms label_bijective
#print axioms card_filter_label
#print axioms baseCardinality_eq_22
#print axioms f5b_suppression_set_exhaustive
#print axioms f5b_suppression_count
#print axioms f5b_unsuppressed_count
#print axioms stratifiedCount_22
#print axioms stratifiedCount_18
#print axioms stratifiedCount_23
#print axioms stratifiedCount_19
#print axioms stratifiedCount_F5b_via_suppression
#print axioms stratifiedCount_nonDualizable_reinforcing_eq_succ
#print axioms stratifiedCount_nonDualizable_pureNonReinforcing_composes

end RET.Architecture.CA0
