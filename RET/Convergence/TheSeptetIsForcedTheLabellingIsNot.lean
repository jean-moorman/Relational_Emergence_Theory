/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheSeptetIsForcedTheLabellingIsNot — a seven-element type carrying no structure of its own receives
  the derived septet's structure, and the arity grading and exchange it receives do NOT depend on
  which identification is used; so `PElementary` and `FOperation` are re-derived — as the trinary's
  nonempty subsets — and their labels were never data

## The question this answers

`ElementaryOperationsAreTheTrinarySubsets` derives a septet from RET's own content: the nonempty
subsets of the trinary, `2³ − 1 = 7` as a function of the trinary's cardinality, arity-graded
`3 + 3 + 1` with the cap forced by the carrier, and carrying the mirror register's exchange.
`TheSupportDeterminesTheOperation` and `TheReorderSignIsTheOrientationCharacter` discharge the last
identification, so every step of that septet is a theorem.

`WS1.SevenElementaries.PElementary` and `WS6.SevenOperations.FOperation` are, read whole, seven
constructors and a cardinality theorem. The obvious move is to look for a bridge, and the obvious
objection is that all `5040` bijections are equally good — which is what sank
`RET0.BridgeFunctor.B_macro` (quarantined) (a pairing by declaration index) and `CayleyDicksonCascade.three_sevens`
(`7 ∧ 7 ∧ 7`).

**That objection is about the labelling, not about the structure, and the two come apart.** A
bijection is not determined; the structure it transports is. This module proves that.

## The general theorem

For an arbitrary carrier `S` with `card S = 7` — nothing else assumed — an identification
`e : S ≃ ElemOp` exists (`equiv_exists`), and:

  > **`grading_is_independent_of_the_identification`** — for **every** such `e`, the transported
  > arity grading is `3 / 3 / 1`;
  > **`exchange_is_independent_of_the_identification`** — for **every** such `e`, the transported
  > exchange is an involution with exactly three fixed points.

So a structureless septet does not *choose* what it becomes. It receives one grading and one
exchange, and the `5040` identifications differ only in which label sits where — which is not
content, and is the precise sense in which the labels were never data.

This is the honest form of the forcing: **the bridge is forced at the level of structure and free at
the level of naming**, and the free part carries nothing. The earlier failures were failures to
notice which level they were on.

## Applied to the two shipped septets

`PElementary` and `FOperation` each have cardinality seven, and each therefore receives the derived
structure with these invariants, whichever identification is used
(`pelementary_receives_the_structure`, `foperation_receives_the_structure`). That is the
re-derivation: their seven is `2³ − 1` from the trinary; their operations are arity-graded `3+3+1`
with the cap at the trinary's cardinality; and they carry the mirror register's exchange with one
fixed point per grade.

`the_three_septets_are_one` states it for all three at once.

## What this settles about `B_macro` and `three_sevens`

`three_sevens` is `7 ∧ 7 ∧ 7` — true, and now visibly the *weakest* consequence: the cardinalities
agreeing is what lets the structure transport, and the structure is what the statement should have
been about.

`B_macro` picks one of the `5040` identifications and calls it the bridge. Under
`grading_is_independent_of_the_identification` that pick carries no content — and independently its
particular pick disagrees with the substrate's own corrected correspondence on every row. Both are
reasons to retire it; the second is a defect, the first is a category error.

## Honest scope

F (0-sorry, no `native_decide`, this module): the derived septet's grading and exchange as subtype
cardinalities; the existence of an identification from any seven-element carrier; the independence of
the transported grading and of the transported exchange's fixed count from the identification; the
transported exchange's involutivity; and the instantiations at `PElementary`, `FOperation` and
`CouplingType`.

**NOT claimed:** that any *particular* label of `PElementary` or `FOperation` corresponds to any
particular subset of the trinary. That is exactly what is **not** determined, and the module's content
is that it does not need to be. Nor that the constructor names — `T/R/G/S/U/E/⊗`, cofiber, smash,
chromatic, `C₂`-fixed-point, Kan, Gelfand, stabilization — denote anything derived; they are labels on
a structureless carrier, and the classical objects they name enter no statement here.

**A carrier this does NOT apply to.** `CanonicalCouplingOrder.Coupling` also has cardinality seven,
but it is *not* structureless: it carries a forced order, an arity profile with a nullary bedrock, and
an order-reversal fixing one position. `TheTwoSeptetsHaveDifferentInvolutions` proves no equivariant
bijection to `ElemOp` exists. So the transport below is available exactly where a carrier has nothing
of its own to contradict it, and the coupling septet is the case where it is unavailable —
`the_coupling_septet_is_not_structureless` records that beside the instantiations, so the theorem is
not read as applying to every seven in the tree.

No classical import enters any statement.
-/

import RET.Convergence.TheReorderSignIsTheOrientationCharacter
import RET.Convergence.TheTwoSeptetsHaveDifferentInvolutions
import RET.Foundations.GroundedRoutes.WS1.SevenElementaries
import RET.Foundations.GroundedRoutes.WS6.SevenOperations
import RET.Foundations.GroundedRoutes.WS5.SevenCouplings
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheSeptetIsForcedTheLabellingIsNot

open RET.Convergence.ElementaryOperationsAreTheTrinarySubsets
  (ElemOp arity opDual opDual_involutive card_is_seven)

/-! ## §1 — the derived septet's invariants, as subtype cardinalities -/

/-- **F — the arity grading, as cardinalities of subtypes.** The same `3 / 3 / 1` as
`arity_grading`, in the form the transport below consumes. -/
theorem grading_cards :
    Fintype.card {o : ElemOp // arity o = 1} = 3 ∧
    Fintype.card {o : ElemOp // arity o = 2} = 3 ∧
    Fintype.card {o : ElemOp // arity o = 3} = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — and the exchange's fixed count.** -/
theorem exchange_fixed_card : Fintype.card {o : ElemOp // opDual o = o} = 3 := by decide

/-! ## §2 — a structureless septet receives an identification -/

/-- **F — any seven-element carrier admits an identification with the derived septet.** Nothing but
the cardinality is used. -/
theorem equiv_exists (S : Type) [Fintype S] [DecidableEq S] (h : Fintype.card S = 7) :
    Nonempty (S ≃ ElemOp) :=
  ⟨Fintype.equivOfCardEq (by rw [h, card_is_seven])⟩

/-! ## §3 — and the structure it receives does not depend on which -/

/-- **F — THE TRANSPORTED GRADING IS INDEPENDENT OF THE IDENTIFICATION.** For every identification
`e`, the carrier splits `3 / 3 / 1` by transported arity. The `5040` identifications differ only in
which label sits where. -/
theorem grading_is_independent_of_the_identification
    (S : Type) [Fintype S] [DecidableEq S] (e : S ≃ ElemOp) :
    Fintype.card {s : S // arity (e s) = 1} = 3 ∧
    Fintype.card {s : S // arity (e s) = 2} = 3 ∧
    Fintype.card {s : S // arity (e s) = 3} = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.card_congr (Equiv.subtypeEquiv (p := fun s : S => arity (e s) = 1)
      (q := fun o : ElemOp => arity o = 1) e (fun s => Iff.rfl))]
    exact grading_cards.1
  · rw [Fintype.card_congr (Equiv.subtypeEquiv (p := fun s : S => arity (e s) = 2)
      (q := fun o : ElemOp => arity o = 2) e (fun s => Iff.rfl))]
    exact grading_cards.2.1
  · rw [Fintype.card_congr (Equiv.subtypeEquiv (p := fun s : S => arity (e s) = 3)
      (q := fun o : ElemOp => arity o = 3) e (fun s => Iff.rfl))]
    exact grading_cards.2.2

/-- The exchange, transported along an identification. -/
def transportedDual {S : Type} (e : S ≃ ElemOp) (s : S) : S := e.symm (opDual (e s))

/-- **F — the transported exchange is an involution**, for every identification. -/
theorem transportedDual_involutive {S : Type} (e : S ≃ ElemOp) (s : S) :
    transportedDual e (transportedDual e s) = s := by
  unfold transportedDual
  rw [Equiv.apply_symm_apply, opDual_involutive, Equiv.symm_apply_apply]

/-- **F — a point is fixed by the transported exchange exactly when its image is fixed.** -/
theorem transportedDual_fixed_iff {S : Type} (e : S ≃ ElemOp) (s : S) :
    transportedDual e s = s ↔ opDual (e s) = e s := by
  unfold transportedDual
  constructor
  · intro h
    have h' := congrArg e h
    rwa [Equiv.apply_symm_apply] at h'
  · intro h; rw [h, Equiv.symm_apply_apply]

/-- **F — THE TRANSPORTED EXCHANGE'S FIXED COUNT IS INDEPENDENT OF THE IDENTIFICATION.** Three, for
every identification. -/
theorem exchange_is_independent_of_the_identification
    (S : Type) [Fintype S] [DecidableEq S] (e : S ≃ ElemOp) :
    Fintype.card {s : S // transportedDual e s = s} = 3 := by
  rw [Fintype.card_congr (Equiv.subtypeEquiv (p := fun s : S => transportedDual e s = s)
    (q := fun o : ElemOp => opDual o = o) e (fun s => transportedDual_fixed_iff e s))]
  exact exchange_fixed_card

/-- **F (assembled) — THE STRUCTURE IS FORCED, THE LABELLING IS NOT.** A structureless septet
receives one grading and one exchange; which label sits where is undetermined and carries nothing. -/
theorem the_structure_is_forced_the_labelling_is_not
    (S : Type) [Fintype S] [DecidableEq S] (h : Fintype.card S = 7) :
    Nonempty (S ≃ ElemOp) ∧
    (∀ e : S ≃ ElemOp,
      (Fintype.card {s : S // arity (e s) = 1} = 3 ∧
        Fintype.card {s : S // arity (e s) = 2} = 3 ∧
        Fintype.card {s : S // arity (e s) = 3} = 1) ∧
      (∀ s : S, transportedDual e (transportedDual e s) = s) ∧
      Fintype.card {s : S // transportedDual e s = s} = 3) :=
  ⟨equiv_exists S h, fun e =>
    ⟨grading_is_independent_of_the_identification S e,
     transportedDual_involutive e,
     exchange_is_independent_of_the_identification S e⟩⟩

/-! ## §4 — applied to the two shipped septets -/

open RET.Foundations.GroundedRoutes.WS1.SevenElementaries (PElementary p_elementary_card)
open RET.Foundations.GroundedRoutes.WS6.SevenOperations (FOperation f_operation_card)
open RET.Foundations.GroundedRoutes.WS5.SevenCouplings (CouplingType coupling_type_card)

/-- **F — `PElementary` receives the derived structure**, with invariants independent of the
identification. Its seven is `2³ − 1` from the trinary; its operations are arity-graded `3+3+1`; and
it carries the mirror register's exchange with one fixed point per grade. -/
theorem pelementary_receives_the_structure :
    Nonempty (PElementary ≃ ElemOp) ∧
    (∀ e : PElementary ≃ ElemOp,
      (Fintype.card {s : PElementary // arity (e s) = 1} = 3 ∧
        Fintype.card {s : PElementary // arity (e s) = 2} = 3 ∧
        Fintype.card {s : PElementary // arity (e s) = 3} = 1) ∧
      Fintype.card {s : PElementary // transportedDual e s = s} = 3) :=
  ⟨equiv_exists PElementary p_elementary_card, fun e =>
    ⟨grading_is_independent_of_the_identification PElementary e,
     exchange_is_independent_of_the_identification PElementary e⟩⟩

/-- **F — and so does `FOperation`.** -/
theorem foperation_receives_the_structure :
    Nonempty (FOperation ≃ ElemOp) ∧
    (∀ e : FOperation ≃ ElemOp,
      (Fintype.card {s : FOperation // arity (e s) = 1} = 3 ∧
        Fintype.card {s : FOperation // arity (e s) = 2} = 3 ∧
        Fintype.card {s : FOperation // arity (e s) = 3} = 1) ∧
      Fintype.card {s : FOperation // transportedDual e s = s} = 3) :=
  ⟨equiv_exists FOperation f_operation_card, fun e =>
    ⟨grading_is_independent_of_the_identification FOperation e,
     exchange_is_independent_of_the_identification FOperation e⟩⟩

/-- **F — and the label set of coupling *types*.** Distinct from
`CanonicalCouplingOrder.Coupling`, which is not structureless — see below. -/
theorem couplingtype_receives_the_structure :
    Nonempty (CouplingType ≃ ElemOp) :=
  equiv_exists CouplingType coupling_type_card

/-- **F — the identification `B_macro` picks is one of many, and the choice carries nothing.** An
identification `PElementary ≃ FOperation` exists, and every one of them transports the same grading
and the same exchange. So `RET0.BridgeFunctor.B_macro` (quarantined) names *an* identification, never *the* one:
its row assignments are free, and what is forced is what they all agree on. -/
theorem pelementary_foperation_identification :
    Nonempty (PElementary ≃ FOperation) ∧
    (∀ e : PElementary ≃ ElemOp,
      Fintype.card {s : PElementary // arity (e s) = 3} = 1) ∧
    (∀ e : FOperation ≃ ElemOp,
      Fintype.card {s : FOperation // arity (e s) = 3} = 1) := by
  refine ⟨⟨Fintype.equivOfCardEq (by rw [p_elementary_card, f_operation_card])⟩, ?_, ?_⟩
  · exact fun e => (grading_is_independent_of_the_identification PElementary e).2.2
  · exact fun e => (grading_is_independent_of_the_identification FOperation e).2.2

/-- **F (assembled) — THE THREE SEPTETS ARE ONE, up to a labelling that carries nothing.** All three
have cardinality seven, each therefore admits an identification with the derived septet, and every
identification transports the same grading and the same exchange. -/
theorem the_three_septets_are_one :
    Fintype.card PElementary = 7 ∧
    Fintype.card FOperation = 7 ∧
    Fintype.card ElemOp = 7 ∧
    Nonempty (PElementary ≃ ElemOp) ∧
    Nonempty (FOperation ≃ ElemOp) ∧
    (∀ e : PElementary ≃ ElemOp,
      Fintype.card {s : PElementary // transportedDual e s = s} = 3) ∧
    (∀ e : FOperation ≃ ElemOp,
      Fintype.card {s : FOperation // transportedDual e s = s} = 3) :=
  ⟨p_elementary_card, f_operation_card, card_is_seven,
   equiv_exists PElementary p_elementary_card,
   equiv_exists FOperation f_operation_card,
   fun e => exchange_is_independent_of_the_identification PElementary e,
   fun e => exchange_is_independent_of_the_identification FOperation e⟩

/-! ## §5 — and the carrier this does NOT apply to -/

/-- **F (re-exported) — the coupling septet is not structureless**, so the transport above is
unavailable there: it carries a forced order and an order-reversal fixing exactly one position, and
no bijection to the derived septet intertwines the two reversals. Recorded here so the theorem is
not read as applying to every seven in the tree. -/
theorem the_coupling_septet_is_not_structureless
    (φ : RET.Convergence.CanonicalCouplingOrder.Coupling → ElemOp)
    (hbij : Function.Bijective φ)
    (heq : ∀ c, φ (RET.Convergence.TheTwoSeptetsHaveDifferentInvolutions.rev c) = opDual (φ c)) :
    False :=
  RET.Convergence.TheTwoSeptetsHaveDifferentInvolutions.no_equivariant_bijection φ hbij heq

/-! ## §6 — capstone -/

/-- **F (capstone) — the septet is forced; the labelling is not, and never was data.**

(i) The derived septet carries an arity grading `3 / 3 / 1` and an exchange with three fixed points.
(ii) Any seven-element carrier admits an identification with it — nothing but cardinality is used.
(iii) **Every** identification transports the same grading and the same exchange: the `5040` choices
differ only in which label sits where. So a structureless septet does not choose what it becomes.
(iv) Hence `PElementary` and `FOperation` are re-derived: their seven is `2³ − 1` from the trinary,
their operations are arity-graded with the cap at the trinary's cardinality, and they carry the mirror
register's exchange — whichever identification is used.
(v) And the transport is unavailable exactly where a carrier has structure of its own to contradict
it: the coupling septet admits no equivariant bijection, which is why it is a different object rather
than a third name for this one.

The bridge is forced at the level of structure and free at the level of naming, and the free part
carries nothing. `three_sevens` was the weakest true statement about this; `B_macro` mistook a free
choice for content. -/
theorem the_septet_is_forced_the_labelling_is_not :
    (Fintype.card {o : ElemOp // arity o = 1} = 3 ∧
      Fintype.card {o : ElemOp // arity o = 2} = 3 ∧
      Fintype.card {o : ElemOp // arity o = 3} = 1) ∧
    Fintype.card {o : ElemOp // opDual o = o} = 3 ∧
    (∀ (S : Type) [Fintype S] [DecidableEq S], Fintype.card S = 7 → Nonempty (S ≃ ElemOp)) ∧
    (∀ (S : Type) [Fintype S] [DecidableEq S] (e : S ≃ ElemOp),
      Fintype.card {s : S // arity (e s) = 1} = 3 ∧
      Fintype.card {s : S // arity (e s) = 2} = 3 ∧
      Fintype.card {s : S // arity (e s) = 3} = 1) ∧
    (∀ (S : Type) [Fintype S] [DecidableEq S] (e : S ≃ ElemOp),
      Fintype.card {s : S // transportedDual e s = s} = 3) ∧
    Nonempty (PElementary ≃ ElemOp) ∧
    Nonempty (FOperation ≃ ElemOp) :=
  ⟨grading_cards, exchange_fixed_card,
   fun S _ _ h => equiv_exists S h,
   fun S _ _ e => grading_is_independent_of_the_identification S e,
   fun S _ _ e => exchange_is_independent_of_the_identification S e,
   equiv_exists PElementary p_elementary_card,
   equiv_exists FOperation f_operation_card⟩

/-! ## Axiom footprint -/

#print axioms grading_cards
#print axioms exchange_fixed_card
#print axioms equiv_exists
#print axioms grading_is_independent_of_the_identification
#print axioms transportedDual_involutive
#print axioms transportedDual_fixed_iff
#print axioms exchange_is_independent_of_the_identification
#print axioms the_structure_is_forced_the_labelling_is_not
#print axioms pelementary_receives_the_structure
#print axioms foperation_receives_the_structure
#print axioms couplingtype_receives_the_structure
#print axioms pelementary_foperation_identification
#print axioms the_three_septets_are_one
#print axioms the_coupling_septet_is_not_structureless
#print axioms the_septet_is_forced_the_labelling_is_not

end RET.Convergence.TheSeptetIsForcedTheLabellingIsNot
