/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheStarsLoopsReturnIntoTheAmbient — the closed crossing loops at an interior vertex, identified by
  their own cancellations and the star's edge words with no representative singled out, return into the
  ambient by the return leg; the ambient bears no distinction, so the return destroys nothing exactly
  when every closed loop is generated; and where a closed loop is not generated, every sink of the return
  carries a distinguishing structure

## §1 — loops at the vertex

A flag of positive reading crosses from its corner to the corner of its crossing back (`cornerOf`,
`TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo.sigma`). A **loop** is a list of such
crossings, each starting where the previous one ends and the last ending where the first starts, or the
empty list (`IsLoop`). An edge cycle's **word** is its passage, once round (`faceWord`).

## §2 — the generated identification

Two lists are identified (`Gen`) by what three steps generate (`Step`): a crossing followed by its own
crossing back cancels; an edge cycle's word is removed; and the first crossing moves to the end, so no
crossing is singled out as the start. The **classes** of loops (`LoopClass`) are the loops under that
identification. The star **closes once** when every loop is identified with the empty loop (`ClosesOnce`),
exactly when it has at most one class (`closesOnce_iff_subsingleton`).

## §3 — the return into the ambient

The classes return into the ambient, `PriorityFromInitiality.Sink`, by the return leg (`returnAt`,
`terminalMap`). The return **destroys nothing** with the ambient as its sink when every class is recovered
from where it returns together with what it sends there (`ReturnsIntoTheAmbient`); that recovery is a
`PlasticRegisterIsForced.Sink` whose carrier is the ambient (`ambientSink`). The ambient is a subsingleton,
so such a return is injective on the classes (`sink_subsingleton_forces_injective`):

  > **`returns_into_the_ambient_iff_closes_once`** — the return destroys nothing with the ambient as
  > its sink exactly when the star closes once.

Off closing once, the return identifies two classes, and every sink recovering them carries a
`DistinguishingStructure` (`a_loop_not_generated_needs_a_distinguishing_sink`), while the ambient bears
none (`the_ambient_bears_no_distinguishing_structure`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo
import RET.Neuro.PlasticRegisterIsForced
import RET.Philosophy.PriorityFromInitiality
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.TheStarsLoopsReturnIntoTheAmbient

open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Sub)
open RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary (MeshGluing)
open RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo
  (StarFlag Interior sigma passS)
open RET.Philosophy.PriorityFromInitiality (Sink terminalMap terminalMap_unique sink_subsingleton)
open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped (DistinguishingStructure)

variable {M : Type} [Fintype M] [DecidableEq M] {G : MeshGluing M} {v : M × Sub}

/-! ## §1 — loops at the vertex -/

/-- The corner a flag sits at. -/
def cornerOf (x : StarFlag G v) : M × Sub := (x.1.1, x.1.2.1)

/-- A **loop**: crossings, each starting where the previous ends, the last ending where the first
starts; or no crossing at all. -/
def IsLoop (hI : Interior G v) (w : List (StarFlag G v)) : Prop :=
  w.IsChain (fun q r => cornerOf (sigma hI q) = cornerOf r) ∧
    ∀ a b, w.head? = some a → w.getLast? = some b → cornerOf (sigma hI b) = cornerOf a

theorem isLoop_nil (hI : Interior G v) : IsLoop hI [] :=
  ⟨List.isChain_nil, fun a b h => by simp at h⟩

/-- An edge cycle's **word**: its passage, once round. -/
noncomputable def faceWord (hI : Interior G v) (q : StarFlag G v) : List (StarFlag G v) :=
  (List.range (Function.minimalPeriod (passS hI) q)).map fun i => (passS hI)^[i] q

/-! ## §2 — the generated identification -/

/-- The three steps: a crossing and its own crossing back cancel; an edge cycle's word is removed; the
first crossing moves to the end. -/
inductive Step (hI : Interior G v) : List (StarFlag G v) → List (StarFlag G v) → Prop
  | cancel (l₁ l₂ : List (StarFlag G v)) (q : StarFlag G v) :
      Step hI (l₁ ++ q :: sigma hI q :: l₂) (l₁ ++ l₂)
  | face (l₁ l₂ : List (StarFlag G v)) (q : StarFlag G v) :
      Step hI (l₁ ++ faceWord hI q ++ l₂) (l₁ ++ l₂)
  | rotate (a : StarFlag G v) (l : List (StarFlag G v)) : Step hI (a :: l) (l ++ [a])

/-- The identification the three steps generate. -/
def Gen (hI : Interior G v) : List (StarFlag G v) → List (StarFlag G v) → Prop :=
  Relation.EqvGen (Step hI)

/-- The loops. -/
def Loop (hI : Interior G v) : Type := {w : List (StarFlag G v) // IsLoop hI w}

/-- The empty loop. -/
def emptyLoop (hI : Interior G v) : Loop hI := ⟨[], isLoop_nil hI⟩

/-- The **classes** of loops under the generated identification, no representative singled out. -/
def LoopClass (hI : Interior G v) : Type := Quot (fun a b : Loop hI => Gen hI a.1 b.1)

/-- The star **closes once**: every loop is identified with the empty loop. -/
def ClosesOnce (hI : Interior G v) : Prop := ∀ w, IsLoop hI w → Gen hI w []

/-- **F — CLOSING ONCE IS HAVING AT MOST ONE CLASS.** -/
theorem closesOnce_iff_subsingleton (hI : Interior G v) :
    ClosesOnce hI ↔ Subsingleton (LoopClass hI) := by
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    induction a using Quot.ind with
    | mk a =>
      induction b using Quot.ind with
      | mk b =>
        apply Quot.sound
        exact Relation.EqvGen.trans _ _ _ (h a.1 a.2) (Relation.EqvGen.symm _ _ (h b.1 b.2))
  · intro hs w hw
    have he : Quot.mk (fun a b : Loop hI => Gen hI a.1 b.1) ⟨w, hw⟩ =
        Quot.mk _ (emptyLoop hI) := hs.elim _ _
    have key : ∀ a b : Loop hI,
        Relation.EqvGen (fun a b : Loop hI => Gen hI a.1 b.1) a b → Gen hI a.1 b.1 := by
      intro a b hab
      induction hab with
      | rel a b h => exact h
      | refl a => exact Relation.EqvGen.refl _
      | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    exact key _ _ (Quot.eqvGen_exact he)

/-! ## §3 — the return into the ambient -/

/-- The classes **return into the ambient** by the return leg. -/
def returnAt (hI : Interior G v) : LoopClass hI → Sink.{0} := terminalMap (LoopClass hI)

/-- The return **destroys nothing** with the ambient as its sink: every class is recovered from where it
returns, together with what the return leg sends to the ambient. -/
def ReturnsIntoTheAmbient (hI : Interior G v) : Prop :=
  ∃ r : Sink.{0} → Sink.{0} → LoopClass hI,
    ∀ z : LoopClass hI, r (returnAt hI z) (terminalMap (LoopClass hI) z) = z

/-- The return's sink at the ambient, as a `PlasticRegisterIsForced.Sink`. -/
noncomputable def ambientSink (hI : Interior G v) (h : ReturnsIntoTheAmbient hI) :
    RET.Neuro.PlasticRegisterIsForced.Sink (returnAt hI) where
  Carrier := Sink.{0}
  send := terminalMap (LoopClass hI)
  recover := h.choose
  recovers := h.choose_spec

/-- **F — the ambient is a subsingleton.** -/
theorem the_ambient_is_a_subsingleton : Subsingleton Sink.{0} := sink_subsingleton

/-- **F — the ambient bears no distinguishing structure.** -/
theorem the_ambient_bears_no_distinguishing_structure :
    ¬ Nonempty (DistinguishingStructure Sink.{0}) :=
  RET.Philosophy.Q3SelfRelation.Q3_no_DistinguishingStructure_under_undetermined

/-- **F — A RETURN INTO THE AMBIENT THAT DESTROYS NOTHING IS INJECTIVE ON THE CLASSES.** -/
theorem returning_into_the_ambient_is_injective (hI : Interior G v) (h : ReturnsIntoTheAmbient hI) :
    Function.Injective (returnAt hI) :=
  RET.Neuro.PlasticRegisterIsForced.sink_subsingleton_forces_injective (ambientSink hI h)
    the_ambient_is_a_subsingleton

/-- **F — THE RETURN DESTROYS NOTHING WITH THE AMBIENT AS ITS SINK EXACTLY WHEN THE STAR CLOSES
ONCE.** -/
theorem returns_into_the_ambient_iff_closes_once (hI : Interior G v) :
    ReturnsIntoTheAmbient hI ↔ ClosesOnce hI := by
  rw [closesOnce_iff_subsingleton]
  constructor
  · intro h
    exact ⟨fun a b => returning_into_the_ambient_is_injective hI h (Subsingleton.elim _ _)⟩
  · intro hs
    refine ⟨fun _ _ => Quot.mk _ (emptyLoop hI), fun z => hs.elim _ _⟩

/-- **F — OFF CLOSING ONCE, EVERY SINK OF THE RETURN CARRIES A DISTINGUISHING STRUCTURE.** If some loop
is not identified with the empty loop, the return identifies two distinct classes, and whatever recovers
them from the return carries a distinguishing structure, which the ambient does not bear. -/
theorem a_loop_not_generated_needs_a_distinguishing_sink (hI : Interior G v) (h : ¬ ClosesOnce hI)
    (E : RET.Neuro.PlasticRegisterIsForced.Sink (returnAt hI)) :
    Nonempty (DistinguishingStructure E.Carrier) := by
  apply RET.Neuro.PlasticRegisterIsForced.lossy_sink_carries_a_distinguishing_structure _ E
  intro hinj
  apply h
  rw [closesOnce_iff_subsingleton]
  exact ⟨fun a b => hinj (Subsingleton.elim _ _)⟩

/-! ## §4 — capstone -/

/-- **F (capstone) — the star's loops return into the ambient.**

(i) Closing once — every loop identified with the empty loop by its own cancellations and the star's edge
words, no crossing singled out as the start — is having at most one class of loops.
(ii) The classes return into the ambient by the return leg; the ambient is a subsingleton and bears no
distinguishing structure.
(iii) The return destroys nothing with the ambient as its sink exactly when the star closes once.
(iv) Off closing once, every sink recovering the classes from the return carries a distinguishing
structure. -/
theorem the_stars_loops_return_into_the_ambient (hI : Interior G v) :
    (ClosesOnce hI ↔ Subsingleton (LoopClass hI)) ∧
    Subsingleton Sink.{0} ∧ ¬ Nonempty (DistinguishingStructure Sink.{0}) ∧
    (ReturnsIntoTheAmbient hI ↔ ClosesOnce hI) ∧
    (¬ ClosesOnce hI → ∀ E : RET.Neuro.PlasticRegisterIsForced.Sink (returnAt hI),
      Nonempty (DistinguishingStructure E.Carrier)) :=
  ⟨closesOnce_iff_subsingleton hI, the_ambient_is_a_subsingleton,
   the_ambient_bears_no_distinguishing_structure, returns_into_the_ambient_iff_closes_once hI,
   fun h E => a_loop_not_generated_needs_a_distinguishing_sink hI h E⟩

/-! ## Axiom footprint -/

#print axioms closesOnce_iff_subsingleton
#print axioms returning_into_the_ambient_is_injective
#print axioms returns_into_the_ambient_iff_closes_once
#print axioms a_loop_not_generated_needs_a_distinguishing_sink
#print axioms the_stars_loops_return_into_the_ambient

end RET.Convergence.TheStarsLoopsReturnIntoTheAmbient
