/-
Copyright (c) 2026 RET program. GPL-3.0.

# AMeshIsItsClosuresJoinedInOneAmbient — closures in parallel, each with the corner flags of the native
  cube; a join pairs two face readings whose composite's lift is not zero; the crossing is forced by the
  face's composite; joining one pair of readings at a time, each flag on the first face taken as a step
  at the stage, every mesh so constructed is coherently built

## §1 — closures, flags, readings

The closures are a finite carrier `C`, closing in parallel. A **flag** is a closure with a corner flag of
the native cube (`MFlag`); a **reading** is a closure with a signed step, a face as that closure reads it
(`Reading`). A flag's face reading is its corner flag's face, read in its closure (`faceReading`).

## §2 — the forced crossing between two readings

The transition of two readings (`TheGluingIsForcedByTheFacesComposite.transition`) carries corner flags
across: `crossLocal a b`, the star's crossing after the transition. Across one step's two legs it is the
star's crossing; it carries a flag on `a` to a flag on `b`, and back
(`TheTransitionsGenerateTheTwentyFourRotations.crossLocal_of_one_step`, `crossLocal_face`,
`crossLocal_back`).

## §3 — joins

A **join state** pairs readings, involutively, each pair's composite having a lift that is not zero
(`Joins`). Its **crossing** carries a flag on a joined face across by `crossLocal` and fixes a flag on an
unjoined one (`cross`); it is an involution (`cross_involutive`), fixing exactly the flags whose face is
unjoined (`cross_fixed_iff`). Its **letters** are the flags on joined faces (`letters`). The **turn** is the
native turn in each closure (`turn`).

## §4 — joining one pair

Two unjoined readings with a non-zero lift are joined by `join2`, a join state
(`join2`). Off the pair every crossing is as before (`cross_join2_off`); the new letters are the old ones,
the flags on the first face, and their crossings (`letters_join2_iff`).

## §5 — the construction

`Constructed J`: from no joins, each step joins one pair of unjoined readings with a non-zero lift, the
flags on the first face taken one at a time, each a step at the stage. Every constructed join state is
coherently built (`constructed_is_coherently_built`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheGluingIsForcedByTheFacesComposite
import RET.Convergence.TheTransitionsGenerateTheTwentyFourRotations
import RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange
import RET.Convergence.AMeshGluedOneFacePairAtATimeIsCoherentlyBuilt
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.AMeshIsItsClosuresJoinedInOneAmbient

open Equiv Equiv.Perm
open RET.Convergence.TheAmbientIsForcedByItsEquilibriumAndItsWeld
open RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange (SFlag succ faceGap flipAt crossF turnF)
open RET.Convergence.TheGluingIsForcedByTheFacesComposite (transition liftOf liftOf_eq_zero_iff)
open RET.Convergence.TheTransitionsGenerateTheTwentyFourRotations
  (faceRd crossLocal crossLocal_of_one_step crossLocal_face crossLocal_back)
open RET.Convergence.TheLegsForceTheDoubling (legSwap)
open RET.Convergence.CoherentGenerationKeepsOneReturnLegPerVertex (Coherent)
open RET.Convergence.AMeshGluedOneFacePairAtATimeIsCoherentlyBuilt
  (TakesAll actAfter actAfter_iff coherent_takesAll coherent_transport coherent_pairs)

/-! ## §1 and §3 — closures, readings, joins -/

variable {C : Type} [Fintype C] [DecidableEq C]

/-- A **flag**: a closure with a corner flag of the native cube. -/
abbrev MFlag (C : Type) : Type := C × SFlag

/-- A **reading**: a closure with a face as it reads it. -/
abbrev Reading (C : Type) : Type := C × SignedStep

/-- A flag's face, read in its closure. -/
def faceReading (x : MFlag C) : Reading C := (x.1, faceRd x.2)

/-- A **join state**: readings paired involutively, each pair's composite with a non-zero lift. -/
def Joins (C : Type) : Type :=
  {J : Reading C → Reading C // Function.Involutive J ∧ ∀ r, J r ≠ r → liftOf r.2 (J r).2 ≠ 0}

/-- **No joins.** -/
def noJoins : Joins C := ⟨id, fun _ => rfl, fun r h => absurd rfl h⟩

theorem lift_ne_zero_iff (a b : SignedStep) : liftOf a b ≠ 0 ↔ b ≠ a :=
  not_congr (liftOf_eq_zero_iff a b)

/-- The **crossing** of a join state: across a joined face by the forced crossing, fixed on an unjoined
one. -/
def crossF' (J : Joins C) (x : MFlag C) : MFlag C :=
  if J.1 (faceReading x) = faceReading x then x
  else ((J.1 (faceReading x)).1, crossLocal (faceReading x).2 (J.1 (faceReading x)).2 x.2)

theorem crossF'_of_joined (J : Joins C) (x : MFlag C) (h : J.1 (faceReading x) ≠ faceReading x) :
    crossF' J x = ((J.1 (faceReading x)).1, crossLocal (faceReading x).2 (J.1 (faceReading x)).2 x.2) := by
  unfold crossF'; rw [if_neg h]

/-- **F — a crossed flag's face is the joined reading.** -/
theorem faceReading_crossF' (J : Joins C) (x : MFlag C) (h : J.1 (faceReading x) ≠ faceReading x) :
    faceReading (crossF' J x) = J.1 (faceReading x) := by
  rw [crossF'_of_joined J x h]
  have hne : (J.1 (faceReading x)).2 ≠ (faceReading x).2 :=
    (lift_ne_zero_iff _ _).mp (J.2.2 _ h)
  show ((J.1 (faceReading x)).1,
      faceRd (crossLocal (faceReading x).2 (J.1 (faceReading x)).2 x.2)) = J.1 (faceReading x)
  rw [crossLocal_face _ _ hne x.2 rfl]

/-- **F — the crossing is an involution.** -/
theorem cross_involutive (J : Joins C) (x : MFlag C) : crossF' J (crossF' J x) = x := by
  by_cases h : J.1 (faceReading x) = faceReading x
  · unfold crossF'; rw [if_pos h, if_pos h]
  · have hf := faceReading_crossF' J x h
    have hJJ : J.1 (faceReading (crossF' J x)) = faceReading x := by rw [hf]; exact J.2.1 _
    have h' : J.1 (faceReading (crossF' J x)) ≠ faceReading (crossF' J x) := by
      rw [hJJ, hf]; exact fun e => h e.symm
    rw [crossF'_of_joined J _ h', hJJ]
    have hne : (J.1 (faceReading x)).2 ≠ (faceReading x).2 :=
      (lift_ne_zero_iff _ _).mp (J.2.2 _ h)
    have e2 : (faceReading (crossF' J x)).2 = (J.1 (faceReading x)).2 := by rw [hf]
    have e3 : (crossF' J x).2 = crossLocal (faceReading x).2 (J.1 (faceReading x)).2 x.2 := by
      rw [crossF'_of_joined J x h]
    rw [e2, e3, crossLocal_back _ _ hne x.2 rfl]
    rfl

/-- **F — it fixes exactly the flags whose face is unjoined.** -/
theorem cross_fixed_iff (J : Joins C) (x : MFlag C) :
    crossF' J x = x ↔ J.1 (faceReading x) = faceReading x := by
  constructor
  · intro hx
    by_contra h
    have hf := faceReading_crossF' J x h
    rw [hx] at hf
    exact h hf.symm
  · intro h; unfold crossF'; rw [if_pos h]

/-- The crossing, as a permutation. -/
def cross (J : Joins C) : Perm (MFlag C) :=
  ⟨crossF' J, crossF' J, cross_involutive J, cross_involutive J⟩

/-- The **turn**: the native turn in each closure. -/
def turn : Perm (MFlag C) :=
  ⟨fun x => (x.1, RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange.turn x.2),
   fun x => (x.1, (RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange.turn)⁻¹ x.2),
   fun x => by simp, fun x => by simp⟩

/-- The **letters**: the flags on joined faces. -/
def letters (J : Joins C) (x : MFlag C) : Bool := decide (J.1 (faceReading x) ≠ faceReading x)

/-- A join state is **coherently built** when a coherent generation reaches its letters. -/
def CoherentlyBuilt (J : Joins C) : Prop :=
  ∃ (P : Perm (MFlag C)) (L : List (MFlag C × MFlag C)), Coherent turn (cross J) P (letters J) L

/-! ## §4 — joining one pair -/

/-- The exchange of two readings, the join state elsewhere. -/
def join2Fun (J : Joins C) (r r' w : Reading C) : Reading C :=
  if w = r then r' else if w = r' then r else J.1 w

section join2

variable (J : Joins C) {r r' : Reading C} (hr : J.1 r = r) (hr' : J.1 r' = r')
  (hlift : liftOf r.2 r'.2 ≠ 0)

include hlift in
theorem ne_of_lift : r ≠ r' := by
  intro e; subst e; exact (lift_ne_zero_iff _ _).mp hlift rfl

include hr hr' in
theorem joined_off {w : Reading C} (hw : J.1 w ≠ w) : w ≠ r ∧ w ≠ r' :=
  ⟨fun h => hw (by rw [h, hr]), fun h => hw (by rw [h, hr'])⟩

include hr hr' in
theorem joined_across_off {w : Reading C} (hw : J.1 w ≠ w) : J.1 w ≠ r ∧ J.1 w ≠ r' := by
  refine ⟨fun h => hw ?_, fun h => hw ?_⟩
  · have e : w = r := by rw [← J.2.1 w, h, hr]
    rw [h, e]
  · have e : w = r' := by rw [← J.2.1 w, h, hr']
    rw [h, e]

include hr hr' hlift in
/-- **Joining two unjoined readings with a non-zero lift** is a join state. -/
def join2 : Joins C :=
  ⟨join2Fun J r r', by
    have hne := ne_of_lift (r := r) (r' := r') hlift
    intro w
    unfold join2Fun
    by_cases h1 : w = r
    · subst h1; simp [hne.symm]
    · by_cases h2 : w = r'
      · subst h2; simp
      · rw [if_neg h1, if_neg h2]
        by_cases hw : J.1 w = w
        · rw [hw, if_neg h1, if_neg h2, hw]
        · obtain ⟨g1, g2⟩ := joined_across_off J hr hr' hw
          rw [if_neg g1, if_neg g2, J.2.1],
   by
    have hne := ne_of_lift (r := r) (r' := r') hlift
    intro w hw
    unfold join2Fun at hw ⊢
    by_cases h1 : w = r
    · subst h1; rw [if_pos rfl]; exact hlift
    · by_cases h2 : w = r'
      · subst h2; rw [if_neg hne.symm, if_pos rfl]
        rw [lift_ne_zero_iff] at hlift ⊢; exact fun e => hlift e.symm
      · rw [if_neg h1, if_neg h2] at hw ⊢; exact J.2.2 w hw⟩

theorem join2_apply (w : Reading C) : (join2 J hr hr' hlift).1 w = join2Fun J r r' w := rfl

include hr hr' in
/-- **F — every flag crossing a face joined before crosses as before.** -/
theorem cross_join2_off (x : MFlag C) (hx : J.1 (faceReading x) ≠ faceReading x) :
    crossF' (join2 J hr hr' hlift) x = crossF' J x := by
  obtain ⟨h1, h2⟩ := joined_off J hr hr' hx
  have he : (join2 J hr hr' hlift).1 (faceReading x) = J.1 (faceReading x) := by
    rw [join2_apply]; unfold join2Fun; rw [if_neg h1, if_neg h2]
  unfold crossF'; rw [he]

include hr hr' in
/-- **F — THE LETTERS AFTER JOINING: the old letters, the flags on the first face, and their
crossings.** -/
theorem letters_join2_iff (l : List (MFlag C)) (hl : ∀ x, x ∈ l ↔ faceReading x = r) (x : MFlag C) :
    letters (join2 J hr hr' hlift) x = true ↔
      letters J x = true ∨ ∃ a ∈ l, x = a ∨ x = crossF' (join2 J hr hr' hlift) a := by
  have hne := ne_of_lift (r := r) (r' := r') hlift
  set J' := join2 J hr hr' hlift
  have hg : ∀ w, J'.1 w ≠ w ↔ (J.1 w ≠ w ∨ w = r ∨ w = r') := by
    intro w
    rw [join2_apply]; unfold join2Fun
    by_cases h1 : w = r
    · subst h1; simp [hne.symm]
    · by_cases h2 : w = r'
      · subst h2; simp [hne, h1]
      · rw [if_neg h1, if_neg h2]
        exact ⟨Or.inl, fun h => by rcases h with h | h | h; exacts [h, absurd h h1, absurd h h2]⟩
  have hJ'r : J'.1 r = r' := by rw [join2_apply]; unfold join2Fun; rw [if_pos rfl]
  have hJ'r' : J'.1 r' = r := by rw [join2_apply]; unfold join2Fun; rw [if_neg hne.symm, if_pos rfl]
  unfold letters
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    rcases (hg _).mp h with h | h | h
    · exact Or.inl h
    · exact Or.inr ⟨x, (hl x).mpr h, Or.inl rfl⟩
    · have hjx : J'.1 (faceReading x) ≠ faceReading x := by rw [h, hJ'r']; exact hne
      have hf := faceReading_crossF' J' x hjx
      rw [h, hJ'r'] at hf
      exact Or.inr ⟨crossF' J' x, (hl _).mpr hf, Or.inr (cross_involutive J' x).symm⟩
  · rintro (h | ⟨a, ha, hxa | hxa⟩)
    · exact (hg _).mpr (Or.inl h)
    · exact (hg _).mpr (Or.inr (Or.inl (by rw [hxa]; exact (hl a).mp ha)))
    · have hfa : faceReading a = r := (hl a).mp ha
      have hja : J'.1 (faceReading a) ≠ faceReading a := by rw [hfa, hJ'r]; exact hne.symm
      have hf := faceReading_crossF' J' a hja
      rw [hfa, hJ'r] at hf
      exact (hg _).mpr (Or.inr (Or.inr (by rw [hxa]; exact hf)))

end join2

/-! ## §5 — the construction -/

/-- A join state is **constructed** from no joins by joining one pair of unjoined readings with a non-zero
lift at a time, the flags on the first face taken one at a time, each a step at the stage. -/
inductive Constructed : Joins C → Prop
  | start : Constructed noJoins
  | step {J : Joins C} {r r' : Reading C} (hc : Constructed J) (hr : J.1 r = r) (hr' : J.1 r' = r')
      (hlift : liftOf r.2 r'.2 ≠ 0) (l : List (MFlag C)) (hl : ∀ x, x ∈ l ↔ faceReading x = r)
      (hadm : TakesAll turn (cross (join2 J hr hr' hlift)) (cross_involutive _) (letters J) l) :
      Constructed (join2 J hr hr' hlift)

theorem letters_noJoins : letters (noJoins (C := C)) = fun _ => false := by
  funext x; unfold letters; simp [noJoins]

/-- **F — EVERY CONSTRUCTED JOIN STATE IS COHERENTLY BUILT.** -/
theorem constructed_is_coherently_built {J : Joins C} (hc : Constructed J) : CoherentlyBuilt J := by
  induction hc with
  | start =>
      refine ⟨turn, [], ?_⟩
      rw [letters_noJoins]
      exact Coherent.start
  | @step J r r' _ hr hr' hlift l hl hadm ih =>
      obtain ⟨P, L, hco⟩ := ih
      set J' := join2 J hr hr' hlift
      have htr : Coherent turn (cross J') P (letters J) L := by
        apply coherent_transport hco
        intro p hp
        obtain ⟨-, hlet⟩ := coherent_pairs hco p hp
        unfold letters at hlet
        simp only [decide_eq_true_eq] at hlet
        exact cross_join2_off J hr hr' hlift p.1 hlet
      obtain ⟨P', L', hfin⟩ := coherent_takesAll (cross_involutive J') l htr hadm
      refine ⟨P', L', ?_⟩
      have hact : actAfter (cross J') (letters J) l = letters J' := by
        funext x
        apply Bool.eq_iff_iff.mpr
        rw [actAfter_iff, letters_join2_iff J hr hr' hlift l hl]
        rfl
      rwa [hact] at hfin

/-! ## Capstone -/

/-- **F (capstone) — a mesh is its closures joined in one ambient.**

(i) The crossing of a corner flag between two face readings is forced by their composite: across one
step's two legs it is the star's crossing, it carries a flag on the one reading to a flag on the other,
and back.
(ii) A join state's crossing is an involution fixing exactly the flags on unjoined faces.
(iii) Joining one pair keeps every earlier crossing, and the new letters are the old ones, the flags on
the first face, and their crossings.
(iv) Every join state constructed one pair at a time is coherently built. -/
theorem a_mesh_is_its_closures_joined_in_one_ambient :
    (∀ x : SFlag, crossLocal (faceRd x) ((faceRd x).1, legSwap (faceRd x).2) x = crossF x) ∧
    (∀ a b : SignedStep, b ≠ a → ∀ x : SFlag, faceRd x = a →
      faceRd (crossLocal a b x) = b ∧ crossLocal b a (crossLocal a b x) = x) ∧
    (∀ {N : Type} [Fintype N] [DecidableEq N] (J : Joins N) (x : MFlag N),
      crossF' J (crossF' J x) = x ∧ (crossF' J x = x ↔ J.1 (faceReading x) = faceReading x)) ∧
    (∀ {N : Type} [Fintype N] [DecidableEq N] {J : Joins N}, Constructed J → CoherentlyBuilt J) :=
  ⟨crossLocal_of_one_step,
   fun a b h x hx => ⟨crossLocal_face a b h x hx, crossLocal_back a b h x hx⟩,
   fun J x => ⟨cross_involutive J x, cross_fixed_iff J x⟩,
   fun hc => constructed_is_coherently_built hc⟩

/-! ## Axiom footprint -/

#print axioms cross_involutive
#print axioms cross_fixed_iff
#print axioms cross_join2_off
#print axioms letters_join2_iff
#print axioms constructed_is_coherently_built
#print axioms a_mesh_is_its_closures_joined_in_one_ambient

end RET.Convergence.AMeshIsItsClosuresJoinedInOneAmbient
