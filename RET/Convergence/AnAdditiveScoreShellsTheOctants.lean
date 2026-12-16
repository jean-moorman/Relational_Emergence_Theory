/-
Copyright (c) 2026 RET program. GPL-3.0.

# AnAdditiveScoreShellsTheOctants — score the corners of the cube of three bits by a sum over the three
  axes, each axis scoring its own bit, in any linearly ordered additive group. On every face the two
  diagonals have the same score. So any set of corners whose scores satisfy an upward-closed condition
  holds no diagonal pair alone on a face, and any two of its corners are linked within it through
  corners one bit apart, each reaching the corner that takes every axis's better bit without descending:
  such a set is pinch-free and linked. Every prefix of an order by an injective additive score is such a
  set; so is every subcube and every subcube's complement

## §1 — the additive score

`score`; `score_quad`; `the_diagonals_agree`.

## §2 — pinch-free

`UpClosed`; `level_pinchFree`.

## §3 — linked

`Linked`; `best`; `score_update`; `level_reaches_the_best`; `level_linked`.

## §4 — consequences

`prefix_is_pinchFree_and_linked`; `subcube_level`; `complement_level`;
`an_additive_score_shells_the_octants`.

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheOctantsAtAVertexShell
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.AnAdditiveScoreShellsTheOctants

open RET.Convergence.TheOctantsAtAVertexShell (Oct quad other1 other2 Diag PinchFree)

/-- The corner across one bit. -/
abbrev oflip : Oct → Fin 3 → Oct := RET.Convergence.TheOctantsAtAVertexShell.flip

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-! ## §1 — the additive score -/

/-- **The additive score**: each axis scores its own bit, and the scores add. -/
def score (φ : Fin 3 → Bool → G) (e : Oct) : G := φ 0 (e 0) + φ 1 (e 1) + φ 2 (e 2)

/-- **F — a face corner's score is the face's axis plus the other two.** -/
theorem score_quad (φ : Fin 3 → Bool → G) (i : Fin 3) (s a b : Bool) :
    score φ (quad i s a b) = φ i s + φ (other1 i) a + φ (other2 i) b := by
  fin_cases i <;> simp [score, quad, other1, other2] <;> abel

/-- **F — THE DIAGONALS OF A FACE AGREE.** -/
theorem the_diagonals_agree (φ : Fin 3 → Bool → G) (i : Fin 3) (s : Bool) :
    score φ (quad i s false false) + score φ (quad i s true true) =
      score φ (quad i s false true) + score φ (quad i s true false) := by
  simp only [score_quad]; abel

/-! ## §2 — pinch-free -/

/-- **An upward-closed condition** on scores. -/
def UpClosed (P : G → Prop) : Prop := ∀ a b, P a → a ≤ b → P b

theorem lt_of_up {P : G → Prop} (hP : UpClosed P) {a b : G} (ha : P a) (hb : ¬ P b) : b < a :=
  lt_of_not_ge fun h => hb (hP a b ha h)

/-- **F — A SET CUT OUT BY AN UPWARD-CLOSED CONDITION ON AN ADDITIVE SCORE IS PINCH-FREE.** -/
theorem level_pinchFree (φ : Fin 3 → Bool → G) (P : G → Prop) [DecidablePred P] (hP : UpClosed P) :
    PinchFree (fun e => decide (P (score φ e))) := by
  intro i s hd
  have key := the_diagonals_agree φ i s
  rcases hd with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 h3 h4
    have := add_lt_add (lt_of_up hP h1 h3) (lt_of_up hP h2 h4)
    rw [key] at this
    exact lt_irrefl _ this
  · simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 h3 h4
    have := add_lt_add (lt_of_up hP h1 h3) (lt_of_up hP h2 h4)
    rw [← key] at this
    exact lt_irrefl _ (by rw [add_comm (score φ (quad i s false false))] at this; exact this)

/-! ## §3 — linked -/

/-- **Linked within a set**: joined by corners of the set, each one bit from the next. -/
def Linked (S : Oct → Bool) : Oct → Oct → Prop :=
  Relation.ReflTransGen fun a b => S a = true ∧ S b = true ∧ ∃ i, b = oflip a i

/-- The better bit of each axis. -/
def best (φ : Fin 3 → Bool → G) (i : Fin 3) : Bool := decide (φ i false ≤ φ i true)

theorem best_ge (φ : Fin 3 → Bool → G) (i : Fin 3) (b : Bool) : φ i b ≤ φ i (best φ i) := by
  unfold best
  by_cases h : φ i false ≤ φ i true
  · rw [decide_eq_true h]; cases b
    · exact h
    · exact le_rfl
  · rw [decide_eq_false h]; cases b
    · exact le_rfl
    · exact le_of_lt (lt_of_not_ge h)

/-- **F — changing one axis's bit changes the score by that axis's change alone.** -/
theorem score_update (φ : Fin 3 → Bool → G) (x : Oct) (i : Fin 3) (v : Bool) :
    score φ (Function.update x i v) = score φ x - φ i (x i) + φ i v := by
  fin_cases i <;> simp [score, Function.update] <;> abel

theorem flip_eq_update (x : Oct) (i : Fin 3) (v : Bool) (h : x i ≠ v) :
    Function.update x i v = oflip x i := by
  show Function.update x i v = Function.update x i (!x i)
  congr 1; cases hx : x i <;> cases v <;> simp_all

theorem flip_flip (x : Oct) (i : Fin 3) : oflip (oflip x i) i = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [oflip, RET.Convergence.TheOctantsAtAVertexShell.flip]
  · simp [oflip, RET.Convergence.TheOctantsAtAVertexShell.flip, Function.update_of_ne h]

theorem linked_symm {S : Oct → Bool} {x y : Oct} (h : Linked S x y) : Linked S y x := by
  apply Relation.ReflTransGen.symmetric _ h
  rintro a b ⟨ha, hb, i, rfl⟩
  exact ⟨hb, ha, i, (flip_flip a i).symm⟩

section linkedSec

variable (φ : Fin 3 → Bool → G) (P : G → Prop) [DecidablePred P] (hP : UpClosed P)
include hP

/-- **F — taking one axis's better bit never leaves the set.** -/
theorem step_stays (x : Oct) (hx : P (score φ x)) (i : Fin 3) :
    P (score φ (Function.update x i (best φ i))) := by
  apply hP _ _ hx
  rw [score_update]
  have := best_ge φ i (x i)
  calc score φ x = score φ x - φ i (x i) + φ i (x i) := by abel
    _ ≤ score φ x - φ i (x i) + φ i (best φ i) := by gcongr

theorem step_linked (x : Oct) (hx : P (score φ x)) (i : Fin 3) :
    Linked (fun e => decide (P (score φ e))) x (Function.update x i (best φ i)) := by
  by_cases h : x i = best φ i
  · rw [← h, Function.update_eq_self]; exact Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single
    refine ⟨by simpa using hx, by simpa using step_stays φ P hP x hx i, i, flip_eq_update x i _ h⟩

/-- **F — EVERY CORNER OF THE SET REACHES THE CORNER OF BETTER BITS WITHOUT LEAVING IT.** -/
theorem level_reaches_the_best (x : Oct) (hx : P (score φ x)) :
    Linked (fun e => decide (P (score φ e))) x (best φ) := by
  set x₁ := Function.update x 0 (best φ 0)
  set x₂ := Function.update x₁ 1 (best φ 1)
  have h₁ := step_stays φ P hP x hx 0
  have h₂ := step_stays φ P hP x₁ h₁ 1
  have e₃ : Function.update x₂ 2 (best φ 2) = best φ := by
    funext j; fin_cases j <;> simp [x₂, x₁, Function.update]
  have l₃ := step_linked φ P hP x₂ h₂ 2
  rw [e₃] at l₃
  exact (step_linked φ P hP x hx 0).trans ((step_linked φ P hP x₁ h₁ 1).trans l₃)

/-- **F — ANY TWO CORNERS OF THE SET ARE LINKED WITHIN IT.** -/
theorem level_linked (x y : Oct) (hx : P (score φ x)) (hy : P (score φ y)) :
    Linked (fun e => decide (P (score φ e))) x y :=
  (level_reaches_the_best φ P hP x hx).trans (linked_symm (level_reaches_the_best φ P hP y hy))

end linkedSec

/-! ## §4 — consequences -/

variable (φ : Fin 3 → Bool → G)

/-- **F — EVERY PREFIX OF THE ORDER BY AN ADDITIVE SCORE IS PINCH-FREE AND LINKED**: the corners scoring at
least, or above, a corner's score. -/
theorem prefix_is_pinchFree_and_linked (t : Oct) :
    (PinchFree (fun e => decide (score φ t ≤ score φ e)) ∧
      ∀ x y, score φ t ≤ score φ x → score φ t ≤ score φ y →
        Linked (fun e => decide (score φ t ≤ score φ e)) x y) ∧
    (PinchFree (fun e => decide (score φ t < score φ e)) ∧
      ∀ x y, score φ t < score φ x → score φ t < score φ y →
        Linked (fun e => decide (score φ t < score φ e)) x y) := by
  have u1 : UpClosed (fun g : G => score φ t ≤ g) := fun a b ha hab => le_trans ha hab
  have u2 : UpClosed (fun g : G => score φ t < g) := fun a b ha hab => lt_of_lt_of_le ha hab
  exact ⟨⟨level_pinchFree φ _ u1, level_linked φ _ u1⟩, ⟨level_pinchFree φ _ u2, level_linked φ _ u2⟩⟩

/-- The score of a subcube: nothing on an allowed side, one less on a forbidden one. -/
def subScore (A : Fin 3 → Bool → Bool) : Fin 3 → Bool → ℤ := fun i s => if A i s then 0 else -1

/-- **F — A SUBCUBE IS THE CORNERS SCORING AT LEAST NOTHING.** -/
theorem subcube_level (A : Fin 3 → Bool → Bool) (e : Oct) :
    RET.Convergence.TheOctantsAtAVertexShell.sub A e = decide (0 ≤ score (subScore A) e) := by
  simp only [RET.Convergence.TheOctantsAtAVertexShell.sub, score, subScore]
  rcases Bool.eq_false_or_eq_true (A 0 (e 0)) with h0 | h0 <;>
    rcases Bool.eq_false_or_eq_true (A 1 (e 1)) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (A 2 (e 2)) with h2 | h2 <;> simp [h0, h1, h2]

/-- **F — AND ITS COMPLEMENT THE CORNERS SCORING BELOW NOTHING**, an upward-closed condition on the
negated score. -/
theorem complement_level (A : Fin 3 → Bool → Bool) (e : Oct) :
    (!RET.Convergence.TheOctantsAtAVertexShell.sub A e) =
      decide (0 < score (fun i s => - subScore A i s) e) := by
  simp only [RET.Convergence.TheOctantsAtAVertexShell.sub, score, subScore]
  rcases Bool.eq_false_or_eq_true (A 0 (e 0)) with h0 | h0 <;>
    rcases Bool.eq_false_or_eq_true (A 1 (e 1)) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (A 2 (e 2)) with h2 | h2 <;> simp [h0, h1, h2]

/-- **F (capstone) — AN ADDITIVE SCORE SHELLS THE OCTANTS.** On every face of the cube of three bits the two
diagonals have the same additive score; so every set cut out by an upward-closed condition on an additive
score — every prefix of the order by the score — is pinch-free and linked; subcubes and their complements
are such sets. -/
theorem an_additive_score_shells_the_octants :
    (∀ i s, score φ (quad i s false false) + score φ (quad i s true true) =
      score φ (quad i s false true) + score φ (quad i s true false)) ∧
    (∀ (Q : G → Prop) [DecidablePred Q], UpClosed Q →
      PinchFree (fun e => decide (Q (score φ e))) ∧
      ∀ x y, Q (score φ x) → Q (score φ y) → Linked (fun e => decide (Q (score φ e))) x y) ∧
    (∀ A e, RET.Convergence.TheOctantsAtAVertexShell.sub A e = decide (0 ≤ score (subScore A) e)) :=
  ⟨the_diagonals_agree φ, fun Q _ hQ => ⟨level_pinchFree φ Q hQ, level_linked φ Q hQ⟩, subcube_level⟩

/-! ## Axiom footprint -/

#print axioms the_diagonals_agree
#print axioms level_pinchFree
#print axioms level_linked
#print axioms prefix_is_pinchFree_and_linked
#print axioms subcube_level
#print axioms complement_level
#print axioms an_additive_score_shells_the_octants

end RET.Convergence.AnAdditiveScoreShellsTheOctants
