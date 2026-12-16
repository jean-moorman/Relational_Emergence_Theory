/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheReturnClosesThePropeller — at a vertex of closures arranged as the corners of a cube of three bits, a
  flag is a corner with one of its three faces; the turn steps to the next face at the corner, in the
  sense the corner's parity sets; the crossing steps across the face to the neighbouring corner. Around an
  edge stand four corners: a corner, its two neighbours across two axes, and the corner opposite. Of the two
  flags on the face joining the corner to its neighbour across the first axis, one circulates around the
  edge under the turn after the crossing, through the four faces between the four corners, returning after
  four steps. So when those four faces are joined, the propeller of that flag holds only joined faces: the
  join closes the propeller around the edge

## §1 — flags at a vertex

`OFlag`; `par`; `turnO`; `crossO`; `Q`; `around`.

## §2 — one flag circulates

`Circ`; `one_circulates`.

## §3 — the propeller closes

`prop`; `circ_stays`; `the_return_closes_the_propeller`.

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheOctantsAtAVertexShell
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.TheReturnClosesThePropeller

open RET.Convergence.TheOctantsAtAVertexShell (Oct flip)

/-! ## §1 — flags at a vertex -/

/-- **A flag at the vertex**: a corner and the axis of one of its three faces. -/
abbrev OFlag : Type := Oct × Fin 3

/-- A corner's parity. -/
def par (e : Oct) : Bool := xor (xor (e 0) (e 1)) (e 2)

/-- **The turn**: the next face at the corner, in the sense the corner's parity sets. -/
def turnO (x : OFlag) : OFlag := (x.1, x.2 + if par x.1 then 2 else 1)

/-- **The crossing**: across the face to the neighbouring corner. -/
def crossO (x : OFlag) : OFlag := (flip x.1 x.2, x.2)

/-- The turn after the crossing. -/
def Q (x : OFlag) : OFlag := turnO (crossO x)

/-- **The flags on the four faces around an edge**: between a corner, its neighbours across axes `k` and `m`,
and the corner opposite. -/
def around (t : Oct) (k m : Fin 3) (y : OFlag) : Prop :=
  y = (t, k) ∨ y = (flip t k, k) ∨ y = (t, m) ∨ y = (flip t m, m) ∨
  y = (flip t m, k) ∨ y = (flip (flip t m) k, k) ∨ y = (flip t k, m) ∨ y = (flip (flip t k) m, m)

instance (t : Oct) (k m : Fin 3) (y : OFlag) : Decidable (around t k m y) := by
  unfold around; infer_instance

/-! ## §2 — one flag circulates -/

/-- **A flag circulating around the edge**: back after four steps, every step on the four faces. -/
def Circ (t : Oct) (k m : Fin 3) (x : OFlag) : Prop :=
  Q (Q (Q (Q x))) = x ∧ around t k m x ∧ around t k m (Q x) ∧ around t k m (Q (Q x)) ∧
    around t k m (Q (Q (Q x)))

instance (t : Oct) (k m : Fin 3) (x : OFlag) : Decidable (Circ t k m x) := by
  unfold Circ; infer_instance

set_option maxRecDepth 100000 in
/-- **F — OF THE TWO FLAGS ON THE FACE, ONE CIRCULATES AROUND THE EDGE.** -/
theorem one_circulates : ∀ (t : Oct) (k m : Fin 3), k ≠ m →
    Circ t k m (t, k) ∨ Circ t k m (flip t k, k) := by decide

/-! ## §3 — the propeller closes -/

/-- **The propeller step**: across a joined face then turn; at an open face, turn alone. -/
def prop (JF : OFlag → Bool) (y : OFlag) : OFlag := turnO (if JF y then crossO y else y)

/-- **F — a circulating flag's propeller stays on its four-step cycle when those faces are joined.** -/
theorem circ_stays (JF : OFlag → Bool) (t : Oct) (k m : Fin 3) (x : OFlag) (hc : Circ t k m x)
    (hJ : ∀ y, around t k m y → JF y = true) :
    ∀ n, (prop JF)^[n] x = x ∨ (prop JF)^[n] x = Q x ∨ (prop JF)^[n] x = Q (Q x) ∨
      (prop JF)^[n] x = Q (Q (Q x)) := by
  obtain ⟨h4, h0, h1, h2, h3⟩ := hc
  have hp : ∀ y, around t k m y → prop JF y = Q y := by
    intro y hy; unfold prop Q; rw [if_pos (hJ y hy)]
  intro n
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h | h | h <;> rw [h]
      · rw [hp x h0]; exact Or.inr (Or.inl rfl)
      · rw [hp _ h1]; exact Or.inr (Or.inr (Or.inl rfl))
      · rw [hp _ h2]; exact Or.inr (Or.inr (Or.inr rfl))
      · rw [hp _ h3, h4]; exact Or.inl rfl

/-- **F (capstone) — THE RETURN CLOSES THE PROPELLER.** When the four faces around an edge are joined, one of the
two flags on the face from a corner to its neighbour across the first axis has a propeller holding only joined
faces. -/
theorem the_return_closes_the_propeller (JF : OFlag → Bool) (t : Oct) (k m : Fin 3) (hkm : k ≠ m)
    (hJ : ∀ y, around t k m y → JF y = true) :
    (∀ n, JF ((prop JF)^[n] (t, k)) = true) ∨ (∀ n, JF ((prop JF)^[n] (flip t k, k)) = true) := by
  have closes : ∀ x, Circ t k m x → ∀ n, JF ((prop JF)^[n] x) = true := by
    intro x hc n
    have hc' := hc
    obtain ⟨-, h0, h1, h2, h3⟩ := hc'
    rcases circ_stays JF t k m x hc hJ n with h | h | h | h <;> rw [h]
    · exact hJ _ h0
    · exact hJ _ h1
    · exact hJ _ h2
    · exact hJ _ h3
  rcases one_circulates t k m hkm with h | h
  · exact Or.inl (closes _ h)
  · exact Or.inr (closes _ h)

/-! ## Axiom footprint -/

#print axioms one_circulates
#print axioms circ_stays
#print axioms the_return_closes_the_propeller

end RET.Convergence.TheReturnClosesThePropeller
