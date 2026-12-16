/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheOctantsAtAVertexShell — the closures at a vertex are the corners of a cube of three bits, two
  adjacent when they differ in one bit; a link vertex is a face of that cube. A set of corners is pinch-free
  when no face holds exactly a diagonal pair, and a disc when it is pinch-free and connected through
  adjacent corners. A subcube (a product of allowed sides) and its complement are discs. In a pinch-free
  set, a corner absent with both its neighbours on a face present has the face's opposite corner present:
  so a closure joined along two faces around a link vertex closes the propeller there

## §1 — corners, faces, discs

`Oct`; `flip`; `quad`; `Diag`; `PinchFree`; `Reach`; `Conn`; `Disc`.

## §2 — subcubes

`sub`; `subcube_is_a_disc`; `complement_is_a_disc`.

## §3 — the fan

`the_fan_closes`.

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.TheOctantsAtAVertexShell

/-! ## §1 — corners, faces, discs -/

/-- **The closures at a vertex**: the corners of a cube of three bits. -/
abbrev Oct : Type := Fin 3 → Bool

/-- The corner across one bit. -/
def flip (e : Oct) (i : Fin 3) : Oct := Function.update e i (!e i)

/-- The two bits other than `i`. -/
def other1 (i : Fin 3) : Fin 3 := i + 1
def other2 (i : Fin 3) : Fin 3 := i + 2

/-- The corner of face `(i, s)` with bits `a`, `b` on the other two axes. -/
def quad (i : Fin 3) (s a b : Bool) : Oct :=
  fun j => if j = i then s else if j = other1 i then a else b

/-- **A diagonal pair on face `(i, s)`**: exactly two opposite corners of the face present. -/
def Diag (S : Oct → Bool) (i : Fin 3) (s : Bool) : Prop :=
  (S (quad i s false false) = true ∧ S (quad i s true true) = true ∧
    S (quad i s false true) = false ∧ S (quad i s true false) = false) ∨
  (S (quad i s false true) = true ∧ S (quad i s true false) = true ∧
    S (quad i s false false) = false ∧ S (quad i s true true) = false)

instance (S : Oct → Bool) (i : Fin 3) (s : Bool) : Decidable (Diag S i s) := by
  unfold Diag; infer_instance

/-- **Pinch-free**: no face holds exactly a diagonal pair. -/
def PinchFree (S : Oct → Bool) : Prop := ∀ i s, ¬ Diag S i s

instance (S : Oct → Bool) : Decidable (PinchFree S) := by unfold PinchFree; infer_instance

/-- Reaching within the set in at most `n` steps across one bit. -/
def Reach (S : Oct → Bool) : ℕ → Oct → Oct → Bool
  | 0, x, y => decide (x = y)
  | n + 1, x, y => Reach S n x y || (S y && (List.finRange 3).any fun i => S (flip y i) && Reach S n x (flip y i))

/-- **Connected**: any two corners of the set reach each other within it (three steps span the cube). -/
def Conn (S : Oct → Bool) : Prop := ∀ x y, S x = true → S y = true → Reach S 3 x y = true

instance (S : Oct → Bool) : Decidable (Conn S) := by unfold Conn; infer_instance

/-- **A disc**: pinch-free and connected. -/
def Disc (S : Oct → Bool) : Prop := PinchFree S ∧ Conn S

instance (S : Oct → Bool) : Decidable (Disc S) := by unfold Disc; infer_instance

/-! ## §2 — subcubes -/

/-- **A subcube**: on each axis, the allowed sides. -/
def sub (A : Fin 3 → Bool → Bool) : Oct → Bool := fun e => A 0 (e 0) && A 1 (e 1) && A 2 (e 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- **F — A SUBCUBE IS A DISC.** -/
theorem subcube_is_a_disc : ∀ A : Fin 3 → Bool → Bool, Disc (sub A) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- **F — AND SO IS ITS COMPLEMENT.** -/
theorem complement_is_a_disc : ∀ A : Fin 3 → Bool → Bool, Disc (fun e => !sub A e) := by decide

/-! ## §3 — the fan -/

/-- **F — THE FAN CLOSES.** In a pinch-free set, a corner of a face absent while both its neighbours on the
face are present has the face's opposite corner present: a closure joined along the two faces around a link
vertex closes the propeller there. -/
theorem the_fan_closes (S : Oct → Bool) (h : PinchFree S) (i : Fin 3) (s a b : Bool)
    (ht : S (quad i s a b) = false) (h1 : S (quad i s (!a) b) = true) (h2 : S (quad i s a (!b)) = true) :
    S (quad i s (!a) (!b)) = true := by
  by_contra ho
  rw [Bool.not_eq_true] at ho
  apply h i s
  cases a <;> cases b <;> simp_all [Diag]

/-! ## Axiom footprint -/

#print axioms subcube_is_a_disc
#print axioms complement_is_a_disc
#print axioms the_fan_closes

end RET.Convergence.TheOctantsAtAVertexShell
