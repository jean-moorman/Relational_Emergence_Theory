/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheOtherSideReadsTheFaceBackwards — every character separating the two legs into the units of `ℤ`
  sends the swapped leg to the negated value, and the orientation character does separate them; so a
  face whose darts are read through a leg by its own turn raised to the leg's character, and whose two
  readings are exchanged by swapping the leg, has the exchange turning its turn into the inverse turn:
  the gluing of the two sides reverses the face

## §1 — the leg character

`swap_char`: a separating character `χ : Leg → ℤˣ` has `χ (legSwap l) = − χ l`. `legChar`: the
orientation character at each leg's position in the traversal from the source (`legChar_separates`).

## §2 — the two readings of one face

On `Leg × D`, `readTurn` reads the dart `x` through the leg `l` by `c ^ χ l`, and `sideSwap` exchanges
the legs. `the_gluing_reverses_the_face`: `sideSwap (readTurn y) = (readTurn)⁻¹ (sideSwap y)`.

## §3 — carried onto a front

`reversal_on_a_front`: if the collided darts of a front are such a two-sided reading, the front's turn
and gluing satisfy `γ (ρ x) = ρ⁻¹ (γ x)` on every collided dart.

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.ThePassageCountIsTheReturnCount
import RET.Convergence.MinimalBinaryIsTheOrientationCharacter
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.TheOtherSideReadsTheFaceBackwards

open Equiv Equiv.Perm
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)
open RET.Convergence.TheLegsForceTheDoubling (legSwap)
open RET.Convergence.MinimalBinaryIsTheOrientationCharacter (orientU orientU_separates)
open RET.Convergence.ThePassageCountIsTheReturnCount (legAt legAt_even legAt_odd)

/-! ## §1 — the leg character -/

/-- **F — A SEPARATING CHARACTER SENDS THE SWAPPED LEG TO THE NEGATED VALUE.** The units of `ℤ` are
`1` and `−1`; two different units are negatives of each other. -/
theorem swap_char (χ : Leg → ℤˣ) (hχ : χ Leg.forward ≠ χ Leg.back) (l : Leg) :
    χ (legSwap l) = - χ l := by
  have key : ∀ u v : ℤˣ, u ≠ v → v = -u := by
    intro u v huv
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
    · exact absurd rfl huv
    · rfl
    · rfl
    · exact absurd rfl huv
  cases l
  · exact key _ _ hχ
  · show χ Leg.forward = - χ Leg.back
    have := key _ _ hχ
    rw [this, neg_neg]

/-- The leg's position in the traversal from the source. -/
def legIndex : Leg → ℕ | .forward => 0 | .back => 1

theorem legAt_legIndex (l : Leg) : legAt (legIndex l) = l := by
  cases l
  · exact legAt_even 0
  · exact legAt_odd 0

/-- **The leg character**: the orientation character at the leg's position. -/
def legChar (l : Leg) : ℤˣ := orientU (legIndex l)

/-- **F — the orientation character separates the legs.** -/
theorem legChar_separates : legChar Leg.forward ≠ legChar Leg.back := orientU_separates

/-! ## §2 — the two readings of one face -/

section reading

variable {D : Type*} (c : Perm D) (χ : Leg → ℤˣ)

/-- A dart read through a leg: the face's own turn raised to the leg's character. -/
def readTurn : Perm (Leg × D) where
  toFun p := (p.1, (c ^ ((χ p.1 : ℤˣ) : ℤ)) p.2)
  invFun p := (p.1, (c ^ ((χ p.1 : ℤˣ) : ℤ))⁻¹ p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- The exchange of the two sides: the leg swapped, the dart kept. -/
def sideSwap : Perm (Leg × D) where
  toFun p := (legSwap p.1, p.2)
  invFun p := (legSwap p.1, p.2)
  left_inv p := by
    obtain ⟨l, x⟩ := p; cases l <;> rfl
  right_inv p := by
    obtain ⟨l, x⟩ := p; cases l <;> rfl

theorem sideSwap_involutive (p : Leg × D) : sideSwap (sideSwap p) = p := by
  obtain ⟨l, x⟩ := p; cases l <;> rfl

/-- **F — THE GLUING OF THE TWO SIDES REVERSES THE FACE.** Exchanging the sides of a turned dart is the
inverse turn of the exchanged dart. -/
theorem the_gluing_reverses_the_face (hχ : χ Leg.forward ≠ χ Leg.back) (p : Leg × D) :
    sideSwap (readTurn c χ p) = (readTurn c χ)⁻¹ (sideSwap p) := by
  rw [Perm.eq_inv_iff_eq]
  obtain ⟨l, x⟩ := p
  show ((legSwap l), (c ^ ((χ (legSwap l) : ℤˣ) : ℤ)) ((c ^ ((χ l : ℤˣ) : ℤ)) x)) = (legSwap l, x)
  rw [swap_char χ hχ l, ← Perm.mul_apply, ← zpow_add]
  simp

end reading

/-! ## §3 — carried onto a front -/

/-- **F (capstone) — THE OTHER SIDE READS THE FACE BACKWARDS, ON A FRONT.** Suppose the collided darts
of a front (those outside `K`) are a two-sided reading: an equivalence with `Leg × D` carrying the
front's turn to the reading turn and the gluing to the exchange of sides, under a separating
character. Then on every collided dart the gluing turns the turn into its inverse. -/
theorem reversal_on_a_front {X D : Type*} (ρ γ : Perm X) (K : X → Prop)
    (hρC : ∀ x, ¬ K (ρ x) ↔ ¬ K x) (hγC : ∀ x, ¬ K (γ x) ↔ ¬ K x)
    (c : Perm D) (χ : Leg → ℤˣ) (hχ : χ Leg.forward ≠ χ Leg.back)
    (e : {x // ¬ K x} ≃ Leg × D)
    (hρ : ∀ y : {x // ¬ K x}, e ⟨ρ y.1, (hρC y.1).mpr y.2⟩ = readTurn c χ (e y))
    (hγ : ∀ y : {x // ¬ K x}, e ⟨γ y.1, (hγC y.1).mpr y.2⟩ = sideSwap (e y))
    (x : X) (hx : ¬ K x) : γ (ρ x) = ρ⁻¹ (γ x) := by
  rw [Perm.eq_inv_iff_eq]
  have hx1 : ¬ K (ρ x) := (hρC x).mpr hx
  have hx2 : ¬ K (γ (ρ x)) := (hγC _).mpr hx1
  have h := the_gluing_reverses_the_face c χ hχ (e ⟨x, hx⟩)
  rw [← hρ ⟨x, hx⟩, ← hγ ⟨ρ x, hx1⟩, ← hγ ⟨x, hx⟩, Perm.eq_inv_iff_eq, ← hρ] at h
  exact congrArg Subtype.val (e.injective h)

/-! ## Axiom footprint -/

#print axioms swap_char
#print axioms legChar_separates
#print axioms the_gluing_reverses_the_face
#print axioms reversal_on_a_front

end RET.Convergence.TheOtherSideReadsTheFaceBackwards
