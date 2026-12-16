/-
Copyright (c) 2026 RET program. GPL-3.0.

# OctonionUnitLoopM16

The 16-element basis-sign loop M₁₆ — the 2-Sylow / 2-adic (Bott) leg of
{240} = 15 × 16 — built DIRECTLY on the units of RET's own octonions
(`OctonionGeneratedAssociator`), Clifford-FREE.

The integral octonions have 240 units (the E₈ roots); the 16 sign-basis units
{±e₀, …, ±e₇} form a closed subloop — a MOUFANG LOOP (non-associative), not a
group. RET's prior verdict had {240}'s 16-leg "IMPORTED" through Pin(7) ⊂
Cl(7,0) (the Clifford branch) and "demoted at group-structure grade" because
M₁₆ is a loop not a group. This module EMBRACES the loop (the generated,
non-associative object) over the group (the glued one): the 16 is native,
no Clifford detour.

Ships 0-sorry:
  - `card_unit16 : unit16.card = 16`  (the 2-adic leg, 16 = 2⁴);
  - `unit16_closed`  (closure under 𝕆-multiplication — a subloop);
  - non-associativity (M₁₆ is a LOOP, not a group) via the keystone associator.

Grade: REAL algebra for the 16-leg. The 15 = 3·5 odd radical of 240 is NOT
here (the prime-5 wedge / PROBE-C-RES.5).
-/

import RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.OctonionUnitLoopM16

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator

/-! ## §1 — The 8 basis octonions (8 ℤ-coordinates of 𝕆 = CD³ ℤ) -/

def b0 : OO := ⟨⟨⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩   -- 1
def b1 : OO := ⟨⟨⟨0, 1⟩, ⟨0, 0⟩⟩, 0⟩                    -- e₁
def b2 : OO := ⟨⟨⟨0, 0⟩, ⟨1, 0⟩⟩, 0⟩                    -- e₂
def b3 : OO := ⟨⟨⟨0, 0⟩, ⟨0, 1⟩⟩, 0⟩                    -- e₃
def b4 : OO := ⟨0, ⟨⟨1, 0⟩, ⟨0, 0⟩⟩⟩                    -- e₄ (new octonion half)
def b5 : OO := ⟨0, ⟨⟨0, 1⟩, ⟨0, 0⟩⟩⟩                    -- e₅
def b6 : OO := ⟨0, ⟨⟨0, 0⟩, ⟨1, 0⟩⟩⟩                    -- e₆
def b7 : OO := ⟨0, ⟨⟨0, 0⟩, ⟨0, 1⟩⟩⟩                    -- e₇

def basis : Fin 8 → OO := ![b0, b1, b2, b3, b4, b5, b6, b7]

/-- A signed basis unit: `±eᵢ`. -/
def signedBasis : Bool × Fin 8 → OO := fun p => if p.1 then basis p.2 else -basis p.2

/-- The 16-element basis-sign set `{±e₀, …, ±e₇}`. -/
def unit16 : Finset OO := Finset.image signedBasis Finset.univ

/-! ## §2 — Order 16 = 2⁴ (the 2-adic / Bott leg of 240 = 15 × 16) -/

theorem card_unit16 : unit16.card = 16 := by decide

theorem sixteen_is_two_adic : (16 : ℕ) = 2 ^ 4 := by decide

/-- 240 = 15 × 16: this module supplies the **16** (2-adic leg) natively;
the 15 = 3·5 odd radical is the separate prime-5 wedge. -/
theorem two_forty_factorization : (240 : ℕ) = 15 * 16 := by decide

/-! ## §3 — Closure: M₁₆ is a subLOOP of 𝕆ˣ under multiplication -/

theorem unit16_closed : ∀ x ∈ unit16, ∀ y ∈ unit16, x * y ∈ unit16 := by decide

/-- The identity `1 = e₀` is in the loop. -/
theorem one_mem_unit16 : b0 ∈ unit16 := by decide

/-! ## §4 — M₁₆ is a LOOP, not a GROUP (non-associative) -/

/-- The keystone associator is on three basis units (`e₁ = b1, e₂ = b2,
ℓ = b4` are all in `unit16`), so M₁₆ is genuinely NON-associative: a Moufang
LOOP, not a group. This is the structure RET was wrongly "demoting" — it is
the generated object. -/
theorem unit16_nonassociative :
    b1 ∈ unit16 ∧ b2 ∈ unit16 ∧ b4 ∈ unit16 ∧
    (b1 * b2) * b4 ≠ b1 * (b2 * b4) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have h := associator_e1_e2_eL_ne_zero
  -- e1 = b1, e2 = b2, eL = b4 (definitionally); associator = (xy)z - x(yz)
  intro hassoc
  apply h
  unfold associator
  rw [show e1 = b1 from rfl, show e2 = b2 from rfl, show eL = b4 from rfl, hassoc]
  abel

/-! ## §5 — Package -/

/-- M₁₆: a 16-element (= 2⁴, the 2-adic leg of 240) subloop of 𝕆, closed under
multiplication, NON-associative (a loop, not a group), built Clifford-free on
RET's own octonions. -/
theorem M16_native_loop :
    unit16.card = 16 ∧
    (∀ x ∈ unit16, ∀ y ∈ unit16, x * y ∈ unit16) ∧
    ((b1 * b2) * b4 ≠ b1 * (b2 * b4)) :=
  ⟨card_unit16, unit16_closed, (unit16_nonassociative).2.2.2⟩

/-! ## R-α verification
1. Built on `OctonionGeneratedAssociator` (RET's own 𝕆); NO Clifford / Pin(7).
2. `card_unit16`, `unit16_closed`, non-associativity all `decide` over ℤ —
   0-sorry, 0-new-axiom (no `native_decide`).
   open PROBE-C-RES.5 wedge, NOT advanced here.
4. Embraces the loop (generated) over the group (glued) — the prior
   "group-structure demotion" was the anti-pattern.
-/

end RET.Foundations.GroundedRoutes.Correspondences.OctonionUnitLoopM16
