/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.CayleyDicksonZeroDivisorCap:
  the Cayley–Dickson cascade caps at the octonions (depth 3): the octonions keep the pairwise floor and
  the division property and break at the triple, and the break is what makes the next doubling lose
  both

The cascade `ℝ → ℂ → ℍ → 𝕆 → 𝕊` is the iterated doubling `CD` of `OctonionGeneratedAssociator`,
continued here one rung further to the **sedenions** `SS := CD OO`.

## Depth 3 — the octonions

* **The floor holds for every pair** (`octonion_is_alternative`, from
  `TheGluingFloorHoldsForEveryPair.left_alternative`): `(x·x)·y = x·(x·y)` for all octonions.
* **The division property holds** (`octonion_has_no_zero_divisor`, from
  `TheZeroDivisorIsTheBreakCancelling`): the octonion norm is multiplicative, so no two nonzero
  octonions multiply to `0`.
* **The triple breaks** (`octonion_is_nonassociative`): `associator e₁ e₂ eL ≠ 0`.

## Depth 4 — the sedenions

* **The floor is lost, and the break is why**
  (`sedenions_lose_the_floor`, from `TheBreakIsWhatTheNextDoublingLoses`). The doubling's
  left-alternativity defect at `⟨a, b⟩`, `⟨c, 0⟩` has imaginary part the octonion associator of
  `b, conj c, conj a`; so sedenion left alternativity would make every octonion associator vanish, and
  the depth-3 break is a nonzero one.
* **The division property is lost, and the break is why** (`sedenion_has_zero_divisor`). The two
  factors `e₁+e₁₀` and `e₅+e₁₄` are the sedenions `⟨e₁, e₂⟩` and `⟨e₁·eL, e₂·eL⟩`
  (`the_zero_divisor_is_the_breaks_pair`), and for imaginary `a, b, r` the product
  `⟨a, b⟩·⟨a·r, b·r⟩` has imaginary part `2·((b·r)·a) − associator b r a`
  (`TheZeroDivisorIsTheBreakCancelling.family_product`). At `e₁, e₂, eL` the depth-3 associator
  cancels that term, so the product is `0`; an associating nonzero imaginary triple gives no zero
  divisor of this form.

So the octonions are the last rung carrying the pairwise floor and the division property, and the
depth-3 break is what the next doubling loses (`cascade_caps_at_octonion`).
-/

import RET.Convergence.TheBreakIsWhatTheNextDoublingLoses
import RET.Convergence.TheZeroDivisorIsTheBreakCancelling

set_option linter.unusedVariables false

namespace RET.Convergence.CayleyDicksonZeroDivisorCap

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  (CD CC HH OO e1 e2 eL associator_e1_e2_eL_ne_zero)
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  renaming associator → octAssociator

/-! ## §1 — Depth 4: the sedenions `𝕊 = CD 𝕆` (dim 16) -/

/-- The **sedenions** `𝕊 = CD 𝕆` — depth 4 of the Cayley–Dickson cascade (dim 16), the next doubling
past the octonions. Instances (`Mul`, `NonUnitalNonAssocRing`, `StarConj`, `DecidableEq`) are inherited
from the generic `CD` construction. -/
abbrev SS := CD OO

/-- A sedenion **basis unit**: `1 : ℤ` placed at the leaf addressed by four bits
`(b₃,b₂,b₁,b₀)` (sedenion·octonion·quaternion·complex re/im), `0` elsewhere. -/
def sedUnit (b3 b2 b1 b0 : Bool) : SS :=
  let c : CC := if b0 then ⟨0, 1⟩ else ⟨1, 0⟩
  let h : HH := if b1 then ⟨0, c⟩ else ⟨c, 0⟩
  let o : OO := if b2 then ⟨0, h⟩ else ⟨h, 0⟩
  if b3 then ⟨0, o⟩ else ⟨o, 0⟩

/-- `e₁` (complex imaginary). -/
def s1  : SS := sedUnit false false false true
/-- `e₅`. -/
def s5  : SS := sedUnit false true  false true
/-- `e₁₀`. -/
def s10 : SS := sedUnit true  false true  false
/-- `e₁₄`. -/
def s14 : SS := sedUnit true  true  true  false

/-! ## §2 — The zero divisor -/

/-- Left factor of the zero-divisor pair: `e₁ + e₁₀`. -/
def zdL : SS := s1 + s10
/-- Right factor of the zero-divisor pair: `e₅ + e₁₄`. -/
def zdR : SS := s5 + s14

/-- **F — the pair is the break's.** `e₁+e₁₀ = ⟨e₁, e₂⟩` and `e₅+e₁₄ = ⟨e₁·eL, e₂·eL⟩`. -/
theorem the_zero_divisor_is_the_breaks_pair :
    zdL = (⟨e1, e2⟩ : SS) ∧ zdR = (⟨e1 * eL, e2 * eL⟩ : SS) := by
  constructor <;> decide

/-- **F — the sedenions have a zero divisor, and the break is why.** `(e₁+e₁₀)(e₅+e₁₄) = 0` with both
factors nonzero: the pair is `⟨e₁, e₂⟩`, `⟨e₁·eL, e₂·eL⟩`, and its product vanishes because the depth-3
associator cancels (`TheZeroDivisorIsTheBreakCancelling.the_break_gives_a_zero_divisor`). -/
theorem sedenion_has_zero_divisor : zdL ≠ 0 ∧ zdR ≠ 0 ∧ zdL * zdR = 0 := by
  rw [the_zero_divisor_is_the_breaks_pair.1, the_zero_divisor_is_the_breaks_pair.2]
  exact RET.Convergence.TheZeroDivisorIsTheBreakCancelling.the_break_gives_a_zero_divisor

/-- **F — existential form**: there exist nonzero `x, y : 𝕊` with `x * y = 0`. -/
theorem sedenion_not_division_algebra : ∃ x y : SS, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0 :=
  ⟨zdL, zdR, sedenion_has_zero_divisor.1, sedenion_has_zero_divisor.2.1,
    sedenion_has_zero_divisor.2.2⟩

/-! ## §3 — Depth 3: the floor holds for every pair, and the triple breaks -/

/-- **F (re-export) — the octonions are left alternative, for all elements.** -/
theorem octonion_is_alternative : ∀ x y : OO, (x * x) * y = x * (x * y) :=
  RET.Convergence.TheGluingFloorHoldsForEveryPair.left_alternative

/-- **F (re-export) — the octonions have no zero divisors**, for all elements. -/
theorem octonion_has_no_zero_divisor : ∀ x y : OO, x * y = 0 → x = 0 ∨ y = 0 :=
  RET.Convergence.TheZeroDivisorIsTheBreakCancelling.octonions_have_no_zero_divisors

/-- **F (re-export) — the octonions are non-associative**: `associator e₁ e₂ eL ≠ 0`. -/
theorem octonion_is_nonassociative : octAssociator e1 e2 eL ≠ 0 :=
  associator_e1_e2_eL_ne_zero

/-! ## §4 — Depth 4: the floor is lost, and the break is why -/

/-- **F (re-export) — the sedenions are not left alternative**, because the octonions do not
associate: sedenion left alternativity would make every octonion associator vanish. -/
theorem sedenions_lose_the_floor :
    ((∀ x y : SS, (x * x) * y = x * (x * y)) → ∀ p q r : OO, octAssociator p q r = 0) ∧
    ¬ ∀ x y : SS, (x * x) * y = x * (x * y) :=
  ⟨RET.Convergence.TheBreakIsWhatTheNextDoublingLoses.sedenion_alternative_forces_octonion_associative,
   RET.Convergence.TheBreakIsWhatTheNextDoublingLoses.the_break_makes_the_sedenions_non_alternative⟩

/-! ## §5 — The cap (assembled) -/

/-- **F (capstone) — the cascade caps at the octonions (depth 3).**

(i) Depth 3: the octonions are left alternative and have no zero divisors, for all elements, and
`associator e₁ e₂ eL ≠ 0`.
(ii) Depth 4: sedenion left alternativity would force every octonion associator to vanish, so by (i)
the sedenions are not left alternative — the depth-3 break is what the next doubling loses.
(iii) Depth 4: the sedenions have a zero divisor, the product of the break's pair, which vanishes
because the depth-3 associator cancels. -/
theorem cascade_caps_at_octonion :
    (∀ x y : OO, (x * x) * y = x * (x * y)) ∧
    (∀ x y : OO, x * y = 0 → x = 0 ∨ y = 0) ∧
    (octAssociator e1 e2 eL ≠ 0) ∧
    ((∀ x y : SS, (x * x) * y = x * (x * y)) → ∀ p q r : OO, octAssociator p q r = 0) ∧
    (¬ ∀ x y : SS, (x * x) * y = x * (x * y)) ∧
    (∃ x y : SS, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) :=
  ⟨octonion_is_alternative, octonion_has_no_zero_divisor, octonion_is_nonassociative,
   sedenions_lose_the_floor.1,
   sedenions_lose_the_floor.2, sedenion_not_division_algebra⟩

#print axioms the_zero_divisor_is_the_breaks_pair
#print axioms sedenion_has_zero_divisor
#print axioms sedenions_lose_the_floor
#print axioms cascade_caps_at_octonion

end RET.Convergence.CayleyDicksonZeroDivisorCap
