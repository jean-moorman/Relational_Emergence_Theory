/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.Correspondences.CayleyDicksonCascadeCap:
  the ℝ → ℂ → ℍ → 𝕆 cascade as a four-element enumeration, with its cap grounded on the doubling:
  the octonions keep the pairwise floor and the division property and break at the triple, and the
  break is what makes the next doubling lose both

## What this module ships

- `NormedDivisionAlgebra`, a four-constructor enumeration of the cascade's levels, with `dim`
  (`1, 2, 4, 8`), `cayleyDouble` (`some` below the octonions, `none` at them), `toHopf`, and
  `isAmbient`; their cardinality and per-element correspondence with `HopfTowerElement` (§1–§3).
- **The cap, on the doubling itself** (§4, `the_cap_is_the_break_doubled`), re-exported from
  `CayleyDicksonZeroDivisorCap`:
  * the octonions are left alternative and have no zero divisors, for all elements;
  * the octonion associator of `e₁, e₂, eL` is nonzero;
  * sedenion left alternativity would make every octonion associator vanish
    (`TheBreakIsWhatTheNextDoublingLoses`), so the sedenions are not left alternative;
  * the sedenions have a zero divisor, the product `⟨e₁, e₂⟩·⟨e₁·eL, e₂·eL⟩`, which vanishes because
    the depth-3 associator cancels (`TheZeroDivisorIsTheBreakCancelling`).

## Removed 2026-09-13 — `ThreeIndependentObstructions`

This module carried a structure of three `Unit` fields, `hurwitz1898`, `adams1960` and `toda1962`,
attesting three independent obstructions to doubling past the octonions. A `Unit` field is provable of
any state and attests nothing, and nothing in the tree consumed it. It is replaced by §4: the cap on the
doubling, where the loss of the floor and the loss of the division property at depth 4 are both
statements about the doubling of the non-associative octonions.
-/

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.DeriveFintype
import RET.Foundations.GroundedRoutes.Correspondences.HopfTowerWithAmbient
import RET.Convergence.CayleyDicksonZeroDivisorCap

set_option linter.dupNamespace false

namespace RET.Foundations.GroundedRoutes.Correspondences.CayleyDicksonCascadeCap

open RET.Foundations.GroundedRoutes.Correspondences.HopfTowerWithAmbient

/-! ## §1 — The four normed division algebras -/

/-- The four levels of the cascade:
- `reals` = ℝ (dim 1, ambient).
- `complex` = ℂ (dim 2; Cayley-Dickson double of ℝ).
- `quaternions` = ℍ (dim 4; Cayley-Dickson double of ℂ).
- `octonions` = 𝕆 (dim 8; Cayley-Dickson double of ℍ; cap of cascade). -/
inductive NormedDivisionAlgebra : Type where
  | reals
  | complex
  | quaternions
  | octonions
  deriving DecidableEq, Repr, Fintype

/-- The dimension of each level: `2^depth`. -/
def NormedDivisionAlgebra.dim : NormedDivisionAlgebra → Nat
  | .reals => 1
  | .complex => 2
  | .quaternions => 4
  | .octonions => 8

/-- The Cayley-Dickson doubling: returns the next algebra in the
cascade, or `none` if the cascade caps. -/
def NormedDivisionAlgebra.cayleyDouble :
    NormedDivisionAlgebra → Option NormedDivisionAlgebra
  | .reals => some .complex
  | .complex => some .quaternions
  | .quaternions => some .octonions
  | .octonions => none  -- the next doubling loses the floor: `the_cap_is_the_break_doubled`

/-- Map each normed division algebra to its Hopf-tower-with-ambient
counterpart per dim-correspondence: ℝ↔ι (dim 1), ℂ↔η (dim 2), ℍ↔ν
(dim 4), 𝕆↔σ (dim 8). -/
def NormedDivisionAlgebra.toHopf :
    NormedDivisionAlgebra → HopfTowerElement
  | .reals => .iota
  | .complex => .eta
  | .quaternions => .nu
  | .octonions => .sigma

/-- Whether the algebra is the ambient ℝ. -/
def NormedDivisionAlgebra.isAmbient : NormedDivisionAlgebra → Bool
  | .reals => true
  | _ => false

/-! ## §2 — Cardinality and cascade cap witnesses -/

/-- The enumeration has four levels. -/
theorem cardinality_four :
    Fintype.card NormedDivisionAlgebra = 4 := by decide

/-- The Cayley-Dickson cascade caps at the octonions: 𝕆.cayleyDouble = none. -/
theorem cascade_caps_at_octonions :
    NormedDivisionAlgebra.octonions.cayleyDouble = none := rfl

/-- The cascade steps before the cap: ℝ → ℂ → ℍ → 𝕆. -/
theorem cascade_steps :
    NormedDivisionAlgebra.reals.cayleyDouble = some .complex ∧
    NormedDivisionAlgebra.complex.cayleyDouble = some .quaternions ∧
    NormedDivisionAlgebra.quaternions.cayleyDouble = some .octonions := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

/-- The dim sequence is 1, 2, 4, 8. -/
theorem dim_sequence :
    NormedDivisionAlgebra.reals.dim = 1 ∧
    NormedDivisionAlgebra.complex.dim = 2 ∧
    NormedDivisionAlgebra.quaternions.dim = 4 ∧
    NormedDivisionAlgebra.octonions.dim = 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

/-! ## §3 — Cardinality match with HopfTowerElement (Principle XX) -/

/-- The Cayley-Dickson cascade has the same cardinality (4) as the
Hopf-tower-with-ambient. This is Principle XX three-and-four-with-
ambient operating across two convergent structural enumerations. -/
theorem cardinality_matches_hopf_tower_with_ambient :
    Fintype.card NormedDivisionAlgebra = Fintype.card HopfTowerElement := by
  decide

/-- Per-element dim correspondence: each normed division algebra has
the same dim as its Hopf-tower-with-ambient counterpart. -/
theorem dim_correspondence_with_hopf_tower :
    ∀ a : NormedDivisionAlgebra, a.dim = a.toHopf.dim := by
  intro a; cases a <;> rfl

/-- Per-element ambient correspondence: ℝ ↔ ι (both ambient); the
three non-ambient algebras {ℂ, ℍ, 𝕆} correspond to {η, ν, σ}. -/
theorem ambient_correspondence_with_hopf_tower :
    ∀ a : NormedDivisionAlgebra, a.isAmbient = a.toHopf.isAmbient := by
  intro a; cases a <;> rfl

/-! ## §4 — the cap, on the doubling -/

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (OO e1 e2 eL)
open RET.Convergence.CayleyDicksonZeroDivisorCap (SS)

/-- **F (re-exported) — the cap is the break, doubled.**

(i) The octonions are left alternative and have no zero divisors, for all elements.
(ii) The octonion associator of `e₁, e₂, eL` is nonzero.
(iii) Sedenion left alternativity would make every octonion associator vanish.
(iv) So the sedenions are not left alternative.
(v) The sedenions have a zero divisor, which vanishes because the depth-3 associator cancels. -/
theorem the_cap_is_the_break_doubled :
    (∀ x y : OO, (x * x) * y = x * (x * y)) ∧
    (∀ x y : OO, x * y = 0 → x = 0 ∨ y = 0) ∧
    (RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator e1 e2 eL
      ≠ 0) ∧
    ((∀ x y : SS, (x * x) * y = x * (x * y)) →
      ∀ p q r : OO,
        RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator p q r
          = 0) ∧
    (¬ ∀ x y : SS, (x * x) * y = x * (x * y)) ∧
    (∃ x y : SS, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) :=
  RET.Convergence.CayleyDicksonZeroDivisorCap.cascade_caps_at_octonion

/-! ## §5 — Joint specification -/

/-- Joint specification: the enumeration has four levels and `cayleyDouble` stops at the
octonions; its cardinality matches `HopfTowerElement`; and the stop is the cap on the doubling. -/
theorem cayley_dickson_cascade_joint_specification :
    Fintype.card NormedDivisionAlgebra = 4 ∧
    NormedDivisionAlgebra.octonions.cayleyDouble = none ∧
    Fintype.card NormedDivisionAlgebra = Fintype.card HopfTowerElement ∧
    (¬ ∀ x y : SS, (x * x) * y = x * (x * y)) := by
  refine ⟨?_, ?_, ?_, the_cap_is_the_break_doubled.2.2.2.2.1⟩
  · decide
  · rfl
  · decide

#print axioms the_cap_is_the_break_doubled
#print axioms cayley_dickson_cascade_joint_specification

end RET.Foundations.GroundedRoutes.Correspondences.CayleyDicksonCascadeCap
