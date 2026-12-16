/-
Copyright (c) 2026 RET program. GPL-3.0.

# CommutativeReadoutKeepsOnlyTheAspect — a composition-respecting map from the 24 Hurwitz units into
  any commutative group is constant on the Lipschitz units, so it factors through the aspect, cubes to
  the unit, and into `ℤˣ` is trivial; squaring a unit lands in the centre exactly on the Lipschitz
  units, and doubles the aspect

`TheHalfTurnFitsOnlyAnEvenReturn.every_commutative_readout_erases_the_half_turn` shows such a map
sends `−1` to the unit, because `−1` is a commutator. `ArborCarriesOnlyTheAspect` ships that **every**
Lipschitz unit is a commutator (`every_lipschitz_is_a_commutator`). This module runs the same argument
on all of them.

## A readout

A **readout** here is any `φ : HQ → M`, `M` a commutative group, with
`φ (x·y) = φ x · φ y` for units `x, y`. Nothing else is assumed about `M` or `φ`.

* `readout_one`, `readout_conj` — it sends `1` to the unit and inverses to inverses;
* `readout_kills_commutators` — it sends every commutator to the unit;
* `readout_kills_lipschitz` — hence every Lipschitz unit;
* `readout_factors_through_aspect` — two units with the same aspect have the same readout, because
  `x · y⁻¹` is then Lipschitz (`same_aspect_quotient_lipschitz`);
* `readout_is_read_off_the_complement` — every unit has the readout of the power of
  `TheHurwitzUnitsSplitOverTheAspect.omega` carrying its aspect;
* `readout_cubes_to_one` — `(φ x)^3 = 1`, since `x³` is Lipschitz (`cube_mem_lipschitz`);
* `no_sign_readout` — into `ℤˣ` every readout is trivial: a sign whose cube is `1` is `1`.

## Squaring

* `square_central_iff_lipschitz` — `x·x ∈ {1, −1}` exactly when `x` is Lipschitz;
* `aspect_of_square` — `aspect (x·x) = 2·aspect x mod 3`;
* `readout_fixed_by_squaring_iff_lipschitz` — the aspect is unchanged by squaring exactly on the
  Lipschitz units.

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheHurwitzUnitsSplitOverTheAspect
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.CommutativeReadoutKeepsOnlyTheAspect

open RET.Neuro.BinaryTetrahedralUnits
open RET.Neuro.ArborCarriesOnlyTheAspect
  (aspect aspect_kernel every_lipschitz_is_a_commutator)

local notation "commutator" => RET.Neuro.ArborCarriesOnlyTheAspect.commutator
open RET.Convergence.TheHurwitzUnitsSplitOverTheAspect (omegaPow omegaPow_mem)

/-! ## §1 — finite facts -/

/-- **F — the Lipschitz units are units.** -/
theorem lipschitz_sub_units : ∀ x ∈ lipschitz, x ∈ units := by decide

/-- **F — dividing two units with the same aspect gives a Lipschitz unit.** -/
theorem same_aspect_quotient_lipschitz :
    ∀ x ∈ units, ∀ y ∈ units, aspect x = aspect y → mul x (conj y) ∈ lipschitz := by decide

/-- **F — multiplying back recovers the unit.** -/
theorem quotient_mul_cancel : ∀ x ∈ units, ∀ y ∈ units, mul (mul x (conj y)) y = x := by decide

/-- **F — the cube of every unit is Lipschitz.** -/
theorem cube_mem_lipschitz : ∀ x ∈ units, mul (mul x x) x ∈ lipschitz := by decide

/-- **F — every unit has the aspect of exactly one power of `omega`.** -/
theorem aspect_meets_the_complement :
    ∀ x ∈ units, ∃ n : Fin 3, aspect x = aspect (omegaPow n) := by decide

/-! ## §2 — a readout into a commutative group -/

section Readout

variable {M : Type*} [CommGroup M] (φ : HQ → M)
  (hφ : ∀ x ∈ units, ∀ y ∈ units, φ (mul x y) = φ x * φ y)
include hφ

/-- **F — a readout sends `1` to the unit.** -/
theorem readout_one : φ one = 1 := by
  have h := hφ one one_mem one one_mem
  rw [show mul one one = one by decide] at h
  exact mul_left_cancel (a := φ one) (by rw [mul_one]; exact h.symm)

/-- **F — and inverses to inverses.** -/
theorem readout_conj : ∀ x ∈ units, φ (conj x) = (φ x)⁻¹ := by
  intro x hx
  have h := hφ x hx (conj x) (inv_mem x hx)
  rw [mul_conj x hx, readout_one φ hφ] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- **F — a readout sends every commutator to the unit.** -/
theorem readout_kills_commutators :
    ∀ x ∈ units, ∀ y ∈ units, φ (commutator x y) = 1 := by
  intro x hx y hy
  have hxy : mul x y ∈ units := mul_closed x hx y hy
  have hxyx : mul (mul x y) (conj x) ∈ units := mul_closed _ hxy _ (inv_mem x hx)
  unfold RET.Neuro.ArborCarriesOnlyTheAspect.commutator
  rw [hφ _ hxyx _ (inv_mem y hy), hφ _ hxy _ (inv_mem x hx), hφ _ hx _ hy,
    readout_conj φ hφ x hx, readout_conj φ hφ y hy]
  rw [mul_comm (φ x) (φ y), mul_assoc (φ y), mul_inv_cancel, mul_one, mul_inv_cancel]

/-- **F — A READOUT KILLS THE LIPSCHITZ UNITS.** Each of them is a commutator. -/
theorem readout_kills_lipschitz : ∀ x ∈ lipschitz, φ x = 1 := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := every_lipschitz_is_a_commutator z hz
  exact readout_kills_commutators φ hφ x hx y hy

/-- **F — A READOUT FACTORS THROUGH THE ASPECT.** Units with the same aspect have the same
readout. -/
theorem readout_factors_through_aspect :
    ∀ x ∈ units, ∀ y ∈ units, aspect x = aspect y → φ x = φ y := by
  intro x hx y hy hxy
  have hq := same_aspect_quotient_lipschitz x hx y hy hxy
  have hqu : mul x (conj y) ∈ units := lipschitz_sub_units _ hq
  rw [← quotient_mul_cancel x hx y hy, hφ _ hqu _ hy, readout_kills_lipschitz φ hφ _ hq,
    one_mul]

/-- **F — so a readout is read off the complement**: every unit has the readout of the power of
`omega` carrying its aspect. -/
theorem readout_is_read_off_the_complement :
    ∀ x ∈ units, ∃ n : Fin 3, φ x = φ (omegaPow n) := by
  intro x hx
  obtain ⟨n, hn⟩ := aspect_meets_the_complement x hx
  exact ⟨n, readout_factors_through_aspect φ hφ x hx _ (omegaPow_mem n) hn⟩

/-- **F — EVERY READOUT CUBES TO THE UNIT.** -/
theorem readout_cubes_to_one : ∀ x ∈ units, (φ x) ^ 3 = 1 := by
  intro x hx
  have hxx : mul x x ∈ units := mul_closed x hx x hx
  have h := readout_kills_lipschitz φ hφ _ (cube_mem_lipschitz x hx)
  rw [hφ _ hxx _ hx, hφ _ hx _ hx] at h
  rw [pow_succ, pow_two]
  exact h

end Readout

/-- **F — NO SIGN READOUT.** Every composition-respecting map from the units into `ℤˣ` is
trivial. -/
theorem no_sign_readout (φ : HQ → ℤˣ)
    (hφ : ∀ x ∈ units, ∀ y ∈ units, φ (mul x y) = φ x * φ y) : ∀ x ∈ units, φ x = 1 := by
  intro x hx
  have h3 := readout_cubes_to_one φ hφ x hx
  rw [pow_succ, Int.units_sq, one_mul] at h3
  exact h3

/-! ## §3 — squaring -/

/-- **F — a unit squares into the centre `{1, −1}` exactly when it is Lipschitz.** -/
theorem square_central_iff_lipschitz :
    ∀ x ∈ units, (mul x x = one ∨ mul x x = negOne) ↔ x ∈ lipschitz := by decide

/-- **F — squaring doubles the aspect.** -/
theorem aspect_of_square : ∀ x ∈ units, aspect (mul x x) = (2 * aspect x) % 3 := by decide

/-- **F — the aspect is unchanged by squaring exactly on the Lipschitz units.** -/
theorem readout_fixed_by_squaring_iff_lipschitz :
    ∀ x ∈ units, aspect (mul x x) = aspect x ↔ x ∈ lipschitz := by decide

/-! ## §4 — capstone -/

/-- **F (capstone) — a commutative readout keeps only the aspect.**

(i) Every composition-respecting map from the units into a commutative group sends every Lipschitz
unit to the unit, takes equal values on units of equal aspect, and cubes to the unit.
(ii) Into `ℤˣ` every such map is trivial.
(iii) A unit squares into `{1, −1}` exactly when it is Lipschitz; squaring doubles the aspect, and
leaves it unchanged exactly on the Lipschitz units. -/
theorem commutative_readout_keeps_only_the_aspect :
    (∀ {M : Type} [CommGroup M] (φ : HQ → M),
      (∀ x ∈ units, ∀ y ∈ units, φ (mul x y) = φ x * φ y) →
        (∀ x ∈ lipschitz, φ x = 1) ∧
        (∀ x ∈ units, ∀ y ∈ units, aspect x = aspect y → φ x = φ y) ∧
        (∀ x ∈ units, (φ x) ^ 3 = 1)) ∧
    (∀ φ : HQ → ℤˣ, (∀ x ∈ units, ∀ y ∈ units, φ (mul x y) = φ x * φ y) →
      ∀ x ∈ units, φ x = 1) ∧
    (∀ x ∈ units, (mul x x = one ∨ mul x x = negOne) ↔ x ∈ lipschitz) ∧
    (∀ x ∈ units, aspect (mul x x) = (2 * aspect x) % 3) ∧
    (∀ x ∈ units, aspect (mul x x) = aspect x ↔ x ∈ lipschitz) :=
  ⟨fun φ hφ => ⟨readout_kills_lipschitz φ hφ, readout_factors_through_aspect φ hφ,
     readout_cubes_to_one φ hφ⟩,
   no_sign_readout, square_central_iff_lipschitz, aspect_of_square,
   readout_fixed_by_squaring_iff_lipschitz⟩

/-! ## Axiom footprint -/

#print axioms lipschitz_sub_units
#print axioms same_aspect_quotient_lipschitz
#print axioms quotient_mul_cancel
#print axioms cube_mem_lipschitz
#print axioms aspect_meets_the_complement
#print axioms readout_one
#print axioms readout_conj
#print axioms readout_kills_commutators
#print axioms readout_kills_lipschitz
#print axioms readout_factors_through_aspect
#print axioms readout_is_read_off_the_complement
#print axioms readout_cubes_to_one
#print axioms no_sign_readout
#print axioms square_central_iff_lipschitz
#print axioms aspect_of_square
#print axioms readout_fixed_by_squaring_iff_lipschitz
#print axioms commutative_readout_keeps_only_the_aspect

end RET.Convergence.CommutativeReadoutKeepsOnlyTheAspect
