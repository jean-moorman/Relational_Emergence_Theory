/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheComplexLevelsUnitsAreTheFourGaussianUnits — on the doubling's integral complex level `CC = CD ℤ`
  an element is invertible exactly when its norm `re² + im²` is `1`, and the norm-one elements are
  exactly `±1, ±i`, four of them; no element of `CC` satisfies `z² + z + 1 = 0`; and the Hurwitz units
  lying on the complex slice (no `j`, `k` part) are exactly the four units `±1, ±i`

## §1 — the norm

`z * conj z = ⟨re² + im², 0⟩` (`mul_conj_eq`), and the norm of a product is the product of the norms
(`normSq_mul`).

## §2 — the units

`∃ w, z * w = ⟨1, 0⟩` holds exactly when `re² + im² = 1` (`invertible_iff_normSq_one`), and that holds
exactly when `z` is one of `⟨1,0⟩, ⟨-1,0⟩, ⟨0,1⟩, ⟨0,-1⟩` (`normSq_one_iff`); these are four distinct
elements (`gaussianUnits_card`).

## §3 — no cube root of unity

`z * z + z + ⟨1, 0⟩ ≠ 0` for every `z : CC` (`no_primitive_cube_root`): the imaginary part forces
`im = 0`, and then `re² + re + 1 > 0`. So the unit set of `CC` contains no element of order three.

## §4 — the Hurwitz units on the complex slice

Among the 24 Hurwitz units (`BinaryTetrahedralUnits.units`, doubled coordinates), those with `c = d = 0`
are exactly `⟨±2,0,0,0⟩, ⟨0,±2,0,0⟩`, i.e. `±1, ±i` (`hurwitz_units_on_the_complex_slice`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
import RET.Neuro.BinaryTetrahedralUnits
import Mathlib

namespace RET.Convergence.TheComplexLevelsUnitsAreTheFourGaussianUnits

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  (CC CD StarConj conj re_mul im_mul)

/-! ## §1 — the norm -/

/-- The norm of an element of the integral complex level. -/
def normSq (z : CC) : ℤ := z.re ^ 2 + z.im ^ 2

theorem conj_re (z : CC) : (conj z).re = z.re := rfl
theorem conj_im (z : CC) : (conj z).im = -z.im := rfl

/-- **F — `z · conj z = ⟨re² + im², 0⟩`.** -/
theorem mul_conj_eq (z : CC) : z * conj z = ⟨normSq z, 0⟩ := by
  have h1 : (z * conj z).re = z.re * z.re - (-z.im) * z.im := rfl
  have h2 : (z * conj z).im = (-z.im) * z.re + z.im * z.re := rfl
  ext
  · rw [h1]; unfold normSq; ring
  · rw [h2]; ring

theorem mul_re (z w : CC) : (z * w).re = z.re * w.re - w.im * z.im := rfl
theorem mul_im (z w : CC) : (z * w).im = w.im * z.re + z.im * w.re := rfl

/-- **F — the norm is multiplicative.** -/
theorem normSq_mul (z w : CC) : normSq (z * w) = normSq z * normSq w := by
  unfold normSq
  rw [mul_re, mul_im]
  ring

theorem normSq_nonneg (z : CC) : 0 ≤ normSq z := by
  unfold normSq; positivity

/-! ## §2 — the units -/

/-- **F — an element is invertible exactly when its norm is `1`.** -/
theorem invertible_iff_normSq_one (z : CC) : (∃ w : CC, z * w = ⟨1, 0⟩) ↔ normSq z = 1 := by
  constructor
  · rintro ⟨w, hw⟩
    have h := normSq_mul z w
    rw [hw] at h
    have h1 : normSq (⟨1, 0⟩ : CC) = 1 := by unfold normSq; norm_num
    rw [h1] at h
    exact Int.eq_one_of_mul_eq_one_right (normSq_nonneg z) h.symm
  · intro h
    refine ⟨conj z, ?_⟩
    rw [mul_conj_eq, h]

/-- The four Gaussian units `±1, ±i`. -/
def gaussianUnits : List CC := [⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩]

theorem gaussianUnits_card : gaussianUnits.length = 4 ∧ gaussianUnits.Nodup := by decide

/-- **F — THE NORM-ONE ELEMENTS ARE EXACTLY `±1, ±i`.** -/
theorem normSq_one_iff (z : CC) : normSq z = 1 ↔ z ∈ gaussianUnits := by
  constructor
  · intro h
    unfold normSq at h
    have ha : z.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg z.im]
    have hb : z.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg z.re]
    have ha1 : -1 ≤ z.re ∧ z.re ≤ 1 := ⟨by nlinarith [sq_nonneg (z.re + 1)], by nlinarith [sq_nonneg (z.re - 1)]⟩
    have hb1 : -1 ≤ z.im ∧ z.im ≤ 1 := ⟨by nlinarith [sq_nonneg (z.im + 1)], by nlinarith [sq_nonneg (z.im - 1)]⟩
    obtain ⟨a, b⟩ := z
    simp only at ha1 hb1 h ⊢
    obtain ⟨ha1, ha2⟩ := ha1
    obtain ⟨hb1, hb2⟩ := hb1
    interval_cases a <;> interval_cases b <;> simp_all [gaussianUnits]
  · intro h
    unfold gaussianUnits at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> (unfold normSq; norm_num)

/-- **F — the invertible elements of `CC` are exactly the four Gaussian units.** -/
theorem the_units_are_the_four_gaussian_units (z : CC) :
    (∃ w : CC, z * w = ⟨1, 0⟩) ↔ z ∈ gaussianUnits := by
  rw [invertible_iff_normSq_one, normSq_one_iff]

/-! ## §3 — no cube root of unity -/

/-- **F — NO ELEMENT OF `CC` SATISFIES `z² + z + 1 = 0`.** -/
theorem no_primitive_cube_root (z : CC) : z * z + z + ⟨1, 0⟩ ≠ 0 := by
  intro h
  have hre : (z * z + z + ⟨1, 0⟩ : CC).re = 0 := by rw [h]; rfl
  have him : (z * z + z + ⟨1, 0⟩ : CC).im = 0 := by rw [h]; rfl
  have hre' : (z * z + z + ⟨1, 0⟩ : CC).re = z.re * z.re - z.im * z.im + z.re + 1 := rfl
  have him' : (z * z + z + ⟨1, 0⟩ : CC).im = z.im * z.re + z.im * z.re + z.im + 0 := rfl
  rw [hre'] at hre
  rw [him'] at him
  have hb : z.im * (2 * z.re + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hb with h0 | h0
  · rw [h0] at hre
    nlinarith [sq_nonneg (2 * z.re + 1)]
  · omega

/-! ## §4 — the Hurwitz units on the complex slice -/

open RET.Neuro.BinaryTetrahedralUnits (HQ units)

/-- **F — THE HURWITZ UNITS ON THE COMPLEX SLICE ARE EXACTLY `±1, ±i`** (doubled coordinates). -/
theorem hurwitz_units_on_the_complex_slice :
    units.filter (fun x => x.c = 0 ∧ x.d = 0) = [⟨2, 0, 0, 0⟩, ⟨-2, 0, 0, 0⟩, ⟨0, 2, 0, 0⟩, ⟨0, -2, 0, 0⟩] := by
  decide

/-! ## §5 — capstone -/

/-- **F (capstone) — the complex level's units are the four Gaussian units.**
(i) An element of `CC = CD ℤ` is invertible exactly when it is one of `±1, ±i`, four distinct elements.
(ii) No element of `CC` satisfies `z² + z + 1 = 0`.
(iii) The Hurwitz units on the complex slice are exactly `±1, ±i`. -/
theorem the_complex_levels_units_are_the_four_gaussian_units :
    (∀ z : CC, (∃ w : CC, z * w = ⟨1, 0⟩) ↔ z ∈ gaussianUnits) ∧
    (gaussianUnits.length = 4 ∧ gaussianUnits.Nodup) ∧
    (∀ z : CC, z * z + z + ⟨1, 0⟩ ≠ 0) ∧
    units.filter (fun x => x.c = 0 ∧ x.d = 0) =
      [⟨2, 0, 0, 0⟩, ⟨-2, 0, 0, 0⟩, ⟨0, 2, 0, 0⟩, ⟨0, -2, 0, 0⟩] :=
  ⟨the_units_are_the_four_gaussian_units, gaussianUnits_card, no_primitive_cube_root,
   hurwitz_units_on_the_complex_slice⟩

#print axioms mul_conj_eq
#print axioms normSq_mul
#print axioms invertible_iff_normSq_one
#print axioms normSq_one_iff
#print axioms the_units_are_the_four_gaussian_units
#print axioms no_primitive_cube_root
#print axioms hurwitz_units_on_the_complex_slice
#print axioms the_complex_levels_units_are_the_four_gaussian_units

end RET.Convergence.TheComplexLevelsUnitsAreTheFourGaussianUnits
