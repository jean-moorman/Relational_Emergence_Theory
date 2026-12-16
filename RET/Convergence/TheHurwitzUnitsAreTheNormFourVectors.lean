/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheHurwitzUnitsAreTheNormFourVectors — the 24 Hurwitz units, in their doubled coordinates, are
  exactly the integer 4-vectors of norm 4; their product is the even part's coordinate product
  halved, taken in the reverse order; and exchanging the last two coordinates carries the one product
  onto the other

`BinaryTetrahedralUnits` stores a Hurwitz unit by **twice** its coordinates, `⟨a,b,c,d⟩`, and halves
the integer quaternion product (`mul`). `TheEvenPartIsAQuaternionAlgebra` gives the even part of the
doubling in integer coordinates: the element `evalE v` for `v : Fin 4 → ℤ`, the coordinate product
`mulC` with `evalE a * evalE b = evalE (mulC a b)` (`evalE_mul`), and the norm `normC`, the sum of
squared coordinates. This module connects the two.

## The units are the norm-4 vectors

`vec x = ![x.a, x.b, x.c, x.d]`. For all integers, `normC ![a,b,c,d] = 4` holds exactly when
`⟨a,b,c,d⟩` is one of the 24 units (`units_are_the_norm_four_vectors`). The backward direction is
decided over the list; the forward one bounds every coordinate by `2` and decides the remaining
`5⁴` cases.

## The product

For any two units, twice the coordinates of `mul x y` are `mulC (vec y) (vec x)`
(`mul_is_mulC_reversed_halved`), so in the doubling `evalE (2 · vec (mul x y)) = evalE (vec y) *
evalE (vec x)` (`mul_in_the_doubling`). The order is reversed: `mulC` composes the quarter-turns as
`q₀ q₁ = −q₂` (`TheEvenPartIsAQuaternionAlgebra.ev_mul_12`) while `mul iU jU = kU`.

`swapCD` exchanges the last two coordinates. It is an odd permutation of the three imaginary
positions, and it carries the one product onto the other in the same order:
`mulC (swapCD (vec x)) (swapCD (vec y)) = 2 · swapCD (vec (mul x y))` (`swapCD_carries_mul_to_mulC`).
Both statements also hold for the unhalved integer product of arbitrary integer 4-vectors
(`rawMul_is_mulC_reversed`, `swapCD_carries_rawMul_to_mulC`), by `ring`.

0-sorry, no `native_decide`.
-/

import RET.Neuro.BinaryTetrahedralUnits
import RET.Convergence.TheEvenPartIsAQuaternionAlgebra
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheHurwitzUnitsAreTheNormFourVectors

open RET.Neuro.BinaryTetrahedralUnits
open RET.Convergence.TheEvenPartIsAQuaternionAlgebra (evalE evalE_mul mulC normC)

/-! ## §1 — coordinates -/

/-- The four doubled coordinates of `x`. -/
def vec (x : HQ) : Fin 4 → ℤ := ![x.a, x.b, x.c, x.d]

/-- The unhalved integer quaternion product of the doubled coordinates. -/
def rawMul (x y : HQ) : Fin 4 → ℤ :=
  ![x.a * y.a - x.b * y.b - x.c * y.c - x.d * y.d,
    x.a * y.b + x.b * y.a + x.c * y.d - x.d * y.c,
    x.a * y.c - x.b * y.d + x.c * y.a + x.d * y.b,
    x.a * y.d + x.b * y.c - x.c * y.b + x.d * y.a]

/-- Exchanging the last two coordinates. -/
def swapCD (v : Fin 4 → ℤ) : Fin 4 → ℤ := ![v 0, v 1, v 3, v 2]

/-! ## §2 — the units are the norm-4 vectors -/

/-- **F — every unit has norm 4.** -/
theorem units_norm_four : ∀ x ∈ units, normC (vec x) = 4 := by decide

/-- The integers `−2, …, 2`. -/
def window : List ℤ := [-2, -1, 0, 1, 2]

/-- **F — every norm-4 vector with coordinates in the window is a unit.** -/
theorem window_norm_four_mem :
    ∀ a ∈ window, ∀ b ∈ window, ∀ c ∈ window, ∀ d ∈ window,
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 → (⟨a, b, c, d⟩ : HQ) ∈ units := by decide

theorem mem_window {a : ℤ} (h1 : -2 ≤ a) (h2 : a ≤ 2) : a ∈ window := by
  unfold window
  interval_cases a <;> simp

/-- **F — THE UNITS ARE EXACTLY THE INTEGER 4-VECTORS OF NORM 4.** -/
theorem units_are_the_norm_four_vectors (a b c d : ℤ) :
    normC ![a, b, c, d] = 4 ↔ (⟨a, b, c, d⟩ : HQ) ∈ units := by
  constructor
  · intro h
    simp only [normC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h
    have ha2 : a ^ 2 ≤ 4 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hb2 : b ^ 2 ≤ 4 := by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d]
    have hc2 : c ^ 2 ≤ 4 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]
    have hd2 : d ^ 2 ≤ 4 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have bound : ∀ t : ℤ, t ^ 2 ≤ 4 → t ∈ window := fun t ht =>
      mem_window (by nlinarith [sq_nonneg (t + 2)]) (by nlinarith [sq_nonneg (t - 2)])
    exact window_norm_four_mem a (bound a ha2) b (bound b hb2) c (bound c hc2) d (bound d hd2) h
  · intro h
    exact units_norm_four _ h

/-- **F — and there are 24 of them, pairwise distinct.** -/
theorem norm_four_count : units.length = 24 ∧ units.Nodup := ⟨units_card, units_nodup⟩

/-! ## §3 — the product -/

/-- **F — the unhalved product is `mulC` in the reverse order**, for all integer 4-vectors. -/
theorem rawMul_is_mulC_reversed (x y : HQ) : rawMul x y = mulC (vec y) (vec x) := by
  funext i
  fin_cases i <;> simp [rawMul, mulC, vec] <;> ring

/-- **F — on the units the halving is exact.** -/
theorem rawMul_halves : ∀ x ∈ units, ∀ y ∈ units, rawMul x y = fun i => 2 * vec (mul x y) i := by
  decide

/-- **F — THE PRODUCT OF UNITS IS `mulC` IN THE REVERSE ORDER, HALVED.** -/
theorem mul_is_mulC_reversed_halved :
    ∀ x ∈ units, ∀ y ∈ units, (fun i => 2 * vec (mul x y) i) = mulC (vec y) (vec x) := by
  intro x hx y hy
  rw [← rawMul_halves x hx y hy, rawMul_is_mulC_reversed]

/-- **F — so in the doubling, twice a product of units is the even-part product of the factors in
the reverse order.** -/
theorem mul_in_the_doubling :
    ∀ x ∈ units, ∀ y ∈ units,
      evalE (fun i => 2 * vec (mul x y) i) = evalE (vec y) * evalE (vec x) := by
  intro x hx y hy
  rw [evalE_mul, mul_is_mulC_reversed_halved x hx y hy]

/-- **F — the exchange of the last two coordinates carries the unhalved product onto `mulC` in the
same order**, for all integer 4-vectors. -/
theorem swapCD_carries_rawMul_to_mulC (x y : HQ) :
    mulC (swapCD (vec x)) (swapCD (vec y)) = swapCD (rawMul x y) := by
  funext i
  fin_cases i <;> simp [rawMul, mulC, vec, swapCD] <;> ring

/-- **F — on the units: `mulC (swapCD (vec x)) (swapCD (vec y)) = 2 · swapCD (vec (mul x y))`.** -/
theorem swapCD_carries_mul_to_mulC :
    ∀ x ∈ units, ∀ y ∈ units,
      mulC (swapCD (vec x)) (swapCD (vec y)) = swapCD (fun i => 2 * vec (mul x y) i) := by
  intro x hx y hy
  rw [swapCD_carries_rawMul_to_mulC, rawMul_halves x hx y hy]

/-- **F — the two orientations differ**: `mul iU jU = kU` while `mulC` sends the corresponding
coordinate vectors to the negative. -/
theorem the_orientations_differ :
    mul iU jU = kU ∧ mulC (vec iU) (vec jU) = fun i => -(2 * vec kU i) := by decide

/-! ## §4 — capstone -/

/-- **F (capstone) — the Hurwitz units are the norm-4 vectors.**

(i) An integer 4-vector has norm 4 exactly when it is (the doubled coordinates of) one of the 24
units.
(ii) Twice the coordinates of a product of units are `mulC` of the factors in the reverse order; in
the doubling, the even-part product in the reverse order.
(iii) Exchanging the last two coordinates carries the product onto `mulC` in the same order. -/
theorem the_hurwitz_units_are_the_norm_four_vectors :
    (∀ a b c d : ℤ, normC ![a, b, c, d] = 4 ↔ (⟨a, b, c, d⟩ : HQ) ∈ units) ∧
    (∀ x ∈ units, ∀ y ∈ units, (fun i => 2 * vec (mul x y) i) = mulC (vec y) (vec x)) ∧
    (∀ x ∈ units, ∀ y ∈ units,
      evalE (fun i => 2 * vec (mul x y) i) = evalE (vec y) * evalE (vec x)) ∧
    (∀ x ∈ units, ∀ y ∈ units,
      mulC (swapCD (vec x)) (swapCD (vec y)) = swapCD (fun i => 2 * vec (mul x y) i)) :=
  ⟨units_are_the_norm_four_vectors, mul_is_mulC_reversed_halved, mul_in_the_doubling,
   swapCD_carries_mul_to_mulC⟩

/-! ## Axiom footprint -/

#print axioms units_norm_four
#print axioms window_norm_four_mem
#print axioms mem_window
#print axioms units_are_the_norm_four_vectors
#print axioms norm_four_count
#print axioms rawMul_is_mulC_reversed
#print axioms rawMul_halves
#print axioms mul_is_mulC_reversed_halved
#print axioms mul_in_the_doubling
#print axioms swapCD_carries_rawMul_to_mulC
#print axioms swapCD_carries_mul_to_mulC
#print axioms the_orientations_differ
#print axioms the_hurwitz_units_are_the_norm_four_vectors

end RET.Convergence.TheHurwitzUnitsAreTheNormFourVectors
