/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheReversalExchangesTheTwoSidesOfTheDepthTwoProduct — on the depth-2 algebra, multiplying on the left
  and multiplying on the right commute; the right multiplications compose in the product's order and
  the left ones in the reverse; a product-reversing map, the lift of the leg reversal among them,
  carries each left multiplication to a right one, while a product-preserving map keeps the side; no
  left multiplication by a position is a right multiplication; the doubling product puts the plain
  copy on the right, and the product with the copy on the left is the opposite product, which the
  reversal carries onto the doubling product

## §1 — the two actions

`lmul a x = a·x` and `rmul b x = x·b` on `HH`. They commute (`left_and_right_commute`), from the
associativity of `HH` (`TheBreakIsWhatTheNextDoublingLoses.quaternions_associate`). Applying `g` and
then `h`: on the right it is multiplication by `g·h`, on the left by `h·g`
(`the_two_sides_compose_in_opposite_orders`).

## §2 — the reversal exchanges the sides

A map reversing products carries `lmul a` to `rmul (τ a)` (`a_reversal_carries_left_to_right`); a map
preserving products carries `lmul a` to `lmul (φ a)` (`a_preserving_map_keeps_the_side`). The lift of
the leg reversal `swapIJ` (`TheReversalLiftsToTheBridgeProduct`) and the doubling's conjugation reverse
products; the trinary rotation `rot` preserves them (`the_reversals_and_the_rotation_on_the_sides`).
If `a·x = x·b` for every `x`, then `a = b` and `a` commutes with everything
(`left_equals_right_only_at_the_centre`), and for each position `u ∈ {iH, jH, kH}` no `b` has
`u·x = x·b` for every `x` (`no_left_multiplication_by_a_position_is_a_right_multiplication`).

## §3 — the side of the copy

With `ℓ = ⟨0, 1⟩ = jH`, the doubling product has `⟨a, 0⟩·ℓ = ⟨0, a⟩` and `ℓ·⟨a, 0⟩ = ⟨0, conj a⟩`,
and these differ at `a = iC` (`the_copy_is_on_the_right`). A product on `HH` that is additive in each
argument, unital, multiplies the old half as `CC`, has `ℓ·⟨a, 0⟩ = ⟨0, a⟩`, `ℓ·ℓ = −1`,
`⟨a, 0⟩·ℓ = ⟨0, conj a⟩` and the right floor is exactly the opposite product `x, y ↦ y·x`
(`the_product_with_the_copy_on_the_left_is_the_opposite`), via
`TheDoublingProductIsForced.the_product_is_forced_HH`. The opposite product is not the doubling product
(`the_opposite_is_not_the_product`), and `swapIJ` and conjugation carry the one onto the other. A
passage composed with its reversal does not see the side: `x·conj x = conj x·x`
(`the_passage_with_its_reversal_is_side_blind`).

## §4 — the cells' order and the addresses

A cell composite takes the first cell's in-end and the second's out-end (`comp_is_first_then_second`),
and reversal reverses composition. The address of the within closure `sinkCell ; sourceCell` is
`addrOf sourceCell · addrOf sinkCell`, not the product in the other order, while the address of the
ambient closure `sourceCell ; sinkCell` is the product in neither order
(`the_addresses_do_not_carry_composition`).

## §5 — the unit product

For units `q, x` of `BinaryTetrahedralUnits`, twice the coordinates of `mul q x` are `mulC (vec x)
(vec q)` (`TheHurwitzUnitsAreTheNormFourVectors.mul_is_mulC_reversed_halved`): multiplying by `q` on the
left in `mul` is multiplying by `vec q` on the right in `mulC` (`the_unit_products_left_is_mulC_right`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheReversalLiftsToTheBridgeProduct
import RET.Convergence.TheDoublingProductIsForced
import RET.Convergence.TheHurwitzUnitsAreTheNormFourVectors
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheReversalExchangesTheTwoSidesOfTheDepthTwoProduct

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  (StarConj conj CD CC HH iC iH jH re_mul im_mul re_add im_add re_neg im_neg re_zero im_zero)
open RET.Convergence.ThePositionsAreTheAnticommutingUnits
  (kH oneH conjZ conj_reverses_products no_two_positions_commute)
open RET.Convergence.TheReversalLiftsToTheBridgeProduct
  (swapIJ rot swapIJ_reverses_products rot_preserves_products)
open RET.Convergence.TheDoublingProductIsForced
  (Demands RightFloor LeftFloor oneCC oneHH oneHH_mul mul_oneHH ellH the_product_is_forced_HH
   cd_copy cd_reverses cd_old_half cd_half_turn oneCC_mul conj_oneCC)
open RET.Convergence.TheGluingFloorHoldsForEveryPair (cd_re_sub cd_im_sub cd_conj_re cd_conj_im int_conj)
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
  (Cell comp rev rev_comp sourceCell sinkCell bridgeCell ambientCell)
open RET.Convergence.TrinaryIsTheDepthTwoBitAddress (addrOf)

/-! ## §1 — the two actions -/

/-- Multiplying on the left by `a`. -/
def lmul (a x : HH) : HH := a * x

/-- Multiplying on the right by `b`. -/
def rmul (b x : HH) : HH := x * b

theorem hh_assoc (x y z : HH) : (x * y) * z = x * (y * z) :=
  RET.Convergence.TheBreakIsWhatTheNextDoublingLoses.quaternions_associate x y z

/-- **F — LEFT AND RIGHT MULTIPLICATIONS COMMUTE.** -/
theorem left_and_right_commute (a b x : HH) : lmul a (rmul b x) = rmul b (lmul a x) :=
  (hh_assoc a x b).symm

/-- **F — the two sides compose in opposite orders**: `g` then `h` on the right is multiplication by
`g·h`, on the left by `h·g`. -/
theorem the_two_sides_compose_in_opposite_orders (g h x : HH) :
    rmul h (rmul g x) = rmul (g * h) x ∧ lmul h (lmul g x) = lmul (h * g) x :=
  ⟨hh_assoc x g h, (hh_assoc h g x).symm⟩

/-! ## §2 — the reversal exchanges the sides -/

/-- **F — A PRODUCT-REVERSING MAP CARRIES LEFT MULTIPLICATION TO RIGHT MULTIPLICATION.** -/
theorem a_reversal_carries_left_to_right {M : Type*} [Mul M] (τ : M → M)
    (hτ : ∀ x y, τ (x * y) = τ y * τ x) (a x : M) : τ (a * x) = τ x * τ a ∧ τ (x * a) = τ a * τ x :=
  ⟨hτ a x, hτ x a⟩

/-- **F — a product-preserving map keeps the side.** -/
theorem a_preserving_map_keeps_the_side {M : Type*} [Mul M] (φ : M → M)
    (hφ : ∀ x y, φ (x * y) = φ x * φ y) (a x : M) : φ (a * x) = φ a * φ x ∧ φ (x * a) = φ x * φ a :=
  ⟨hφ a x, hφ x a⟩

/-- **F — the lift of the leg reversal and conjugation reverse the product; the trinary rotation
preserves it.** -/
theorem the_reversals_and_the_rotation_on_the_sides :
    (∀ a x : HH, swapIJ (lmul a x) = rmul (swapIJ a) (swapIJ x)) ∧
    (∀ a x : HH, conj (lmul a x) = rmul (conj a) (conj x)) ∧
    (∀ a x : HH, rot (lmul a x) = lmul (rot a) (rot x)) :=
  ⟨fun a x => swapIJ_reverses_products conjZ a x, fun a x => conj_reverses_products conjZ a x,
   fun a x => rot_preserves_products conjZ a x⟩

theorem oneH_mul (b : HH) : oneH * b = b := oneHH_mul b

theorem mul_oneH (b : HH) : b * oneH = b := mul_oneHH b

/-- **F — LEFT EQUALS RIGHT ONLY AT THE CENTRE.** If `a·x = x·b` for every `x`, then `a = b` and `a`
commutes with everything. -/
theorem left_equals_right_only_at_the_centre (a b : HH) (h : ∀ x, a * x = x * b) :
    a = b ∧ ∀ x, a * x = x * a := by
  have hab : a = b := by
    have h1 := h oneH
    rwa [mul_oneH, oneH_mul] at h1
  subst hab
  exact ⟨rfl, h⟩

/-- **F — NO LEFT MULTIPLICATION BY A POSITION IS A RIGHT MULTIPLICATION.** -/
theorem no_left_multiplication_by_a_position_is_a_right_multiplication :
    (¬ ∃ b : HH, ∀ x, iH * x = x * b) ∧ (¬ ∃ b : HH, ∀ x, jH * x = x * b) ∧
    (¬ ∃ b : HH, ∀ x, kH * x = x * b) := by
  obtain ⟨hij, hjk, hki⟩ := no_two_positions_commute
  refine ⟨fun ⟨b, hb⟩ => ?_, fun ⟨b, hb⟩ => ?_, fun ⟨b, hb⟩ => ?_⟩
  · exact hij ((left_equals_right_only_at_the_centre _ _ hb).2 jH)
  · exact hjk ((left_equals_right_only_at_the_centre _ _ hb).2 kH)
  · exact hki ((left_equals_right_only_at_the_centre _ _ hb).2 iH)

/-! ## §3 — the side of the copy -/

theorem ellH_eq_jH : ellH = jH := rfl

/-- **F — THE COPY IS ON THE RIGHT.** The new unit on the right of an old element is its copy; on the
left it is the copy of its conjugate; and at `iC` the two differ. -/
theorem the_copy_is_on_the_right :
    (∀ a : CC, (⟨a, 0⟩ : HH) * ellH = ⟨0, a⟩) ∧ (∀ a : CC, ellH * (⟨a, 0⟩ : HH) = ⟨0, conj a⟩) ∧
    (⟨iC, 0⟩ : HH) * ellH ≠ ellH * ⟨iC, 0⟩ :=
  ⟨cd_copy oneCC oneCC_mul, cd_reverses oneCC oneCC_mul, by decide⟩

theorem cc_comm (a c : CC) : c * a = a * c := by
  obtain ⟨a0, a1⟩ := a
  obtain ⟨c0, c1⟩ := c
  ext <;> simp only [re_mul, im_mul, int_conj] <;> ring

/-- **F — THE PRODUCT WITH THE COPY ON THE LEFT IS THE OPPOSITE PRODUCT.** -/
theorem the_product_with_the_copy_on_the_left_is_the_opposite (mul : HH → HH → HH)
    (add_left : ∀ x y z, mul (x + y) z = mul x z + mul y z)
    (add_right : ∀ x y z, mul x (y + z) = mul x y + mul x z)
    (unit_left : ∀ x, mul ⟨oneCC, 0⟩ x = x) (unit_right : ∀ x, mul x ⟨oneCC, 0⟩ = x)
    (old_half : ∀ a c : CC, mul ⟨a, 0⟩ ⟨c, 0⟩ = ⟨a * c, 0⟩)
    (copy_left : ∀ a : CC, mul ⟨0, oneCC⟩ ⟨a, 0⟩ = ⟨0, a⟩)
    (half_turn : mul ⟨0, oneCC⟩ ⟨0, oneCC⟩ = ⟨-oneCC, 0⟩)
    (reverses_right : ∀ a : CC, mul ⟨a, 0⟩ ⟨0, oneCC⟩ = ⟨0, conj a⟩)
    (hr : RightFloor mul) : ∀ x y, mul x y = y * x := by
  have hd : Demands oneCC (fun x y => mul y x) :=
    { add_left := fun x y z => add_right z x y
      add_right := fun x y z => add_left y z x
      unit_left := unit_right
      unit_right := unit_left
      old_half := fun a c => by
        show mul ⟨c, 0⟩ ⟨a, 0⟩ = ⟨a * c, 0⟩
        rw [old_half, cc_comm]
      copy := copy_left
      half_turn := half_turn
      reverses := reverses_right }
  have hl : LeftFloor (fun x y => mul y x) := fun x y => (hr x y).symm
  intro x y
  exact the_product_is_forced_HH (fun x y => mul y x) hd hl y x

/-- **F — and the opposite product has the copy on the left and the right floor.** -/
theorem the_opposite_has_the_copy_on_the_left :
    (∀ a : CC, (⟨0, oneCC⟩ : HH) * ⟨a, 0⟩ = ⟨0, conj a⟩) ∧
    (∀ a : CC, (⟨a, 0⟩ : HH) * ⟨0, oneCC⟩ = ⟨0, a⟩) ∧
    (∀ a c : CC, (⟨c, 0⟩ : HH) * ⟨a, 0⟩ = ⟨a * c, 0⟩) ∧
    RightFloor (fun x y : HH => y * x) :=
  ⟨cd_reverses oneCC oneCC_mul, cd_copy oneCC oneCC_mul,
   fun a c => by rw [cd_old_half, cc_comm], fun x y => (hh_assoc x x y).symm⟩

/-- **F — the opposite product is not the doubling product.** -/
theorem the_opposite_is_not_the_product : ¬ ∀ x y : HH, y * x = x * y :=
  fun h => no_two_positions_commute.1 (h jH iH)

/-- **F — A PASSAGE COMPOSED WITH ITS REVERSAL DOES NOT SEE THE SIDE.** -/
theorem the_passage_with_its_reversal_is_side_blind (x : HH) : x * conj x = conj x * x := by
  obtain ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩ := x
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [re_mul, im_mul, re_add, im_add, re_neg, im_neg, cd_re_sub, cd_im_sub,
      cd_conj_re, cd_conj_im, int_conj] <;> ring

/-! ## §4 — the cells' order and the addresses -/

/-- **F — a cell composite takes the first cell's in-end and the second's out-end, and reversal
reverses composition.** -/
theorem comp_is_first_then_second (p q : Cell) (h : p.2 = q.1) :
    (comp p q h).1 = p.1 ∧ (comp p q h).2 = q.2 ∧ rev (comp p q h) = comp (rev q) (rev p) h.symm :=
  ⟨rfl, rfl, rev_comp p q h⟩

/-- **F — THE ADDRESSES DO NOT CARRY COMPOSITION.** The within closure `sinkCell ; sourceCell` has
address `addrOf sourceCell · addrOf sinkCell` and not the product in the other order; the ambient
closure `sourceCell ; sinkCell` has address equal to the product in neither order. -/
theorem the_addresses_do_not_carry_composition :
    comp sinkCell sourceCell rfl = bridgeCell ∧
    addrOf (comp sinkCell sourceCell rfl) = addrOf sourceCell * addrOf sinkCell ∧
    addrOf (comp sinkCell sourceCell rfl) ≠ addrOf sinkCell * addrOf sourceCell ∧
    comp sourceCell sinkCell rfl = ambientCell ∧
    addrOf (comp sourceCell sinkCell rfl) ≠ addrOf sourceCell * addrOf sinkCell ∧
    addrOf (comp sourceCell sinkCell rfl) ≠ addrOf sinkCell * addrOf sourceCell := by
  refine ⟨rfl, ?_, ?_, rfl, ?_, ?_⟩ <;> decide

/-! ## §5 — the unit product -/

open RET.Neuro.BinaryTetrahedralUnits (HQ units mul iU jU kU)
open RET.Convergence.TheHurwitzUnitsAreTheNormFourVectors (vec swapCD mul_is_mulC_reversed_halved
  swapCD_carries_mul_to_mulC the_orientations_differ)
open RET.Convergence.TheEvenPartIsAQuaternionAlgebra (mulC)

/-- **F — THE UNIT PRODUCT'S LEFT IS `mulC`'S RIGHT.** For units `q, x`, twice the coordinates of
`mul q x` are `mulC (vec x) (vec q)`; the two orientations differ at `iU, jU`; and exchanging the last
two coordinates carries `mul` onto `mulC` in the same order. -/
theorem the_unit_products_left_is_mulC_right :
    (∀ q ∈ units, ∀ x ∈ units, (fun i => 2 * vec (mul q x) i) = mulC (vec x) (vec q)) ∧
    (mul iU jU = kU ∧ mulC (vec iU) (vec jU) = fun i => -(2 * vec kU i)) ∧
    (∀ x ∈ units, ∀ y ∈ units,
      mulC (swapCD (vec x)) (swapCD (vec y)) = swapCD (fun i => 2 * vec (mul x y) i)) :=
  ⟨mul_is_mulC_reversed_halved, the_orientations_differ, swapCD_carries_mul_to_mulC⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — the reversal exchanges the two sides of the depth-2 product.**

(i) Left and right multiplications commute; `g` then `h` is multiplication by `g·h` on the right and by
`h·g` on the left.
(ii) The lift of the leg reversal and conjugation carry each left multiplication to a right one; the
trinary rotation keeps the side; left equals right only at the centre, and never at a position.
(iii) The doubling product puts the plain copy on the right; the product with the copy on the left and
the right floor is the opposite product, which is not the doubling product; a passage composed with its
reversal does not see the side.
(iv) The addresses do not carry cell composition to the product in either order.
(v) The unit product's left multiplication is `mulC`'s right multiplication. -/
theorem the_reversal_exchanges_the_two_sides_of_the_depth_two_product :
    (∀ a b x : HH, lmul a (rmul b x) = rmul b (lmul a x)) ∧
    (∀ g h x : HH, rmul h (rmul g x) = rmul (g * h) x ∧ lmul h (lmul g x) = lmul (h * g) x) ∧
    (∀ a x : HH, swapIJ (lmul a x) = rmul (swapIJ a) (swapIJ x)) ∧
    (∀ a x : HH, conj (lmul a x) = rmul (conj a) (conj x)) ∧
    (∀ a x : HH, rot (lmul a x) = lmul (rot a) (rot x)) ∧
    (∀ a b : HH, (∀ x, a * x = x * b) → a = b ∧ ∀ x, a * x = x * a) ∧
    ((¬ ∃ b : HH, ∀ x, iH * x = x * b) ∧ (¬ ∃ b : HH, ∀ x, jH * x = x * b) ∧
      (¬ ∃ b : HH, ∀ x, kH * x = x * b)) ∧
    ((∀ a : CC, (⟨a, 0⟩ : HH) * ellH = ⟨0, a⟩) ∧ (∀ a : CC, ellH * (⟨a, 0⟩ : HH) = ⟨0, conj a⟩)) ∧
    (∀ mul : HH → HH → HH,
      (∀ x y z, mul (x + y) z = mul x z + mul y z) → (∀ x y z, mul x (y + z) = mul x y + mul x z) →
      (∀ x, mul ⟨oneCC, 0⟩ x = x) → (∀ x, mul x ⟨oneCC, 0⟩ = x) →
      (∀ a c : CC, mul ⟨a, 0⟩ ⟨c, 0⟩ = ⟨a * c, 0⟩) → (∀ a : CC, mul ⟨0, oneCC⟩ ⟨a, 0⟩ = ⟨0, a⟩) →
      mul ⟨0, oneCC⟩ ⟨0, oneCC⟩ = ⟨-oneCC, 0⟩ → (∀ a : CC, mul ⟨a, 0⟩ ⟨0, oneCC⟩ = ⟨0, conj a⟩) →
      RightFloor mul → ∀ x y, mul x y = y * x) ∧
    (¬ ∀ x y : HH, y * x = x * y) ∧
    (∀ x : HH, x * conj x = conj x * x) ∧
    (addrOf (comp sinkCell sourceCell rfl) = addrOf sourceCell * addrOf sinkCell ∧
      addrOf (comp sourceCell sinkCell rfl) ≠ addrOf sourceCell * addrOf sinkCell ∧
      addrOf (comp sourceCell sinkCell rfl) ≠ addrOf sinkCell * addrOf sourceCell) ∧
    (∀ q ∈ units, ∀ x ∈ units, (fun i => 2 * vec (mul q x) i) = mulC (vec x) (vec q)) :=
  ⟨left_and_right_commute, the_two_sides_compose_in_opposite_orders,
   the_reversals_and_the_rotation_on_the_sides.1, the_reversals_and_the_rotation_on_the_sides.2.1,
   the_reversals_and_the_rotation_on_the_sides.2.2, left_equals_right_only_at_the_centre,
   no_left_multiplication_by_a_position_is_a_right_multiplication,
   ⟨the_copy_is_on_the_right.1, the_copy_is_on_the_right.2.1⟩,
   the_product_with_the_copy_on_the_left_is_the_opposite, the_opposite_is_not_the_product,
   the_passage_with_its_reversal_is_side_blind,
   ⟨the_addresses_do_not_carry_composition.2.1, the_addresses_do_not_carry_composition.2.2.2.2.1,
    the_addresses_do_not_carry_composition.2.2.2.2.2⟩,
   the_unit_products_left_is_mulC_right.1⟩

/-! ## Axiom footprint -/

#print axioms left_and_right_commute
#print axioms the_two_sides_compose_in_opposite_orders
#print axioms a_reversal_carries_left_to_right
#print axioms a_preserving_map_keeps_the_side
#print axioms the_reversals_and_the_rotation_on_the_sides
#print axioms left_equals_right_only_at_the_centre
#print axioms no_left_multiplication_by_a_position_is_a_right_multiplication
#print axioms the_copy_is_on_the_right
#print axioms cc_comm
#print axioms the_product_with_the_copy_on_the_left_is_the_opposite
#print axioms the_opposite_has_the_copy_on_the_left
#print axioms the_opposite_is_not_the_product
#print axioms the_passage_with_its_reversal_is_side_blind
#print axioms comp_is_first_then_second
#print axioms the_addresses_do_not_carry_composition
#print axioms the_unit_products_left_is_mulC_right
#print axioms the_reversal_exchanges_the_two_sides_of_the_depth_two_product

end RET.Convergence.TheReversalExchangesTheTwoSidesOfTheDepthTwoProduct
