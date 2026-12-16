/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheReversalLiftsToTheBridgeProduct — the reversal of a relating's two ends lifts to the depth-2
  algebra as the exchange of the two single-bit units; that lift is the only additive one, it fixes the
  bridge unit, it reverses the depth-2 product, and on the twelve-point body it is the end-exchange,
  carrying `body t` into itself exactly at equilibrium

## §1 — the lift of the reversal

`rev` exchanges a relating's two ends (`TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.rev`), reverses
composition (`rev_comp`) and fixes exactly the two closures (`rev_fixes_the_two_closures`). `swapIJ`
exchanges the `iH` and `jH` coordinates of a depth-2 element. On the four depth-2 addresses
`addrOf (rev c) = swapIJ (addrOf c)` (`the_reversal_lifts_to_swapIJ`): `swapIJ` exchanges `iH` and `jH`
and fixes the unit and the bridge unit `kH = addrOf bridgeCell` (`swapIJ_on_the_units`).

Every additive map on the depth-2 algebra that sends each address to the address of its reversal is
`swapIJ` (`the_additive_lift_is_unique`), since each depth-2 element is the integer combination of the
four address units (`decomposition`).

## §2 — the lift reverses the product

`swapIJ` reverses products, over any commutative ring with trivial conjugation
(`swapIJ_reverses_products`), is an involution (`swapIJ_involutive`), and is not multiplicative
(`swapIJ_reverses_and_does_not_preserve`).

## §3 — the trinary's rotation, and the earlier presentation

`rot` cycles the three unit coordinates `iH → jH → kH → iH`. It preserves products
(`rot_preserves_products`), carries `body t` into itself (`rot_preserves_the_body`), and conjugates
`swapIJ` to `ThePositionsAreTheAnticommutingUnits.swapJK` (`swapJK_is_swapIJ_rotated`).

## §4 — the lift on the twelve-point body

For `t ≠ 0`, `swapIJ` carries `body t` onto `body t⁻¹` scaled by `t` (`swapIJ_carries_the_body`). For
`t > 0` it carries `body t` into itself exactly when `t = 1` (`swapIJ_preserves_the_body_iff`), which is
the shipped `Equilibrium t` (`swapIJ_preserves_the_body_iff_equilibrium`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.ThePositionsAreTheAnticommutingUnits
import RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheReversalLiftsToTheBridgeProduct

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Convergence.TrinaryIsTheDepthTwoBitAddress (addrOf)
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
  (Cell rev comp rev_comp rev_fixes_the_two_closures ambientCell bridgeCell)
open RET.Convergence.ThePositionsAreTheAnticommutingUnits
  (kH oneH pureQ pureQ_inj pureQ_congr conj_CD swapJK body scaleQ scaleQ_pureQ conjR)

/-! ## §1 — the lift of the reversal -/

section Maps

variable {R : Type*} [CommRing R] [StarConj R]

/-- The **`iH`–`jH` exchange**: the `iH` and `jH` coordinates swapped. -/
def swapIJ (x : CD (CD R)) : CD (CD R) := ⟨⟨x.re.re, x.im.re⟩, ⟨x.re.im, x.im.im⟩⟩

/-- The **rotation of the three unit coordinates**, `iH → jH → kH → iH`. -/
def rot (x : CD (CD R)) : CD (CD R) := ⟨⟨x.re.re, x.im.im⟩, ⟨x.re.im, x.im.re⟩⟩

/-- Its inverse. -/
def rotInv (x : CD (CD R)) : CD (CD R) := ⟨⟨x.re.re, x.im.re⟩, ⟨x.im.im, x.re.im⟩⟩

omit [StarConj R] in
theorem swapIJ_pureQ (a b c : R) : swapIJ (pureQ a b c) = pureQ b a c := rfl

omit [StarConj R] in
theorem rot_pureQ (a b c : R) : rot (pureQ a b c) = pureQ c a b := rfl

omit [CommRing R] [StarConj R] in
/-- **F — the exchange is an involution.** -/
theorem swapIJ_involutive (x : CD (CD R)) : swapIJ (swapIJ x) = x := rfl

omit [CommRing R] [StarConj R] in
theorem rot_rotInv (x : CD (CD R)) : rot (rotInv x) = x := rfl

omit [CommRing R] [StarConj R] in
/-- **F — the earlier exchange is this one, rotated.** -/
theorem swapJK_is_swapIJ_rotated (x : CD (CD R)) : swapJK x = rot (swapIJ (rotInv x)) := rfl

variable (hR : ∀ x : R, StarConj.conj x = x)
include hR

/-- **F — THE LIFT REVERSES THE PRODUCT.** -/
theorem swapIJ_reverses_products (x y : CD (CD R)) :
    swapIJ (x * y) = swapIJ y * swapIJ x := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [swapIJ, re_mul, im_mul, conj_CD, hR, sub_eq_add_neg, re_neg, im_neg,
      re_add, im_add] <;> ring

/-- **F — the rotation preserves the product.** -/
theorem rot_preserves_products (x y : CD (CD R)) : rot (x * y) = rot x * rot y := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [rot, re_mul, im_mul, conj_CD, hR, sub_eq_add_neg, re_neg, im_neg,
      re_add, im_add] <;> ring

end Maps

/-! ### on the depth-2 addresses -/

/-- **F — the bridge unit is the bridge cell's address.** -/
theorem the_bridge_unit_is_the_bridge_address : addrOf bridgeCell = kH := by decide

/-- **F — THE REVERSAL LIFTS TO THE `iH`–`jH` EXCHANGE**, on all four addresses. -/
theorem the_reversal_lifts_to_swapIJ : ∀ c : Cell, addrOf (rev c) = swapIJ (addrOf c) := by
  decide

/-- **F — the lift exchanges the single-bit units and fixes the unit and the bridge unit.** -/
theorem swapIJ_on_the_units :
    swapIJ iH = jH ∧ swapIJ jH = iH ∧ swapIJ kH = kH ∧ swapIJ oneH = oneH := by decide

/-- **F (re-exported) — the reversal reverses composition, and fixes exactly the two closures.** -/
theorem the_reversal_reverses_composition :
    (∀ (p q : Cell) (h : p.2 = q.1), rev (comp p q h) = comp (rev q) (rev p) h.symm) ∧
    (∀ c : Cell, rev c = c ↔ (c = ambientCell ∨ c = bridgeCell)) :=
  ⟨rev_comp, rev_fixes_the_two_closures⟩

/-- **F — the lift is not multiplicative, and it is product-reversing.** -/
theorem swapIJ_reverses_and_does_not_preserve :
    swapIJ (iH * jH) = swapIJ jH * swapIJ iH ∧ swapIJ (iH * jH) ≠ swapIJ iH * swapIJ jH := by
  decide

/-! ### the additive lift is unique -/

/-- The real part, as an additive map. -/
def reHom {A : Type*} [NonUnitalNonAssocRing A] [StarConj A] : CD A →+ A where
  toFun := CD.re
  map_zero' := rfl
  map_add' := fun _ _ => rfl

/-- The imaginary part, as an additive map. -/
def imHom {A : Type*} [NonUnitalNonAssocRing A] [StarConj A] : CD A →+ A where
  toFun := CD.im
  map_zero' := rfl
  map_add' := fun _ _ => rfl

theorem zsmul_re {A : Type*} [NonUnitalNonAssocRing A] [StarConj A] (n : ℤ) (y : CD A) :
    (n • y).re = n • y.re := map_zsmul reHom n y

theorem zsmul_im {A : Type*} [NonUnitalNonAssocRing A] [StarConj A] (n : ℤ) (y : CD A) :
    (n • y).im = n • y.im := map_zsmul imHom n y

theorem kH_eq : kH = (⟨0, ⟨0, 1⟩⟩ : HH) := by decide

/-- **F — every depth-2 element is the integer combination of the four address units.** -/
theorem decomposition (x : HH) :
    x = x.re.re • oneH + x.re.im • iH + x.im.re • jH + x.im.im • kH := by
  rw [kH_eq]
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp [zsmul_re, zsmul_im, oneH, iH, jH, iC]

/-- `swapIJ` as an additive map. -/
def swapIJHom : HH →+ HH where
  toFun := swapIJ
  map_zero' := rfl
  map_add' := fun _ _ => rfl

/-- **F — THE ADDITIVE LIFT IS UNIQUE.** An additive map sending each depth-2 address to the address
of its reversal is `swapIJ`. -/
theorem the_additive_lift_is_unique (f : HH →+ HH)
    (hf : ∀ c : Cell, f (addrOf c) = addrOf (rev c)) : ∀ x : HH, f x = swapIJ x := by
  have h0 : f oneH = swapIJHom oneH := hf (false, false)
  have h1 : f iH = swapIJHom iH := hf (false, true)
  have h2 : f jH = swapIJHom jH := hf (true, false)
  have h3 : f kH = swapIJHom kH := hf (true, true)
  intro x
  show f x = swapIJHom x
  rw [decomposition x]
  simp only [map_add, map_zsmul, h0, h1, h2, h3]

/-! ## §3 — the rotation on the body -/

/-- **F — the trinary's rotation carries `body t` into itself.** -/
theorem rot_preserves_the_body (t : ℝ) : ∀ x ∈ body t, rot x ∈ body t := by
  rintro x ⟨s₁, s₂, h1, h2, hx | hx | hx⟩ <;> subst hx <;> rw [rot_pureQ]
  · exact ⟨s₁, s₂, h1, h2, Or.inr (Or.inl rfl)⟩
  · exact ⟨s₁, s₂, h1, h2, Or.inr (Or.inr rfl)⟩
  · exact ⟨s₁, s₂, h1, h2, Or.inl rfl⟩

/-! ## §4 — the lift on the twelve-point body -/

/-- **F — THE LIFT CARRIES `body t` ONTO `body t⁻¹` SCALED BY `t`.** -/
theorem swapIJ_carries_the_body (t : ℝ) (ht : t ≠ 0) :
    swapIJ '' body t = scaleQ t '' body t⁻¹ := by
  ext x
  constructor
  · rintro ⟨y, ⟨s₁, s₂, h1, h2, hy | hy | hy⟩, rfl⟩ <;> subst hy <;> rw [swapIJ_pureQ]
    · refine ⟨pureQ (s₁ * t⁻¹) 0 s₂, ⟨s₂, s₁, h2, h1, Or.inr (Or.inl rfl)⟩, ?_⟩
      rw [scaleQ_pureQ]
      exact pureQ_congr (by field_simp) (by ring) (by ring)
    · refine ⟨pureQ 0 s₂ (s₁ * t⁻¹), ⟨s₂, s₁, h2, h1, Or.inl rfl⟩, ?_⟩
      rw [scaleQ_pureQ]
      exact pureQ_congr (by ring) (by ring) (by field_simp)
    · refine ⟨pureQ s₂ (s₁ * t⁻¹) 0, ⟨s₂, s₁, h2, h1, Or.inr (Or.inr rfl)⟩, ?_⟩
      rw [scaleQ_pureQ]
      exact pureQ_congr (by ring) (by field_simp) (by ring)
  · rintro ⟨y, ⟨s₁, s₂, h1, h2, hy | hy | hy⟩, rfl⟩ <;> subst hy <;> rw [scaleQ_pureQ]
    · refine ⟨pureQ (s₁ * t) 0 s₂, ⟨s₂, s₁, h2, h1, Or.inr (Or.inl rfl)⟩, ?_⟩
      rw [swapIJ_pureQ]
      exact pureQ_congr (by ring) (by ring) (by field_simp)
    · refine ⟨pureQ 0 s₂ (s₁ * t), ⟨s₂, s₁, h2, h1, Or.inl rfl⟩, ?_⟩
      rw [swapIJ_pureQ]
      exact pureQ_congr (by field_simp) (by ring) (by ring)
    · refine ⟨pureQ s₂ (s₁ * t) 0, ⟨s₂, s₁, h2, h1, Or.inr (Or.inr rfl)⟩, ?_⟩
      rw [swapIJ_pureQ]
      exact pureQ_congr (by ring) (by field_simp) (by ring)

/-- **F — THE LIFT CARRIES `body t` INTO ITSELF EXACTLY WHEN `t = 1`**, for `t > 0`. -/
theorem swapIJ_preserves_the_body_iff (t : ℝ) (ht : 0 < t) :
    (∀ x ∈ body t, swapIJ x ∈ body t) ↔ t = 1 := by
  constructor
  · intro h
    have hmem : pureQ 0 1 (1 * t) ∈ body t := ⟨1, 1, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
    obtain ⟨s₁, s₂, h1, h2, hx | hx | hx⟩ := h _ hmem <;> rw [swapIJ_pureQ] at hx <;>
      obtain ⟨e1, e2, e3⟩ := pureQ_inj hx
    · linarith
    · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> linarith
    · linarith
  · rintro rfl x ⟨s₁, s₂, h1, h2, hx | hx | hx⟩ <;> subst hx <;> rw [swapIJ_pureQ]
    · exact ⟨s₂, s₁, h2, h1, Or.inr (Or.inl (pureQ_congr (by ring) rfl (by ring)))⟩
    · exact ⟨s₂, s₁, h2, h1, Or.inl (pureQ_congr rfl (by ring) (by ring))⟩
    · exact ⟨s₂, s₁, h2, h1, Or.inr (Or.inr (pureQ_congr (by ring) (by ring) rfl))⟩

/-- **F — and that is the shipped equilibrium condition.** -/
theorem swapIJ_preserves_the_body_iff_equilibrium (t : ℝ) (ht : 0 < t) :
    (∀ x ∈ body t, swapIJ x ∈ body t) ↔
      RET.Convergence.JitterbugHalfSystolePassage.Equilibrium t := by
  rw [swapIJ_preserves_the_body_iff t ht, RET.Convergence.JitterbugHalfSystolePassage.equilibrium_iff]

/-! ## §5 — capstone -/

/-- **F (capstone) — the reversal lifts to the bridge product.**

(i) The reversal of a relating's two ends reverses composition and fixes exactly the two closures; on
the four depth-2 addresses it lifts to `swapIJ`, which exchanges `iH` and `jH` and fixes the unit and
the bridge unit `kH = addrOf bridgeCell`.
(ii) Every additive map sending each address to the address of its reversal is `swapIJ`.
(iii) `swapIJ` reverses the depth-2 product and does not preserve it.
(iv) The rotation of the three unit coordinates preserves the product and carries `body t` into itself,
and conjugates `swapIJ` to `swapJK`.
(v) `swapIJ` carries `body t` onto `body t⁻¹` scaled by `t`, and for `t > 0` carries `body t` into itself
exactly when `Equilibrium t`. -/
theorem the_reversal_lifts_to_the_bridge_product :
    ((∀ (p q : Cell) (h : p.2 = q.1), rev (comp p q h) = comp (rev q) (rev p) h.symm) ∧
      (∀ c : Cell, rev c = c ↔ (c = ambientCell ∨ c = bridgeCell))) ∧
    (∀ c : Cell, addrOf (rev c) = swapIJ (addrOf c)) ∧
    (addrOf bridgeCell = kH ∧ swapIJ kH = kH) ∧
    (∀ f : HH →+ HH, (∀ c : Cell, f (addrOf c) = addrOf (rev c)) → ∀ x : HH, f x = swapIJ x) ∧
    (∀ x y : CD (CD ℝ), swapIJ (x * y) = swapIJ y * swapIJ x) ∧
    (swapIJ (iH * jH) ≠ swapIJ iH * swapIJ jH) ∧
    (∀ x y : CD (CD ℝ), rot (x * y) = rot x * rot y) ∧
    (∀ t : ℝ, ∀ x ∈ body t, rot x ∈ body t) ∧
    (∀ x : CD (CD ℝ), swapJK x = rot (swapIJ (rotInv x))) ∧
    (∀ t : ℝ, t ≠ 0 → swapIJ '' body t = scaleQ t '' body t⁻¹) ∧
    (∀ t : ℝ, 0 < t → ((∀ x ∈ body t, swapIJ x ∈ body t) ↔
      RET.Convergence.JitterbugHalfSystolePassage.Equilibrium t)) :=
  ⟨the_reversal_reverses_composition, the_reversal_lifts_to_swapIJ,
   ⟨the_bridge_unit_is_the_bridge_address, swapIJ_on_the_units.2.2.1⟩,
   the_additive_lift_is_unique, swapIJ_reverses_products conjR,
   swapIJ_reverses_and_does_not_preserve.2, rot_preserves_products conjR,
   rot_preserves_the_body, swapJK_is_swapIJ_rotated, swapIJ_carries_the_body,
   swapIJ_preserves_the_body_iff_equilibrium⟩

/-! ## Axiom footprint -/

#print axioms swapIJ_reverses_products
#print axioms rot_preserves_products
#print axioms the_bridge_unit_is_the_bridge_address
#print axioms the_reversal_lifts_to_swapIJ
#print axioms swapIJ_on_the_units
#print axioms the_reversal_reverses_composition
#print axioms swapIJ_reverses_and_does_not_preserve
#print axioms decomposition
#print axioms the_additive_lift_is_unique
#print axioms rot_preserves_the_body
#print axioms swapIJ_carries_the_body
#print axioms swapIJ_preserves_the_body_iff
#print axioms swapIJ_preserves_the_body_iff_equilibrium
#print axioms the_reversal_lifts_to_the_bridge_product

end RET.Convergence.TheReversalLiftsToTheBridgeProduct
