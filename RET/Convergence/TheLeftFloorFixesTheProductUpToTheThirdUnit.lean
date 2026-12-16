/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheLeftFloorFixesTheProductUpToTheThirdUnit — on `QR = CD (CD ℝ)`, an additive product meeting
  the demands of the doubling and the left floor alone multiplies as the doubling product from
  every left factor off the third unit

## §1 — the old half on the new half

For a product on `QR`, additive in each argument (no real scaling assumed), meeting
`TheDoublingProductIsForced.Demands oneCR` and the left floor, with `ℓ = ⟨0, 1⟩`:
* the linearized left floor at `(ℓ, ⟨⟨0, u⟩, 0⟩, ⟨conj w, 0⟩)` gives
  `⟨⟨0, u⟩, 0⟩·⟨0, w⟩ = ⟨0, ⟨0, u⟩·w⟩` (`f_imag`);
* at `(⟨⟨r, 0⟩, 0⟩, ⟨⟨0, u⟩, 0⟩, ℓ)` it gives `⟨⟨r, 0⟩, 0⟩·⟨0, ⟨0, u⟩⟩ = ⟨0, ⟨0, r u⟩⟩`
  (`f_real_imag`);
* at `(⟨⟨r, 0⟩, 0⟩, ⟨⟨0, 1⟩, 0⟩, ⟨0, ⟨s, 0⟩⟩)` it gives `⟨⟨r, 0⟩, 0⟩·⟨0, ⟨s, 0⟩⟩ = ⟨0, ⟨r s, 0⟩⟩`
  (`f_real_real`);
so the old half multiplies the new half as the doubling product, `⟨a, 0⟩·⟨0, w⟩ = ⟨0, a·w⟩`
(`f_all`).

## §2 — real multiples of the new unit

At `(ℓ, ⟨⟨s/2, 0⟩, 0⟩, ⟨c, 0⟩)`, `(ℓ, ℓ, ⟨conj w, 0⟩)` and `(⟨⟨s/2, 0⟩, 0⟩, ℓ, ⟨0, d⟩)`:
`⟨0, ⟨s, 0⟩⟩·⟨c, 0⟩ = ⟨0, ⟨s, 0⟩·conj c⟩`, `ℓ·⟨0, w⟩ = ⟨−conj w, 0⟩`,
`⟨0, ⟨s, 0⟩⟩·⟨0, d⟩ = ⟨−(conj d·⟨s, 0⟩), 0⟩` (`g_real`, `h_one`, `h_real`).

## §3 — every left factor off the third unit

Hence **`mul_eq_off_the_third_unit`**: every `x` with `x.im.im = 0` multiplies every `y` as the
doubling product; in particular a real scalar multiplies from the left as the scalar
(`rho_left_of_left_floor`) and `x·(r y) = r (x·y)` for such `x`
(`right_scaling_off_the_third_unit`).
The real multiples of the third unit `⟨0, ⟨0, u⟩⟩` are all that remains:
**`the_third_unit_is_all_that_remains`**.

## §4 — capstone

`the_left_floor_fixes_the_product_up_to_the_third_unit` assembles §3.

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheRealProductIsForcedWithoutAssumingItsScaling

set_option linter.unusedVariables false

namespace RET.Convergence.TheLeftFloorFixesTheProductUpToTheThirdUnit

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  (StarConj conj CD re_mul im_mul re_add im_add re_neg im_neg re_zero im_zero)
open RET.Convergence.TheGluingFloorHoldsForEveryPair (cd_re_sub cd_im_sub cd_conj_re cd_conj_im)
open RET.Convergence.TheDoublingProductIsForced (Demands LeftFloor)
open RET.Convergence.ThePositionsAreTheAnticommutingUnits (conjR)
open RET.Convergence.TheTurnOfTheForcedQuaternionsIsTheHopfMap (QR oneCR sc)
open RET.Convergence.TheRealProductIsForcedWithoutAssumingItsScaling (lin_left)

variable {mul : QR → QR → QR}

theorem mul_zero_left (hd : Demands oneCR mul) (y : QR) : mul 0 y = 0 := by
  have h := hd.add_left 0 0 y
  rw [add_zero] at h
  have h2 : mul 0 y + 0 = mul 0 y + mul 0 y := by rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

/-- **F — the old half times the imaginary old unit's multiples.** For real `u`,
`⟨⟨0, u⟩, 0⟩ · ⟨0, w⟩ = ⟨0, ⟨0, u⟩·w⟩`: the left floor at `(ℓ, ⟨⟨0, u⟩, 0⟩, ⟨conj w, 0⟩)`. -/
theorem f_imag (hd : Demands oneCR mul) (hl : LeftFloor mul) (u : ℝ) (w : CD ℝ) :
    mul ⟨⟨0, u⟩, 0⟩ ⟨0, w⟩ = ⟨0, ⟨0, u⟩ * w⟩ := by
  have E := lin_left hd hl ⟨0, oneCR⟩ ⟨⟨0, u⟩, 0⟩ ⟨conj w, 0⟩
  simp only [hd.reverses, hd.copy, hd.old_half] at E
  rw [← hd.add_left] at E
  have h0 : (⟨0, conj (⟨0, u⟩ : CD ℝ)⟩ : QR) + ⟨0, ⟨0, u⟩⟩ = 0 := by
    apply CD.ext <;> apply CD.ext <;> simp [cd_conj_re, cd_conj_im, conjR]
  have hw : conj (conj w) = w := by
    apply CD.ext <;> simp [cd_conj_re, cd_conj_im, conjR]
  rw [h0, mul_zero_left hd, hw] at E
  set F := mul ⟨⟨0, u⟩, 0⟩ ⟨0, w⟩
  obtain ⟨w0, w1⟩ := w
  have a1 := congrArg (fun z : QR => z.re.re) E
  have a2 := congrArg (fun z : QR => z.re.im) E
  have a3 := congrArg (fun z : QR => z.im.re) E
  have a4 := congrArg (fun z : QR => z.im.im) E
  simp only [re_add, im_add, re_mul, im_mul, re_zero, im_zero, cd_conj_re, cd_conj_im,
      conjR] at a1 a2 a3 a4
  apply CD.ext <;> apply CD.ext <;>
    simp only [re_mul, im_mul, re_zero, im_zero, conjR] <;> linarith


theorem conj_conjC (w : CD ℝ) : conj (conj w) = w := by
  apply CD.ext <;> simp [cd_conj_re, cd_conj_im, conjR]

/-- Coordinates of `E` and finishing by `linarith`. -/
macro "coords4 " E:ident : tactic => `(tactic| (
  have a1 := congrArg (fun z : QR => z.re.re) $E
  have a2 := congrArg (fun z : QR => z.re.im) $E
  have a3 := congrArg (fun z : QR => z.im.re) $E
  have a4 := congrArg (fun z : QR => z.im.im) $E
  simp only [re_add, im_add, re_mul, im_mul, re_zero, im_zero, re_neg, im_neg, cd_conj_re,
    cd_conj_im, conjR, cd_re_sub, cd_im_sub] at a1 a2 a3 a4
  apply CD.ext <;> apply CD.ext <;>
    simp only [re_add, im_add, re_mul, im_mul, re_zero, im_zero, re_neg, im_neg, cd_conj_re,
      cd_conj_im, conjR, cd_re_sub, cd_im_sub] <;> linarith))

theorem f_real_imag (hd : Demands oneCR mul) (hl : LeftFloor mul) (r u : ℝ) :
    mul ⟨⟨r, 0⟩, 0⟩ ⟨0, ⟨0, u⟩⟩ = ⟨0, ⟨0, r * u⟩⟩ := by
  have E := lin_left hd hl ⟨⟨r, 0⟩, 0⟩ ⟨⟨0, u⟩, 0⟩ ⟨0, oneCR⟩
  simp only [hd.old_half, hd.copy] at E
  have hi : (⟨⟨0, u⟩, 0⟩ : QR) = ⟨⟨0, u⟩, 0⟩ := rfl
  rw [f_imag hd hl] at E
  set F := mul ⟨⟨r, 0⟩, 0⟩ ⟨0, ⟨0, u⟩⟩
  coords4 E

theorem left_i (hd : Demands oneCR mul) (hl : LeftFloor mul) (w : QR) :
    mul ⟨⟨0, 1⟩, 0⟩ w = ⟨⟨0, 1⟩, 0⟩ * w := by
  have hw : w = ⟨w.re, 0⟩ + ⟨0, w.im⟩ := by apply CD.ext <;> simp
  rw [hw, hd.add_right, hd.old_half, f_imag hd hl]
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := w
  apply CD.ext <;> apply CD.ext <;>
    simp [re_mul, im_mul, conjR]

theorem f_real_real (hd : Demands oneCR mul) (hl : LeftFloor mul) (r s : ℝ) :
    mul ⟨⟨r, 0⟩, 0⟩ ⟨0, ⟨s, 0⟩⟩ = ⟨0, ⟨r * s, 0⟩⟩ := by
  have E := lin_left hd hl ⟨⟨r, 0⟩, 0⟩ ⟨⟨0, 1⟩, 0⟩ ⟨0, ⟨s, 0⟩⟩
  have h1 : (⟨r, 0⟩ : CD ℝ) * ⟨0, 1⟩ = ⟨0, r⟩ := by
    apply CD.ext <;> simp [conjR]
  have h2 : (⟨0, 1⟩ : CD ℝ) * ⟨r, 0⟩ = ⟨0, r⟩ := by
    apply CD.ext <;> simp [conjR]
  have h3 : (⟨0, 1⟩ : CD ℝ) * ⟨s, 0⟩ = ⟨0, s⟩ := by
    apply CD.ext <;> simp [conjR]
  simp only [hd.old_half, h1, h2, f_imag hd hl, h3, f_real_imag hd hl, left_i hd hl] at E
  set F := mul ⟨⟨r, 0⟩, 0⟩ ⟨0, ⟨s, 0⟩⟩
  coords4 E

/-- **F — the old half multiplies the new half as the doubling product**, for all real
coefficients. -/
theorem f_all (hd : Demands oneCR mul) (hl : LeftFloor mul) (a w : CD ℝ) :
    mul ⟨a, 0⟩ ⟨0, w⟩ = ⟨0, a * w⟩ := by
  have ha : (⟨a, 0⟩ : QR) = ⟨⟨a.re, 0⟩, 0⟩ + ⟨⟨0, a.im⟩, 0⟩ := by
    apply CD.ext <;> apply CD.ext <;> simp
  have hw : (⟨0, w⟩ : QR) = ⟨0, ⟨w.re, 0⟩⟩ + ⟨0, ⟨0, w.im⟩⟩ := by
    apply CD.ext <;> apply CD.ext <;> simp
  rw [ha, hd.add_left, hw, hd.add_right, f_real_real hd hl, f_real_imag hd hl, ← hw,
    f_imag hd hl]
  obtain ⟨a0, a1⟩ := a
  obtain ⟨w0, w1⟩ := w
  apply CD.ext <;> apply CD.ext <;>
    simp [re_mul, im_mul, conjR] <;> ring

/-- **F — a real multiple of the new unit multiplies the old half as the doubling product.** -/
theorem g_real (hd : Demands oneCR mul) (hl : LeftFloor mul) (s : ℝ) (c : CD ℝ) :
    mul ⟨0, ⟨s, 0⟩⟩ ⟨c, 0⟩ = ⟨0, ⟨s, 0⟩ * conj c⟩ := by
  have E := lin_left hd hl ⟨0, oneCR⟩ ⟨⟨s / 2, 0⟩, 0⟩ ⟨c, 0⟩
  simp only [hd.reverses, hd.copy, hd.old_half] at E
  rw [← hd.add_left, f_all hd hl] at E
  have h0 : (⟨0, conj (⟨s / 2, 0⟩ : CD ℝ)⟩ : QR) + ⟨0, ⟨s / 2, 0⟩⟩ = ⟨0, ⟨s, 0⟩⟩ := by
    apply CD.ext <;> apply CD.ext <;> simp [cd_conj_re, cd_conj_im, conjR]
  rw [h0] at E
  set F := mul ⟨0, ⟨s, 0⟩⟩ ⟨c, 0⟩
  obtain ⟨c0, c1⟩ := c
  coords4 E

/-- **F — the new unit times the new half.** -/
theorem h_one (hd : Demands oneCR mul) (hl : LeftFloor mul) (w : CD ℝ) :
    mul ⟨0, oneCR⟩ ⟨0, w⟩ = ⟨-conj w, 0⟩ := by
  have E := lin_left hd hl ⟨0, oneCR⟩ ⟨0, oneCR⟩ ⟨conj w, 0⟩
  simp only [hd.half_turn, hd.old_half, hd.reverses, conj_conjC] at E
  set F := mul ⟨0, oneCR⟩ ⟨0, w⟩
  obtain ⟨w0, w1⟩ := w
  simp only [oneCR] at E ⊢
  coords4 E

/-- **F — a real multiple of the new unit times the new half.** -/
theorem h_real (hd : Demands oneCR mul) (hl : LeftFloor mul) (s : ℝ) (d : CD ℝ) :
    mul ⟨0, ⟨s, 0⟩⟩ ⟨0, d⟩ = ⟨-(conj d * ⟨s, 0⟩), 0⟩ := by
  have E := lin_left hd hl ⟨⟨s / 2, 0⟩, 0⟩ ⟨0, oneCR⟩ ⟨0, d⟩
  simp only [hd.reverses, hd.copy] at E
  rw [← hd.add_left, h_one hd hl, hd.old_half, f_all hd hl, h_one hd hl] at E
  have h0 : (⟨0, (⟨s / 2, 0⟩ : CD ℝ)⟩ : QR) + ⟨0, conj ⟨s / 2, 0⟩⟩ = ⟨0, ⟨s, 0⟩⟩ := by
    apply CD.ext <;> apply CD.ext <;> simp [cd_conj_re, cd_conj_im, conjR]
  rw [h0] at E
  set F := mul ⟨0, ⟨s, 0⟩⟩ ⟨0, d⟩
  obtain ⟨d0, d1⟩ := d
  coords4 E

/-- **F — THE LEFT FLOOR FIXES EVERY LEFT FACTOR OFF THE THIRD UNIT.** For a product on `QR`,
additive in each argument (no real scaling assumed), meeting the demands and the left floor, every
left factor `x` with vanishing third coordinate (`x.im.im = 0`, i.e. `x ∈ span{1, iR, jR}`)
multiplies every `y` as the doubling product. -/
theorem mul_eq_off_the_third_unit (hd : Demands oneCR mul) (hl : LeftFloor mul) (x y : QR)
    (hx : x.im.im = 0) : mul x y = x * y := by
  have hxs : x = ⟨x.re, 0⟩ + ⟨0, ⟨x.im.re, 0⟩⟩ := by
    apply CD.ext
    · simp
    · apply CD.ext <;> simp [hx]
  have hys : y = ⟨y.re, 0⟩ + ⟨0, y.im⟩ := by apply CD.ext <;> simp
  rw [hxs, hd.add_left, hys, hd.add_right, hd.add_right, hd.old_half, f_all hd hl, g_real hd hl,
    h_real hd hl]
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  obtain ⟨⟨e, f⟩, ⟨g, k⟩⟩ := y
  simp only at hx
  subst hx
  apply CD.ext <;> apply CD.ext <;>
    simp [re_mul, im_mul, cd_conj_re, cd_conj_im, conjR, cd_re_sub, cd_im_sub] <;> ring

/-- **F — a real scalar multiplies from the left as the scalar.** -/
theorem rho_left_of_left_floor (hd : Demands oneCR mul) (hl : LeftFloor mul) (r : ℝ) (y : QR) :
    mul ⟨⟨r, 0⟩, 0⟩ y = sc r y := by
  rw [mul_eq_off_the_third_unit hd hl _ y rfl]
  obtain ⟨⟨e, f⟩, ⟨g, k⟩⟩ := y
  apply CD.ext <;> apply CD.ext <;>
    simp [sc, re_mul, im_mul, conjR] <;> ring

/-- **F — right real scaling holds off the third unit**: for `x.im.im = 0`,
`x · (r y) = r (x · y)`. -/
theorem right_scaling_off_the_third_unit (hd : Demands oneCR mul) (hl : LeftFloor mul) (r : ℝ)
    (x y : QR) (hx : x.im.im = 0) : mul x (sc r y) = sc r (mul x y) := by
  rw [mul_eq_off_the_third_unit hd hl _ _ hx, mul_eq_off_the_third_unit hd hl _ _ hx]
  exact (RET.Convergence.TheTurnOfTheForcedQuaternionsIsTheHopfMap.cd_realBilinear.smul_right r x y)


/-- **F — the third unit is all that remains.** If, in addition, every real multiple of the third
unit `⟨0, ⟨0, u⟩⟩` multiplies as the doubling product, the product is the doubling product. -/
theorem the_third_unit_is_all_that_remains (hd : Demands oneCR mul) (hl : LeftFloor mul)
    (h3 : ∀ (u : ℝ) (y : QR), mul ⟨0, ⟨0, u⟩⟩ y = ⟨0, ⟨0, u⟩⟩ * y) :
    ∀ x y, mul x y = x * y := by
  intro x y
  have hx : x = ⟨x.re, ⟨x.im.re, 0⟩⟩ + ⟨0, ⟨0, x.im.im⟩⟩ := by
    apply CD.ext
    · simp
    · apply CD.ext <;> simp
  rw [hx, hd.add_left, mul_eq_off_the_third_unit hd hl _ y rfl, h3, ← add_mul]

/-! ## capstone -/

/-- **F (capstone).** For a product on `QR`, additive in each argument, meeting the demands and the
left floor: (i) every left factor off the third unit multiplies as the doubling product; (ii) a real
scalar multiplies from the left as the scalar; (iii) the product is the doubling product as soon as
the real multiples of the third unit multiply as the doubling product. -/
theorem the_left_floor_fixes_the_product_up_to_the_third_unit (mul : QR → QR → QR)
    (hd : Demands oneCR mul) (hl : LeftFloor mul) :
    (∀ x y : QR, x.im.im = 0 → mul x y = x * y) ∧
    (∀ (r : ℝ) (y : QR), mul ⟨⟨r, 0⟩, 0⟩ y = sc r y) ∧
    ((∀ (u : ℝ) (y : QR), mul ⟨0, ⟨0, u⟩⟩ y = ⟨0, ⟨0, u⟩⟩ * y) → ∀ x y, mul x y = x * y) :=
  ⟨fun x y hx => mul_eq_off_the_third_unit hd hl x y hx, rho_left_of_left_floor hd hl,
    the_third_unit_is_all_that_remains hd hl⟩

#print axioms f_imag
#print axioms f_all
#print axioms g_real
#print axioms h_real
#print axioms mul_eq_off_the_third_unit
#print axioms rho_left_of_left_floor
#print axioms right_scaling_off_the_third_unit
#print axioms the_third_unit_is_all_that_remains
#print axioms the_left_floor_fixes_the_product_up_to_the_third_unit

end RET.Convergence.TheLeftFloorFixesTheProductUpToTheThirdUnit
