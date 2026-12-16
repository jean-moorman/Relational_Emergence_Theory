/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheRealProductIsForcedWithoutAssumingItsScaling — on `QR = CD (CD ℝ)`, a product that is only
  additive, meeting the demands of the doubling and both pairwise floors, is real bilinear and is
  the doubling product

## §1 — the floors, linearized

From additivity alone, the left floor gives `(x·z)·y + (z·x)·y = x·(z·y) + z·(x·y)` (`lin_left`) and
the right floor gives `(y·x)·z + (y·z)·x = y·(x·z) + y·(z·x)` (`lin_right`), for all `x, y, z`.

## §2 — a real scalar acts as a scalar on the new half

With `ρ = ⟨⟨r, 0⟩, 0⟩` (`rho r`) and `ℓ = ⟨0, 1⟩`: the linearized floors at `(⟨d, 0⟩, ρ, ℓ)`
(left and right) and at `(ℓ, ρ, ⟨conj d, 0⟩)` (left and right), with the old half, the copy and the
reversal-crossing, give four linear relations among `ρ·⟨0, d⟩`, `⟨0, d⟩·ρ`, `⟨d, 0⟩·⟨0, r⟩` and
`⟨0, r⟩·⟨conj d, 0⟩`, whose only solution has `ρ·⟨0, d⟩ = ⟨0, d⟩·ρ = ⟨0, r·d⟩` (`rho_new`).

## §3 — real scaling is derived

Hence `ρ·w = w·ρ = r·w` for every `w` (`rho_left`, `rho_right`). The linearized floors at
`(x, ρ, y)` and `(x, y, ρ)` then give `2·(r x)·y = x·(r y) + r·(x y)` and
`r·(x y) + (r x)·y = 2·x·(r y)`, so
`(r x)·y = x·(r y) = r·(x y)`: **`realBilinear_of_floors`**. With
`TheTurnOfTheForcedQuaternionsIsTheHopfMap.the_product_is_forced_HR`:
**`the_real_product_is_forced`**.

## §4 — capstone

`the_real_product_is_forced_without_assuming_its_scaling`: the hypotheses (additivity, the demands,
both floors) imply real bilinearity and the doubling product, and the doubling product meets them.

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheTurnOfTheForcedQuaternionsIsTheHopfMap

set_option linter.unusedVariables false

namespace RET.Convergence.TheRealProductIsForcedWithoutAssumingItsScaling

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  (StarConj conj CD re_mul im_mul re_add im_add re_neg im_neg re_zero im_zero)
open RET.Convergence.TheGluingFloorHoldsForEveryPair (cd_re_sub cd_im_sub cd_conj_re cd_conj_im)
open RET.Convergence.TheDoublingProductIsForced (Demands LeftFloor RightFloor)
open RET.Convergence.ThePositionsAreTheAnticommutingUnits (conjR)
open RET.Convergence.TheTurnOfTheForcedQuaternionsIsTheHopfMap
  (QR oneCR sc RealBilinear the_product_is_forced_HR)

variable {mul : QR → QR → QR}

/-! ## §1 — the floors, linearized -/

/-- **F — the left floor, linearized**: `(x·z)·y + (z·x)·y = x·(z·y) + z·(x·y)`. -/
theorem lin_left (hd : Demands oneCR mul) (hl : LeftFloor mul) (x z y : QR) :
    mul (mul x z) y + mul (mul z x) y = mul x (mul z y) + mul z (mul x y) := by
  have h := hl (x + z) y
  simp only [hd.add_left, hd.add_right] at h
  rw [hl x y, hl z y] at h
  rw [← sub_eq_zero] at h ⊢
  abel_nf at h ⊢
  exact h

/-- **F — the right floor, linearized**: `(y·x)·z + (y·z)·x = y·(x·z) + y·(z·x)`. -/
theorem lin_right (hd : Demands oneCR mul) (hr : RightFloor mul) (y x z : QR) :
    mul (mul y x) z + mul (mul y z) x = mul y (mul x z) + mul y (mul z x) := by
  have h := hr (x + z) y
  simp only [hd.add_left, hd.add_right] at h
  rw [hr x y, hr z y] at h
  rw [← sub_eq_zero] at h ⊢
  abel_nf at h ⊢
  exact h


/-! ## §2 — a real scalar acts as a scalar on the new half -/

/-- The real scalar `r`, placed in the old half: `⟨⟨r, 0⟩, 0⟩`. -/
def rho (r : ℝ) : QR := ⟨⟨r, 0⟩, 0⟩

theorem conj_real (r : ℝ) : conj (⟨r, 0⟩ : CD ℝ) = ⟨r, 0⟩ := by
  ext <;> simp [cd_conj_re, cd_conj_im, conjR]

theorem conj_conj_CR (d : CD ℝ) : conj (conj d) = d := by
  ext <;> simp [cd_conj_re, cd_conj_im, conjR]

/-- **F — on the new half, a real scalar multiplies from either side as the scalar.** From the
linearized floors at `(⟨d, 0⟩, ρ, ℓ)`, `(ℓ, ρ, ⟨conj d, 0⟩)` and their right-floor counterparts,
with `ρ = ⟨⟨r, 0⟩, 0⟩` and `ℓ = ⟨0, 1⟩`: the four unknown products `ρ·⟨0, d⟩`, `⟨0, d⟩·ρ`,
`⟨d, 0⟩·(rℓ)`, `(rℓ)·⟨conj d, 0⟩` satisfy four linear relations whose only solution is the scalar
one. -/
theorem rho_new (hd : Demands oneCR mul) (hl : LeftFloor mul) (hr : RightFloor mul) (r : ℝ)
    (d : CD ℝ) :
    mul (rho r) ⟨0, d⟩ = ⟨0, ⟨r, 0⟩ * d⟩ ∧ mul ⟨0, d⟩ (rho r) = ⟨0, ⟨r, 0⟩ * d⟩ := by
  have hcopy := hd.copy
  have hrev := hd.reverses
  have hold := hd.old_half
  have E1 := lin_left hd hl ⟨d, 0⟩ (rho r) ⟨0, oneCR⟩
  have E2 := lin_right hd hr ⟨d, 0⟩ ⟨0, oneCR⟩ (rho r)
  have E3 := lin_left hd hl ⟨0, oneCR⟩ (rho r) ⟨conj d, 0⟩
  have E4 := lin_right hd hr ⟨0, oneCR⟩ ⟨conj d, 0⟩ (rho r)
  simp only [rho, hold, hcopy, hrev, conj_real, conj_conj_CR] at E1 E2 E3 E4 ⊢
  set α := mul ⟨⟨r, 0⟩, 0⟩ ⟨0, d⟩ with hα
  set β := mul ⟨0, d⟩ ⟨⟨r, 0⟩, 0⟩ with hβ
  set γ := mul ⟨d, 0⟩ ⟨0, ⟨r, 0⟩⟩ with hγ
  set δ := mul ⟨0, ⟨r, 0⟩⟩ ⟨conj d, 0⟩ with hδ
  obtain ⟨d0, d1⟩ := d
  have a1 := congrArg (fun z : QR => z.re.re) E1
  have a2 := congrArg (fun z : QR => z.re.im) E1
  have a3 := congrArg (fun z : QR => z.im.re) E1
  have a4 := congrArg (fun z : QR => z.im.im) E1
  have b1 := congrArg (fun z : QR => z.re.re) E2
  have b2 := congrArg (fun z : QR => z.re.im) E2
  have b3 := congrArg (fun z : QR => z.im.re) E2
  have b4 := congrArg (fun z : QR => z.im.im) E2
  have c1 := congrArg (fun z : QR => z.re.re) E3
  have c2 := congrArg (fun z : QR => z.re.im) E3
  have c3 := congrArg (fun z : QR => z.im.re) E3
  have c4 := congrArg (fun z : QR => z.im.im) E3
  have e1 := congrArg (fun z : QR => z.re.re) E4
  have e2 := congrArg (fun z : QR => z.re.im) E4
  have e3 := congrArg (fun z : QR => z.im.re) E4
  have e4 := congrArg (fun z : QR => z.im.im) E4
  simp only [re_add, im_add, re_mul, im_mul, re_zero, im_zero, cd_conj_re, cd_conj_im,
    conjR] at a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 e1 e2 e3 e4
  constructor
  · apply CD.ext <;> apply CD.ext <;>
      simp only [re_mul, im_mul, re_zero, im_zero, conjR] <;> linarith
  · apply CD.ext <;> apply CD.ext <;>
      simp only [re_mul, im_mul, re_zero, im_zero, conjR] <;> linarith


/-! ## §3 — real scaling is derived -/

theorem split (w : QR) : w = ⟨w.re, 0⟩ + ⟨0, w.im⟩ := by
  apply CD.ext <;> simp

/-- **F — a real scalar placed in the old half multiplies every element as the scalar, from the
left.** -/
theorem rho_left (hd : Demands oneCR mul) (hl : LeftFloor mul) (hr : RightFloor mul) (r : ℝ)
    (w : QR) : mul (rho r) w = sc r w := by
  conv_lhs => rw [split w]
  rw [hd.add_right, (rho_new hd hl hr r w.im).1, show rho r = ⟨⟨r, 0⟩, 0⟩ from rfl, hd.old_half]
  apply CD.ext <;> apply CD.ext <;>
    simp [sc, re_mul, im_mul, conjR] <;> ring

/-- **F — … and from the right.** -/
theorem rho_right (hd : Demands oneCR mul) (hl : LeftFloor mul) (hr : RightFloor mul) (r : ℝ)
    (w : QR) : mul w (rho r) = sc r w := by
  conv_lhs => rw [split w]
  rw [hd.add_left, (rho_new hd hl hr r w.im).2, show rho r = ⟨⟨r, 0⟩, 0⟩ from rfl, hd.old_half]
  apply CD.ext <;> apply CD.ext <;>
    simp [sc, re_mul, im_mul, conjR] <;> ring

/-- **F — REAL BILINEARITY IS A CONSEQUENCE.** A product on `QR`, additive in each argument,
meeting the demands and both floors, is real bilinear: the linearized floors at `(x, ρ, y)` and
`(x, y, ρ)` give `2·(r x)·y = x·(r y) + r·(x y)` and `r·(x y) + (r x)·y = 2·x·(r y)`. -/
theorem realBilinear_of_floors (hd : Demands oneCR mul) (hl : LeftFloor mul)
    (hr : RightFloor mul) : RealBilinear mul := by
  have key : ∀ (r : ℝ) (x y : QR),
      mul (sc r x) y = sc r (mul x y) ∧ mul x (sc r y) = sc r (mul x y) := by
    intro r x y
    have L := lin_left hd hl x (rho r) y
    have R := lin_right hd hr x y (rho r)
    simp only [rho_left hd hl hr, rho_right hd hl hr] at L R
    set P := mul (sc r x) y
    set Q := mul x (sc r y)
    set M := mul x y
    have l1 := congrArg (fun z : QR => z.re.re) L
    have l2 := congrArg (fun z : QR => z.re.im) L
    have l3 := congrArg (fun z : QR => z.im.re) L
    have l4 := congrArg (fun z : QR => z.im.im) L
    have r1 := congrArg (fun z : QR => z.re.re) R
    have r2 := congrArg (fun z : QR => z.re.im) R
    have r3 := congrArg (fun z : QR => z.im.re) R
    have r4 := congrArg (fun z : QR => z.im.im) R
    simp only [re_add, im_add, sc] at l1 l2 l3 l4 r1 r2 r3 r4
    constructor <;> (apply CD.ext <;> apply CD.ext <;> simp only [sc] <;> linarith)
  exact ⟨fun r x y => (key r x y).1, fun r x y => (key r x y).2⟩

/-- **F — THE REAL PRODUCT IS FORCED WITHOUT ASSUMING ITS SCALING.** A product on `QR = CD (CD ℝ)`,
additive in each argument (no real scaling assumed), meeting the demands of
`TheDoublingProductIsForced` (`⟨1, 0⟩` a two-sided unit, the old half multiplying as `CD ℝ`, the new
half the copy, the new unit squaring to the half-turn, crossing the new unit reversing what crosses)
and both pairwise floors, is the doubling product. -/
theorem the_real_product_is_forced (mul : QR → QR → QR) (hd : Demands oneCR mul)
    (hl : LeftFloor mul) (hr : RightFloor mul) : ∀ x y, mul x y = x * y :=
  the_product_is_forced_HR mul hd (realBilinear_of_floors hd hl hr) hl

/-! ## §4 — capstone -/

/-- **F (capstone).** On `QR`, a product additive in each argument meeting the demands and both
floors (i) is real bilinear and (ii) is the doubling product; (iii) the doubling product meets these
hypotheses. -/
theorem the_real_product_is_forced_without_assuming_its_scaling :
    (∀ mul : QR → QR → QR, Demands oneCR mul → LeftFloor mul → RightFloor mul →
      RealBilinear mul ∧ ∀ x y, mul x y = x * y) ∧
    (Demands oneCR (fun x y : QR => x * y) ∧ LeftFloor (fun x y : QR => x * y) ∧
      RightFloor (fun x y : QR => x * y)) :=
  ⟨fun mul hd hl hr => ⟨realBilinear_of_floors hd hl hr, the_real_product_is_forced mul hd hl hr⟩,
    ⟨RET.Convergence.TheDoublingProductIsForced.cd_demands oneCR
      RET.Convergence.TheTurnOfTheForcedQuaternionsIsTheHopfMap.oneCR_mul
      RET.Convergence.TheTurnOfTheForcedQuaternionsIsTheHopfMap.mul_oneCR
      RET.Convergence.TheTurnOfTheForcedQuaternionsIsTheHopfMap.conj_oneCR,
     fun x y => RET.Convergence.TheTurnOfTheForcedQuaternionsIsTheHopfMap.mul_assocR x x y,
     fun x y => RET.Convergence.TheTurnOfTheForcedQuaternionsIsTheHopfMap.mul_assocR y x x⟩⟩

#print axioms lin_left
#print axioms lin_right
#print axioms rho_new
#print axioms rho_left
#print axioms rho_right
#print axioms realBilinear_of_floors
#print axioms the_real_product_is_forced
#print axioms the_real_product_is_forced_without_assuming_its_scaling

end RET.Convergence.TheRealProductIsForcedWithoutAssumingItsScaling
