/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheDilationCharacterIsAPowerByItsDirection — a positive, multiplicative character of the dilations that
  is monotone or antitone on the positive scales is `x ↦ x ^ k`, with `k` the native depth of its value
  at `eNative`; so a reading that a dilation scales by such a character is covariant with
  `R (f (a ·)) = a ^ (−w) · R f`, `w = −k`; no continuity premise is used

## §1 — the character is a power

`DirectedCharacter χ`: positive and multiplicative on the positive scales, and monotone or antitone
there. Along the powers of `eNative` its depth `d ↦ depth (χ (eNative ^ d))` is additive and directed, hence
linear (`TheCircleForcesTheWindingReading.directed_additive_is_linear`), so `χ x = x ^ depth (χ eNative)`
for `x > 0` (`the_directed_character_is_a_power`, with `EIsTheScaleOfUnitDepth.depth_injective` and
`TheBedrockAndTheReturnPresentOneClosure.eNative_rpow_depth`).

## §2 — the covariance's form

If a dilation scales a reading by a directed character, `R (f (a ·)) = χ a · R f`, then
`R (f (a ·)) = a ^ (−w) · R f` with `w = −depth (χ eNative)` (`the_covariance_is_a_power`). The powers are
directed characters (`the_powers_are_directed_characters`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheBedrockAndTheReturnPresentOneClosure

namespace RET.Convergence.TheDilationCharacterIsAPowerByItsDirection

open RET.Convergence.EIsTheScaleOfUnitDepth (depth depth_mul depth_le_iff depth_injective eNative eNative_pos)
open RET.Convergence.TheDepthReadsAReadingAsCoordinateTimesRate (depth_rpow)
open RET.Convergence.TheBedrockAndTheReturnPresentOneClosure (one_lt_eNative eNative_rpow_depth)
open RET.Convergence.TheCircleForcesTheWindingReading (directed_additive_is_linear)

/-- A **directed character** of the dilations. -/
structure DirectedCharacter (χ : ℝ → ℝ) : Prop where
  positive : ∀ x, 0 < x → 0 < χ x
  mul : ∀ x y, 0 < x → 0 < y → χ (x * y) = χ x * χ y
  directed : MonotoneOn χ (Set.Ioi 0) ∨ AntitoneOn χ (Set.Ioi 0)

section
variable {χ : ℝ → ℝ} (hχ : DirectedCharacter χ)
include hχ

theorem depthAlong_add (d d' : ℝ) :
    depth (χ (eNative ^ (d + d'))) = depth (χ (eNative ^ d)) + depth (χ (eNative ^ d')) := by
  have he := eNative_pos
  rw [Real.rpow_add he, hχ.mul _ _ (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos he _),
    depth_mul (hχ.positive _ (Real.rpow_pos_of_pos he _)) (hχ.positive _ (Real.rpow_pos_of_pos he _))]

/-- The character's depth along the powers of `eNative`, as an additive map. -/
noncomputable def depthAlong : ℝ →+ ℝ where
  toFun d := depth (χ (eNative ^ d))
  map_zero' := by
    have h := depthAlong_add hχ 0 0
    simp only [add_zero] at h
    linarith
  map_add' := depthAlong_add hχ

theorem depthAlong_directed : Monotone (depthAlong hχ) ∨ Antitone (depthAlong hχ) := by
  have he := eNative_pos
  have hmono : Monotone (fun d : ℝ => eNative ^ d) :=
    fun a b hab => Real.rpow_le_rpow_of_exponent_le one_lt_eNative.le hab
  rcases hχ.directed with hm | ha
  · refine Or.inl fun a b hab => ?_
    exact (depth_le_iff (hχ.positive _ (Real.rpow_pos_of_pos he _))
      (hχ.positive _ (Real.rpow_pos_of_pos he _))).mpr
      (hm (Real.rpow_pos_of_pos he a) (Real.rpow_pos_of_pos he b) (hmono hab))
  · refine Or.inr fun a b hab => ?_
    exact (depth_le_iff (hχ.positive _ (Real.rpow_pos_of_pos he _))
      (hχ.positive _ (Real.rpow_pos_of_pos he _))).mpr
      (ha (Real.rpow_pos_of_pos he a) (Real.rpow_pos_of_pos he b) (hmono hab))

/-- **F — THE DIRECTED CHARACTER IS A POWER**, with exponent the depth of its value at `eNative`. -/
theorem the_directed_character_is_a_power {x : ℝ} (hx : 0 < x) :
    χ x = x ^ depth (χ eNative) := by
  have hlin := directed_additive_is_linear (depthAlong hχ) (depthAlong_directed hχ) (depth x)
  change depth (χ (eNative ^ depth x)) = depth x * depth (χ (eNative ^ (1 : ℝ))) at hlin
  rw [eNative_rpow_depth hx, Real.rpow_one] at hlin
  apply depth_injective (hχ.positive x hx) (Real.rpow_pos_of_pos hx _)
  rw [hlin, depth_rpow hx, mul_comm]

/-- **F — THE COVARIANCE IS A POWER**: a reading that a dilation scales by a directed character is
covariant with `R (f (a ·)) = a ^ (−w) · R f`, `w = −depth (χ eNative)`. -/
theorem the_covariance_is_a_power {F : Type*} (R : (ℝ → F) → ℝ)
    (hR : ∀ (f : ℝ → F) (a : ℝ), 0 < a → R (fun x => f (a * x)) = χ a * R f)
    (f : ℝ → F) {a : ℝ} (ha : 0 < a) :
    R (fun x => f (a * x)) = a ^ (-(-depth (χ eNative))) * R f := by
  rw [hR f a ha, the_directed_character_is_a_power hχ ha, neg_neg]

end

/-- **F — the powers are directed characters**, so the characterization is inhabited at every exponent. -/
theorem the_powers_are_directed_characters (k : ℝ) : DirectedCharacter (fun x => x ^ k) where
  positive x hx := Real.rpow_pos_of_pos hx k
  mul x y hx hy := Real.mul_rpow hx.le hy.le
  directed := by
    rcases le_total 0 k with hk | hk
    · exact Or.inl fun a ha b hb hab => Real.rpow_le_rpow (le_of_lt ha) hab hk
    · exact Or.inr fun a ha b hb hab => Real.rpow_le_rpow_of_nonpos ha hab hk

#print axioms the_directed_character_is_a_power
#print axioms the_covariance_is_a_power
#print axioms the_powers_are_directed_characters

end RET.Convergence.TheDilationCharacterIsAPowerByItsDirection
