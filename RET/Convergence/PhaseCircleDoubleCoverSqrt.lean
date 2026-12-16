/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.PhaseCircleDoubleCoverSqrt:
  the double cover of the phase circle — deck `ℤ/2`, acting on the character by `−1`, with the
  character a square-root branch — from the bare geometry of `ℝ/ℤ`

The **doubling endomorphism** `dbl : x ↦ x + x` of the phase circle `U(1) = ℝ/ℤ`
(`RotationFlowEigenvalue.PhaseCircle`) is, on the character side, the squaring map `z ↦ z²`
(`dbl_character`). It is exactly two-to-one:

* its kernel is the 2-torsion `{0, ½}` (`two_torsion`, `deck_set_eq`), of exactly two elements
  (`deck_card_two`); `½` has order two (`half_add_half`, `half_ne_zero`);
* the deck transformation `deckτ : x ↦ x + ½` is a fixed-point-free involution covering the doubling
  (`deckτ_involutive`, `deckτ_covers`, `deckτ_ne_self`), and each fibre of `dbl` is `{x, deckτ x}`
  (`fibre_two_to_one`);
* the deck acts on the fundamental character by the sign `−1` (`deckτ_character_sign`):
  traversing the base once lifts to a half-loop upstairs and picks up `e^{iπ} = −1`;
* the character is a square-root branch of the doubled character (`character_is_sqrt`), and the two
  branches are the two lifts, exchanged by the deck sign (`sqrt_branches_differ_by_sign`).

The geometric mean is a square-root section (`geometric_mean_is_sqrt_section`), and
`δ_ν = 2/(3√3)` satisfies `δ_ν² = (2/3)·(2/9)` (`delta_nu_is_sqrt_section`, cf.
`HalfIntegerLevelIsBridgeMean.delta_nu_geom_mean`). The metaplectic `Mp(2)` and the Shimura
half-integral-weight apparatus are not imported.

0-sorry / 0-new-axiom; no `native_decide`.
-/

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import RET.Convergence.RotationFlowEigenvalue
import RET.Convergence.ZTwoMultiRoute

set_option linter.unusedVariables false

namespace RET.Convergence.PhaseCircleDoubleCoverSqrt

open AddCircle RET.Convergence.RotationFlowEigenvalue

/-! ## §1 — The doubling map: the order-2 cover (squaring `z ↦ z²` on characters) -/

/-- The **doubling endomorphism** `dbl : x ↦ x + x` (`= 2•x`) of the phase circle — the double cover
of `U(1) = ℝ/ℤ` by itself. -/
noncomputable def dbl (x : PhaseCircle) : PhaseCircle := x + x

/-- **F — doubling the base IS squaring the character.** `fourier 1 (dbl x) = (fourier 1 x)²`:
the double cover `x ↦ x+x` on `ℝ/ℤ` is the squaring map `z ↦ z²` on `U(1)` — the standard model of the
2-fold cover of the circle. -/
theorem dbl_character (x : PhaseCircle) : fourier 1 (dbl x) = (fourier 1 x) ^ 2 := by
  unfold dbl
  rw [fourier_arg_add]; ring

/-! ## §2 — The deck group: the 2-torsion `{0, ½} ≅ ℤ/2` -/

/-- The **order-2 element** `½ : ℝ/ℤ` — the non-trivial 2-torsion point of the circle, the deck
generator of the double cover. -/
noncomputable def half : PhaseCircle := ((1 / 2 : ℝ) : PhaseCircle)

/-- The **deck transformation** `deckτ : x ↦ x + ½` — the non-trivial deck transformation of the
double cover (it permutes the two sheets). -/
noncomputable def deckτ (x : PhaseCircle) : PhaseCircle := x + half

/-- **F — `½` has order 2** (`½ + ½ = 1 ≡ 0`). -/
theorem half_add_half : half + half = 0 := by
  unfold half
  rw [← AddCircle.coe_add]; norm_num

/-- **F — `½ ≠ 0`** (it is a *non-trivial* 2-torsion point: `½ ∉ ℤ`). -/
theorem half_ne_zero : half ≠ 0 := by
  unfold half
  rw [Ne, AddCircle.coe_eq_zero_iff]
  rintro ⟨n, hn⟩
  have h2 : (n : ℝ) = 1 / 2 := by simpa using hn
  have h3 : (2 * n : ℤ) = 1 := by
    have : ((2 * n : ℤ) : ℝ) = 1 := by push_cast; linarith
    exact_mod_cast this
  omega

/-- **F — `deckτ` is an involution**: `deckτ (deckτ x) = x` (the deck `ℤ/2`). -/
theorem deckτ_involutive (x : PhaseCircle) : deckτ (deckτ x) = x := by
  unfold deckτ
  rw [add_assoc, half_add_half, add_zero]

/-- **F — `deckτ` is a deck transformation**: it covers `dbl` (`dbl (deckτ x) = dbl x`), i.e. it
maps each fibre of the double cover to itself. -/
theorem deckτ_covers (x : PhaseCircle) : dbl (deckτ x) = dbl x := by
  unfold dbl deckτ
  rw [(by abel : (x + half) + (x + half) = (x + x) + (half + half)), half_add_half, add_zero]

/-- **F — `deckτ` is fixed-point-free** (`deckτ x ≠ x`): the two sheets are genuinely distinct, so
the cover is non-trivial. -/
theorem deckτ_ne_self (x : PhaseCircle) : deckτ x ≠ x := by
  unfold deckτ
  intro h
  have h2 : x + half = x + 0 := by rw [add_zero]; exact h
  exact half_ne_zero (add_left_cancel h2)

/-- Helper: `↑t = ½` iff `t = ½ + n` for some integer `n`. -/
theorem coe_eq_half_iff (t : ℝ) : ((t : ℝ) : PhaseCircle) = half ↔ ∃ n : ℤ, t = 1 / 2 + n := by
  unfold half
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by simp only [zsmul_eq_mul, mul_one] at hn; linarith⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by simp only [zsmul_eq_mul, mul_one]; linarith⟩

/-- **F — the 2-torsion of the circle is exactly `{0, ½}`**: `z + z = 0 ↔ z = 0 ∨ z = ½`. This is
the kernel of the doubling map — the deck group of the double cover, an order-2 group. -/
theorem two_torsion (z : PhaseCircle) : z + z = 0 ↔ z = 0 ∨ z = half := by
  induction z using QuotientAddGroup.induction_on with
  | _ t =>
    rw [← AddCircle.coe_add, AddCircle.coe_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      simp only [zsmul_eq_mul, mul_one] at hn
      have hnr : (n : ℝ) = t + t := hn
      rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · left
        rw [AddCircle.coe_eq_zero_iff]
        have hkr : (n : ℝ) = k + k := by exact_mod_cast hk
        exact ⟨k, by simp only [zsmul_eq_mul, mul_one]; linarith⟩
      · right
        rw [coe_eq_half_iff]
        have hkr : (n : ℝ) = 2 * k + 1 := by exact_mod_cast hk
        exact ⟨k, by linarith⟩
    · rintro (h | h)
      · rw [AddCircle.coe_eq_zero_iff] at h
        obtain ⟨n, hn⟩ := h
        simp only [zsmul_eq_mul, mul_one] at hn
        exact ⟨2 * n, by simp only [zsmul_eq_mul, mul_one]; push_cast; linarith⟩
      · rw [coe_eq_half_iff] at h
        obtain ⟨n, hn⟩ := h
        exact ⟨2 * n + 1, by simp only [zsmul_eq_mul, mul_one]; push_cast; linarith⟩

/-- **F — the double cover is exactly two-to-one**: `dbl x = dbl y ↔ y = x ∨ y = deckτ x`. Each
fibre is the pair `{x, deckτ x}` — the structural signature of a 2-fold cover. -/
theorem fibre_two_to_one (x y : PhaseCircle) :
    dbl x = dbl y ↔ y = x ∨ y = deckτ x := by
  have e1 : dbl x = dbl y ↔ (y - x) + (y - x) = 0 := by
    unfold dbl
    constructor
    · intro h
      rw [(by abel : (y - x) + (y - x) = (y + y) - (x + x)), ← h, sub_self]
    · intro h
      have h2 : (y + y) - (x + x) = 0 := by
        rw [← (by abel : (y - x) + (y - x) = (y + y) - (x + x))]; exact h
      exact (sub_eq_zero.mp h2).symm
  rw [e1, two_torsion]
  constructor
  · rintro (h | h)
    · left; exact sub_eq_zero.mp h
    · right; unfold deckτ; rw [sub_eq_iff_eq_add] at h; rw [h]; abel
  · rintro (rfl | rfl)
    · left; exact sub_self _
    · right; unfold deckτ; abel

/-- **F — the deck group is exactly the 2-torsion `{0, ½}`** (as a subset of the circle). -/
theorem deck_set_eq : {z : PhaseCircle | z + z = 0} = {0, half} := by
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact two_torsion z

/-- **F — the deck group has exactly two elements** (`ℤ/2`): the order-2 kernel of the doubling
map is the two distinct 2-torsion points `{0, ½}`, closed under `+` by `half_add_half` — the binary. -/
theorem deck_card_two : ({z : PhaseCircle | z + z = 0}).ncard = 2 := by
  rw [deck_set_eq]
  exact Set.ncard_pair (Ne.symm half_ne_zero)

/-! ## §3 — The deck `ℤ/2` acts by the sign `−1` -/

/-- **F — the deck transformation acts on the fundamental character by the sign `−1`:**
`fourier 1 (deckτ x) = − fourier 1 x`. Traversing the base once lifts to the half-loop upstairs and
picks up `e^{iπ} = −1`. -/
theorem deckτ_character_sign (x : PhaseCircle) : fourier 1 (deckτ x) = - fourier 1 x := by
  have hhalf : fourier 1 half = -1 := by
    unfold half
    rw [fourier_coe_one,
        show (2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) * ((1 / 2 : ℝ) : ℂ)) = Real.pi * Complex.I by
          push_cast; ring]
    exact Complex.exp_pi_mul_I
  unfold deckτ
  rw [fourier_arg_add, hhalf]; ring

/-! ## §4 — The section is the √ -/

/-- **F — the character is a square root of the doubled character**: `(fourier 1 x)² = fourier 1 (dbl x)`.
A lift along the double cover is a √-branch of the downstairs value. -/
theorem character_is_sqrt (x : PhaseCircle) : (fourier 1 x) ^ 2 = fourier 1 (dbl x) :=
  (dbl_character x).symm

/-- **F — the two √-branches are the two lifts, exchanged by the deck sign.** The two lifts `x` and
`deckτ x` give characters that square to the same downstairs value and differ by `−1`. -/
theorem sqrt_branches_differ_by_sign (x : PhaseCircle) :
    fourier 1 (deckτ x) = - fourier 1 x ∧
    (fourier 1 (deckτ x)) ^ 2 = (fourier 1 x) ^ 2 := by
  refine ⟨deckτ_character_sign x, ?_⟩
  rw [deckτ_character_sign]; ring

/-! ## §5 — The geometric-mean √ tie + the convergent universal ℤ/2 -/

/-- **F — the geometric mean is a √-section**: `(√(a·b))² = a·b` for `a,b ≥ 0`. The geometric mean
is the square-root branch — the section of the squaring (double-cover) map. -/
theorem geometric_mean_is_sqrt_section (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt (a * b)) ^ 2 = a * b :=
  Real.sq_sqrt (mul_nonneg ha hb)

/-- **F — `δ_ν = 2/(3√3)` squares to `(2/3)·(2/9)`**, the geometric mean of its integer neighbours
(cf. `HalfIntegerLevelIsBridgeMean.delta_nu_geom_mean`). -/
theorem delta_nu_is_sqrt_section : (2 / (3 * Real.sqrt 3)) ^ 2 = (2 / 3) * (2 / 9) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp; nlinarith [h3]

/-- **F — `ZMod 2` has two elements, and every route of `ZTwoMultiRoute` has a carrier of two
elements.** The deck's own cardinality is `deck_card_two`. -/
theorem deck_joins_universal_z2 :
    Fintype.card (ZMod 2) = 2 ∧
    (∀ r : ZTwoMultiRoute.ZTwoRoute,
      @Fintype.card (ZTwoMultiRoute.routeCarrier r) (ZTwoMultiRoute.routeFintype r) = 2) :=
  ⟨by decide, ZTwoMultiRoute.every_route_card_two⟩

#print axioms dbl_character
#print axioms two_torsion
#print axioms fibre_two_to_one
#print axioms deckτ_character_sign
#print axioms sqrt_branches_differ_by_sign
#print axioms deck_joins_universal_z2

end RET.Convergence.PhaseCircleDoubleCoverSqrt
