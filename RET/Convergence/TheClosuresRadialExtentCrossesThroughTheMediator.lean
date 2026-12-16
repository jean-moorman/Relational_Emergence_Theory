/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheClosuresRadialExtentCrossesThroughTheMediator — the mediator `i` carries a radial coordinate to a
  pure winding whose angle is the radial reading's depth; and the radial reading of a scale's depth,
  `F x := scaleAddress (depth x)`, is `x ^ rungDepth`: it multiplies depth by `rungDepth`, carries
  `eNative` to `φ²` as the only power map that does, iterates to `x ^ rungDepth ^ n`, and its rate
  `systole` is not an integer, so on the spiral it does not preserve the deck

## §1 — the crossing

The radial pair's mediator is the quarter-turn `i = e^{iπ/2}`, whose square is the half-turn
(`MutualForcingNoSelfMediation.radial_mediator_is_quarter_turn`, `quarter_sq_is_half_turn`). On the
spiral reading, the radial coordinate `s` reads `scaleAddress s`
(`BridgeCompositionIsProduct.spiralRead_ofReal`), and its image `i · s` reads the pure winding
`exp (i · depth (scaleAddress s))`, of modulus one (`the_mediator_carries_the_radial_depth_to_a_winding`):
the angle of the winding is the radial reading's depth (`TheDepthReadsAReadingAsCoordinateTimesRate`
with `TheHalvingTowersReadTheHalfTurnAndTheRung.rungDepth_eq_systole`).

## §2 — the radial reading of a depth

`F x := scaleAddress (depth x)`. For `x > 0`, `F x = x ^ rungDepth` (`F_eq_rpow`), from
`the_depth_of_the_radial_ruler`, `depth_rpow` and `EIsTheScaleOfUnitDepth.depth_injective`; so
`depth (F x) = rungDepth · depth x` (`depth_F`). `F eNative = φ²` (`F_eNative`), and a real power
carrying `eNative` to `φ²` has exponent `rungDepth` (`the_power_carrying_e_to_the_rung`). For `x > 0`,
`F^[n] x = x ^ rungDepth ^ n` (`F_iterate`).

## §3 — the rate is not an integer

`0 < rungDepth < 1` (`TheHalvingTowersAreProductsAndPinTheDigits.rungDepth_digits`), so `systole` is
not an integer (`systole_not_int`), and multiplying the closure coordinate by `systole` carries the deck
generator `pitch · i` off the deck lattice (`scaling_by_the_rate_leaves_the_deck`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheDepthReadsAReadingAsCoordinateTimesRate
import RET.Convergence.TheHalvingTowersAreProductsAndPinTheDigits
import RET.Convergence.MutualForcingNoSelfMediation

namespace RET.Convergence.TheClosuresRadialExtentCrossesThroughTheMediator

open RET.Convergence.EIsTheScaleOfUnitDepth (depth depth_injective depth_eNative eNative eNative_pos)
open RET.Convergence.TheDepthReadsAReadingAsCoordinateTimesRate
  (the_depth_of_the_radial_ruler depth_rpow)
open RET.Convergence.TheHalvingTowersReadTheHalfTurnAndTheRung
  (rungDepth rungDepth_pos rungDepth_eq_systole)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole scaleAddress scaleAddress_pos)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (spiralRead spiralRead_ofReal spiralRead_imag_norm spiralRead_eq_one_iff pitch pitch_pos)

/-! ## §1 — the crossing -/

/-- **F (re-exported) — the radial pair's mediator is the quarter-turn, whose square is the
half-turn.** -/
theorem the_mediator_is_the_quarter_turn :
    Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I ∧
    Complex.I ^ 2 = Complex.exp ((Real.pi : ℝ) * Complex.I) :=
  ⟨RET.Convergence.MutualForcingNoSelfMediation.radial_mediator_is_quarter_turn,
   RET.Convergence.MutualForcingNoSelfMediation.quarter_sq_is_half_turn⟩

/-- **F — THE MEDIATOR CARRIES THE RADIAL DEPTH TO A WINDING.** The radial coordinate `s` reads
`scaleAddress s`; its image `i · s` reads the pure winding whose angle is that reading's depth. -/
theorem the_mediator_carries_the_radial_depth_to_a_winding (s : ℝ) :
    spiralRead (s : ℂ) = ((scaleAddress s : ℝ) : ℂ) ∧
    spiralRead (Complex.I * s) = Complex.exp (Complex.I * ((depth (scaleAddress s) : ℝ) : ℂ)) ∧
    ‖spiralRead (Complex.I * s)‖ = 1 := by
  refine ⟨spiralRead_ofReal s, ?_, ?_⟩
  · rw [the_depth_of_the_radial_ruler, rungDepth_eq_systole]
    unfold spiralRead
    congr 1
    push_cast
    ring
  · rw [mul_comm]
    exact spiralRead_imag_norm s

/-! ## §2 — the radial reading of a depth -/

/-- The **radial reading of a scale's depth**: its depth read as a coordinate on the radial ruler. -/
noncomputable def F (x : ℝ) : ℝ := scaleAddress (depth x)

/-- **F — `F x = x ^ rungDepth`.** -/
theorem F_eq_rpow {x : ℝ} (hx : 0 < x) : F x = x ^ rungDepth := by
  apply depth_injective (scaleAddress_pos _) (Real.rpow_pos_of_pos hx _)
  rw [the_depth_of_the_radial_ruler, depth_rpow hx, mul_comm]

/-- **F — `F` multiplies depth by `rungDepth`.** -/
theorem depth_F {x : ℝ} (hx : 0 < x) : depth (F x) = rungDepth * depth x := by
  unfold F
  rw [the_depth_of_the_radial_ruler, mul_comm]

theorem F_pos {x : ℝ} (hx : 0 < x) : 0 < F x := scaleAddress_pos _

/-- **F — `F` carries `eNative` to `φ²`.** -/
theorem F_eNative : F eNative = phi ^ 2 := by
  unfold F
  rw [depth_eNative]
  exact RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection.scaleAddress_one

/-- **F — THE POWER CARRYING `eNative` TO `φ²` IS `rungDepth`.** -/
theorem the_power_carrying_e_to_the_rung (k : ℝ) (h : eNative ^ k = phi ^ 2) : k = rungDepth := by
  have hd := congrArg depth h
  rw [depth_rpow eNative_pos, depth_eNative, mul_one,
    RET.Convergence.EIsTheScaleOfUnitDepth.depth_phi_sq_is_the_rung_depth.1] at hd
  exact hd

/-- **F — `F` iterates to the powers of `rungDepth`.** -/
theorem F_iterate {x : ℝ} (hx : 0 < x) (n : ℕ) : F^[n] x = x ^ (rungDepth ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, F_eq_rpow (Real.rpow_pos_of_pos hx _),
        ← Real.rpow_mul hx.le, pow_succ]

/-! ## §3 — the rate is not an integer -/

/-- **F — the rate is strictly between `0` and `1`.** -/
theorem systole_mem : 0 < systole ∧ systole < 1 := by
  rw [← rungDepth_eq_systole]
  obtain ⟨h1, h2⟩ := RET.Convergence.TheHalvingTowersAreProductsAndPinTheDigits.rungDepth_digits
  constructor <;> linarith

/-- **F — so the rate is not an integer.** -/
theorem systole_not_int : ¬ ∃ n : ℤ, systole = n := by
  rintro ⟨n, hn⟩
  obtain ⟨h0, h1⟩ := systole_mem
  rw [hn] at h0 h1
  have : (0 : ℤ) < n := by exact_mod_cast h0
  have : n < (1 : ℤ) := by exact_mod_cast h1
  omega

/-- **F — scaling the closure coordinate by the rate carries the deck generator off the deck.** -/
theorem scaling_by_the_rate_leaves_the_deck :
    ¬ ∃ n : ℤ, (systole : ℂ) * ((pitch : ℂ) * Complex.I) = (n : ℂ) * ((pitch : ℂ) * Complex.I) := by
  rintro ⟨n, hn⟩
  have hne : ((pitch : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast pitch_pos.ne') Complex.I_ne_zero
  have h := mul_right_cancel₀ hne hn
  exact systole_not_int ⟨n, by exact_mod_cast h⟩

/-! ## §4 — capstone -/

/-- **F (capstone) — the closure's radial extent crosses through the mediator.**
(i) The radial pair's mediator is the quarter-turn, whose square is the half-turn; the radial
coordinate `s` reads `scaleAddress s`, and its image under the mediator reads the pure winding whose
angle is that reading's depth.
(ii) The radial reading of a scale's depth is `x ^ rungDepth`; it multiplies depth by `rungDepth`;
it carries `eNative` to `φ²`, and a power doing so has exponent `rungDepth`; it iterates to the powers
of `rungDepth`.
(iii) The rate is strictly between `0` and `1`, so not an integer, and scaling by it carries the deck
generator off the deck. -/
theorem the_closures_radial_extent_crosses_through_the_mediator :
    (Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I ∧
      Complex.I ^ 2 = Complex.exp ((Real.pi : ℝ) * Complex.I)) ∧
    (∀ s : ℝ, spiralRead (s : ℂ) = ((scaleAddress s : ℝ) : ℂ) ∧
      spiralRead (Complex.I * s) = Complex.exp (Complex.I * ((depth (scaleAddress s) : ℝ) : ℂ)) ∧
      ‖spiralRead (Complex.I * s)‖ = 1) ∧
    (∀ x : ℝ, 0 < x → F x = x ^ rungDepth ∧ depth (F x) = rungDepth * depth x) ∧
    F eNative = phi ^ 2 ∧
    (∀ k : ℝ, eNative ^ k = phi ^ 2 → k = rungDepth) ∧
    (∀ x : ℝ, 0 < x → ∀ n : ℕ, F^[n] x = x ^ (rungDepth ^ n)) ∧
    (¬ ∃ n : ℤ, systole = n) ∧
    (¬ ∃ n : ℤ, (systole : ℂ) * ((pitch : ℂ) * Complex.I) = (n : ℂ) * ((pitch : ℂ) * Complex.I)) :=
  ⟨the_mediator_is_the_quarter_turn, the_mediator_carries_the_radial_depth_to_a_winding,
   fun _ hx => ⟨F_eq_rpow hx, depth_F hx⟩, F_eNative, the_power_carrying_e_to_the_rung,
   fun _ hx n => F_iterate hx n, systole_not_int, scaling_by_the_rate_leaves_the_deck⟩

/-! ## Axiom footprint -/

#print axioms the_mediator_carries_the_radial_depth_to_a_winding
#print axioms F_eq_rpow
#print axioms depth_F
#print axioms F_eNative
#print axioms the_power_carrying_e_to_the_rung
#print axioms F_iterate
#print axioms systole_not_int
#print axioms scaling_by_the_rate_leaves_the_deck
#print axioms the_closures_radial_extent_crosses_through_the_mediator

end RET.Convergence.TheClosuresRadialExtentCrossesThroughTheMediator
