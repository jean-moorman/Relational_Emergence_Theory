/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheHalfReturnIsTheSquareRootOfTheFullReturn — at the fundamental scale of self-relation, the half-return is the
  square root of the full return, and the square root halves the radial reach exactly: the weld is half the
  rung, `φ` is the square root of `φ²`, and the two registers' quanta multiply to the phase circle

## The fundamental halving

The scale at depth `d` is `scaleAddress d = e^{systole · d}`. Its square root sits at half the depth:
`scaleAddress (d/2)² = scaleAddress d` (`the_square_root_halves_the_depth`). At the rung's end the full return
reads `φ²` and at its weld, depth `½`, the half-return reads `φ` (`the_weld_reads_the_half_return`,
`the_full_return_reads_the_rung`): the half-return's multiplier is the square root of the full return's, at half
its radial reach (`the_half_return_is_the_square_root_of_the_full_return`). The orientation of the half-return is
`det Mφ = −1`, whose square root `i` mediates it on the phase circle
(`MutualForcingNoSelfMediation.radial_mediator_in_phase`).

## The two quanta

The radial quantum (the rung, `systole = 2 log φ`) and the isometric quantum (the deck's `pitch = π / log φ`)
multiply to the phase circle: `pitch · systole = 2π` (`the_two_quanta_close_the_phase_circle`). Depth and height
are measured on one scale, `φ`'s.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.MutualForcingNoSelfMediation
import RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct

open Real

set_option linter.unusedVariables false

namespace RET.Convergence.TheHalfReturnIsTheSquareRootOfTheFullReturn

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (scaleAddress phi)

/-- **F — the square root halves the depth.** -/
theorem the_square_root_halves_the_depth (d : ℝ) : scaleAddress (d / 2) ^ 2 = scaleAddress d := by
  unfold scaleAddress
  rw [sq, ← Real.exp_add]; ring_nf

/-- **F — the weld reads the half-return**: depth `½` reads `φ`. -/
theorem the_weld_reads_the_half_return : scaleAddress (1 / 2) = phi :=
  RET.Convergence.MutualForcingNoSelfMediation.isometric_pair_values.2

/-- **F — the rung's end reads the full return**: depth `1` reads `φ²`. -/
theorem the_full_return_reads_the_rung : scaleAddress 1 = phi ^ 2 := by
  rw [← the_weld_reads_the_half_return, the_square_root_halves_the_depth]

theorem phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5]

/-- **F — THE HALF-RETURN IS THE SQUARE ROOT OF THE FULL RETURN.** The full return reads `φ²` at the rung's
end, the half-return its square root `φ` at the weld, half the radial reach; `φ² = φ + 1`. -/
theorem the_half_return_is_the_square_root_of_the_full_return :
    scaleAddress 1 = phi ^ 2 ∧ scaleAddress (1 / 2) = phi ∧ scaleAddress (1 / 2) ^ 2 = scaleAddress 1 ∧
      phi ^ 2 = phi + 1 :=
  ⟨the_full_return_reads_the_rung, the_weld_reads_the_half_return,
    by rw [show (1 : ℝ) / 2 = 1 / 2 from rfl, the_square_root_halves_the_depth], phi_sq⟩

/-- **F — the two quanta close the phase circle.** -/
theorem the_two_quanta_close_the_phase_circle :
    RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.pitch
      * RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.systole
      = 2 * Real.pi :=
  RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.pitch_weld

#print axioms the_half_return_is_the_square_root_of_the_full_return
#print axioms the_two_quanta_close_the_phase_circle

end RET.Convergence.TheHalfReturnIsTheSquareRootOfTheFullReturn
