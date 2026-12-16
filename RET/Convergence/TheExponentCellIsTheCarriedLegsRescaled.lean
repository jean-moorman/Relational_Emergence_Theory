/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheExponentCellIsTheCarriedLegsRescaled — at a character `s`, carry the passage's legs split at
  `Re s`; the exponent cell's two ends are the carried legs' radial readings over `2 · systole`; the
  coefficient of the legs' cross-composition on the bridge is `4 · systole²` times the product of the
  ends; the carried legs' self-composition is `−4 · systole²` times the sum of the ends' squares; and
  where the cell closes the ends are `¼` and the carried legs square to `−systole²/2`

## §1 — the split at `Re s`

The real axis of the closure coordinate is read by the scale ruler,
`spiralRead (Re s) = scaleAddress (Re s)` (`BridgeCompositionIsProduct.spiralRead_ofReal`), the ruler on
which the legs split a rung. The carried legs at `s` are `carriedLegs (Re s)`
(`TheGranularCouplingCarriesTheLegsOnTheirPositions`): the forward leg's radial reading
`systole · Re s` at `D`, the return leg's `systole · (1 − Re s)` at `S`.

## §2 — the ends are the legs over `2 · systole`

The cell's forward end is `Re s / 2` and its return end `½ − Re s / 2`
(`TheForcedReadingIsACellOnTheExponentRuler.fwdEnd_eq`, `retEnd_eq`), so
`fwdEnd s = systole · Re s / (2 · systole)` and `retEnd s = systole · (1 − Re s) / (2 · systole)`
(`the_ends_are_the_legs_over_twice_the_systole`).

## §3 — the ends' product and squares

The forward leg composed with the return leg is `carry 0 (4 · systole² · fwdEnd s · retEnd s) 0`, on
the bridge's position (`the_ends_product_is_the_bridge_coefficient`, from
`the_cross_composition_is_at_the_bridge`). The carried legs composed with themselves are the ambient
content `−4 · systole² · (fwdEnd s² + retEnd s²)` (`the_ends_squares_are_the_self_part`, from
`the_self_composition_is_the_sum_of_the_legs`).

## §4 — where the cell closes

The cell closes exactly at `Re s = ½` (`the_cell_closes_iff`); there both ends are `¼` and the carried
legs square to `−systole²/2` (`at_the_closed_cell`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheForcedReadingIsACellOnTheExponentRuler
import RET.Convergence.TheGranularCouplingCarriesTheLegsOnTheirPositions

namespace RET.Convergence.TheExponentCellIsTheCarriedLegsRescaled

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (CD)
open RET.Convergence.TheForcedReadingIsACellOnTheExponentRuler
  (fwdEnd retEnd fwdEnd_eq retEnd_eq CellCloses the_cell_closes_iff)
open RET.Convergence.TheGranularCouplingCarriesTheLegsOnTheirPositions
  (carry carriedLegs forwardAtD returnAtS the_self_composition_is_the_sum_of_the_legs
   the_cross_composition_is_at_the_bridge)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (systole systole_pos scaleAddress)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (spiralRead spiralRead_ofReal)

/-! ## §1 — the split at `Re s` -/

/-- **F (re-exported) — the real axis of the closure coordinate is read by the scale ruler.** -/
theorem the_split_is_on_the_depth_ruler (s : ℂ) :
    spiralRead (s.re : ℂ) = ((scaleAddress s.re : ℝ) : ℂ) :=
  spiralRead_ofReal s.re

/-! ## §2 — the ends are the legs over `2 · systole` -/

/-- **F — THE CELL'S ENDS ARE THE CARRIED LEGS' RADIAL READINGS OVER `2 · systole`.** -/
theorem the_ends_are_the_legs_over_twice_the_systole (s : ℂ) :
    fwdEnd s = systole * s.re / (2 * systole) ∧
    retEnd s = systole * (1 - s.re) / (2 * systole) := by
  have h : systole ≠ 0 := systole_pos.ne'
  rw [fwdEnd_eq, retEnd_eq]
  constructor <;> field_simp <;> ring

/-! ## §3 — the ends' product and squares -/

/-- **F — THE LEGS' CROSS-COMPOSITION ON THE BRIDGE IS `4 · systole²` TIMES THE ENDS' PRODUCT.** -/
theorem the_ends_product_is_the_bridge_coefficient (s : ℂ) :
    forwardAtD s.re * returnAtS s.re = carry 0 (4 * systole ^ 2 * (fwdEnd s * retEnd s)) 0 := by
  rw [the_cross_composition_is_at_the_bridge, fwdEnd_eq, retEnd_eq]
  exact congrArg (fun b => carry 0 b 0) (by ring)

/-- **F — THE CARRIED LEGS' SELF-COMPOSITION IS `−4 · systole²` TIMES THE SUM OF THE ENDS'
SQUARES.** -/
theorem the_ends_squares_are_the_self_part (s : ℂ) :
    carriedLegs s.re * carriedLegs s.re =
      (⟨⟨-(4 * systole ^ 2 * (fwdEnd s ^ 2 + retEnd s ^ 2)), 0⟩, 0⟩ : CD (CD ℝ)) := by
  rw [the_self_composition_is_the_sum_of_the_legs, fwdEnd_eq, retEnd_eq]
  have e : (systole * s.re) ^ 2 + (systole * (1 - s.re)) ^ 2 =
      4 * systole ^ 2 * ((s.re / 2) ^ 2 + (1 / 2 - s.re / 2) ^ 2) := by ring
  rw [e]

/-! ## §4 — where the cell closes -/

/-- **F — where the cell closes, both ends are `¼` and the carried legs square to `−systole²/2`.** -/
theorem at_the_closed_cell (s : ℂ) (hc : CellCloses s) :
    fwdEnd s = 1 / 4 ∧ retEnd s = 1 / 4 ∧
    carriedLegs s.re * carriedLegs s.re = (⟨⟨-(systole ^ 2 / 2), 0⟩, 0⟩ : CD (CD ℝ)) := by
  have hre : s.re = 1 / 2 := ((the_cell_closes_iff s).2.2).mp hc
  have hf : fwdEnd s = 1 / 4 := by rw [fwdEnd_eq, hre]; norm_num
  have hr : retEnd s = 1 / 4 := by rw [retEnd_eq, hre]; norm_num
  refine ⟨hf, hr, ?_⟩
  rw [the_ends_squares_are_the_self_part, hf, hr]
  have e : 4 * systole ^ 2 * ((1 / 4 : ℝ) ^ 2 + (1 / 4) ^ 2) = systole ^ 2 / 2 := by ring
  rw [e]

/-! ## §5 — capstone -/

/-- **F (capstone) — the exponent cell is the carried legs rescaled.**
(i) The real axis of the closure coordinate is read by the scale ruler.
(ii) The cell's ends are the carried legs' radial readings over `2 · systole`.
(iii) The legs' cross-composition on the bridge is `4 · systole²` times the ends' product; their
self-composition is `−4 · systole²` times the sum of the ends' squares.
(iv) Where the cell closes the ends are `¼` and the carried legs square to `−systole²/2`. -/
theorem the_exponent_cell_is_the_carried_legs_rescaled :
    (∀ s : ℂ, spiralRead (s.re : ℂ) = ((scaleAddress s.re : ℝ) : ℂ)) ∧
    (∀ s : ℂ, fwdEnd s = systole * s.re / (2 * systole) ∧
      retEnd s = systole * (1 - s.re) / (2 * systole)) ∧
    (∀ s : ℂ, forwardAtD s.re * returnAtS s.re =
      carry 0 (4 * systole ^ 2 * (fwdEnd s * retEnd s)) 0) ∧
    (∀ s : ℂ, carriedLegs s.re * carriedLegs s.re =
      (⟨⟨-(4 * systole ^ 2 * (fwdEnd s ^ 2 + retEnd s ^ 2)), 0⟩, 0⟩ : CD (CD ℝ))) ∧
    (∀ s : ℂ, CellCloses s → fwdEnd s = 1 / 4 ∧ retEnd s = 1 / 4 ∧
      carriedLegs s.re * carriedLegs s.re = (⟨⟨-(systole ^ 2 / 2), 0⟩, 0⟩ : CD (CD ℝ))) :=
  ⟨the_split_is_on_the_depth_ruler, the_ends_are_the_legs_over_twice_the_systole,
   the_ends_product_is_the_bridge_coefficient, the_ends_squares_are_the_self_part,
   at_the_closed_cell⟩

/-! ## Axiom footprint -/

#print axioms the_split_is_on_the_depth_ruler
#print axioms the_ends_are_the_legs_over_twice_the_systole
#print axioms the_ends_product_is_the_bridge_coefficient
#print axioms the_ends_squares_are_the_self_part
#print axioms at_the_closed_cell
#print axioms the_exponent_cell_is_the_carried_legs_rescaled

end RET.Convergence.TheExponentCellIsTheCarriedLegsRescaled
