/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.ReturnLegConfinement — a gate that fires can only fire on the return leg

A deck coordinate `D` runs `0 → 1` between closures, with the mirror (holonomy `−1`) at the
half-integer: the leg `[0, ½)` DEPARTS from closure and the leg `[½, 1)` RETURNS to it. A
modulation of real part `r` shifts `D` by the principal width `w = arccos r / (2π)`.

The result of this module is that **firing is confined to the return leg, unconditionally**:

  > if a gate fires (`D + w ≥ 1`) then `D ≥ ½`.

It needs no hypothesis about the modulation at all — not membership in `2T`, not finite
order, nothing. The whole content is that `arccos` lands in `[0, π]`, so `w ≤ ½` for *any*
composite whatsoever; a shift of at most half a rung cannot carry a departing state to
closure. The departing leg is uncontrollable: no composite, coherent or not, can fire a unit
that has not already returned past the mirror.

## What is proved (0-sorry, no `native_decide`)

  * `width_le_half` — `arccos r / (2π) ≤ ½` for every real `r`;
  * `fires_forces_return_leg` — the confinement, in full generality;
  * `fires_forces_return_leg_2T` — the same, instantiated at the 24 units;
  * `principal_width_eq_inv_order` — for every NON-identity unit the principal width is
    exactly `1/order`, so the two readings of the width agree everywhere they both apply.
    (The identity has principal width `0`: it fires nothing, as it should.)
-/

import RET.Neuro.TwoTGateWidths
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

namespace RET.Neuro.ReturnLegConfinement

open RET.Neuro.BinaryTetrahedralUnits RET.Neuro.TwoTGateWidths
open Real

/-- The principal gate width of a modulation with real part `r`. -/
noncomputable def width (r : ℝ) : ℝ := Real.arccos r / (2 * π)

/-! ## §1 — every gate is at most half a rung wide -/

/-- **REAL — the width never exceeds `½`.** `arccos` takes values in `[0, π]`, so
`arccos r / (2π) ≤ π / (2π) = ½`. True for every real `r`: no hypothesis on the modulation. -/
theorem width_le_half (r : ℝ) : width r ≤ 1 / 2 := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  rw [width, div_le_iff₀ hpi]
  have := Real.arccos_le_pi r
  linarith

theorem width_nonneg (r : ℝ) : 0 ≤ width r := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  exact div_nonneg (Real.arccos_nonneg r) hpi.le

/-! ## §2 — the confinement -/

/-- **REAL — a gate that fires forces its target onto the RETURN leg.** If the shift carries
`D` to closure (`D + width r ≥ 1`) then `D ≥ ½`. Unconditional in `r`: the departing leg
`[0, ½)` cannot be fired by any composite at all, coherent or otherwise. The unit is
committed once it has left closure, and only a return already underway can be completed. -/
theorem fires_forces_return_leg (r D : ℝ) (h : 1 ≤ D + width r) : 1 / 2 ≤ D := by
  have := width_le_half r
  linarith

/-- **REAL — the same, at the 24 units.** -/
theorem fires_forces_return_leg_2T (q : HQ) (_hq : q ∈ units) (D : ℝ)
    (h : 1 ≤ D + width (reR q)) : 1 / 2 ≤ D :=
  fires_forces_return_leg (reR q) D h

/-! ## §3 — the principal width is `1/n` for every non-identity unit -/

private theorem order_ge_two {q : HQ} (hq : q ∈ units) (h1 : order q ≠ 1) : 2 ≤ order q := by
  have h := order_mem q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

/-- **REAL — for a non-identity unit the principal width is exactly `1/order`.** So the
cyclic reading (`n` applications close) and the principal reading (`arccos`) give the same
width wherever both apply, and the five widths are `1/2, 1/3, 1/4, 1/6` together with the
identity's `0`. -/
theorem principal_width_eq_inv_order (q : HQ) (hq : q ∈ units) (h1 : order q ≠ 1) :
    width (reR q) = 1 / (order q : ℝ) := by
  have h2 : 2 ≤ order q := order_ge_two hq h1
  have hn : (2 : ℝ) ≤ (order q : ℝ) := by exact_mod_cast h2
  have hnpos : (0 : ℝ) < (order q : ℝ) := by linarith
  have hcos := gate_width_cos q hq
  have hlo : 0 ≤ 2 * π * (1 / (order q : ℝ)) := by positivity
  have hhi : 2 * π * (1 / (order q : ℝ)) ≤ π := by
    rw [mul_one_div, div_le_iff₀ hnpos]
    nlinarith [Real.pi_pos]
  have : Real.arccos (reR q) = 2 * π * (1 / (order q : ℝ)) := by
    rw [← hcos, Real.arccos_cos hlo hhi]
  rw [width, this]
  field_simp

/-! ## §4 — capstone -/

/-- **REAL (assembled) — control is confined to the return leg.** Every gate is at most half
a rung wide (`arccos` lands in `[0,π]`), so any gate that fires forces `D ≥ ½`; the departing
leg admits no control at all. At the 24 units the principal width of a non-identity element
is exactly `1/order`. -/
theorem return_leg_confinement :
    (∀ r : ℝ, 0 ≤ width r ∧ width r ≤ 1 / 2) ∧
    (∀ r D : ℝ, 1 ≤ D + width r → 1 / 2 ≤ D) ∧
    (∀ q ∈ units, order q ≠ 1 → width (reR q) = 1 / (order q : ℝ)) :=
  ⟨fun r => ⟨width_nonneg r, width_le_half r⟩,
   fires_forces_return_leg,
   fun q hq h1 => principal_width_eq_inv_order q hq h1⟩

#print axioms width_le_half
#print axioms fires_forces_return_leg
#print axioms principal_width_eq_inv_order
#print axioms return_leg_confinement

end RET.Neuro.ReturnLegConfinement
