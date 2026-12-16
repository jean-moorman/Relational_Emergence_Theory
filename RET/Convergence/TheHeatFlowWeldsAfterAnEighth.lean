/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheHeatFlowWeldsAfterAnEighth — for `t ≥ 0` every zero of `heatFamily t` lies in
  `|Im z| ≤ √(max (¼ − 2t) 0)`; for `t ≥ 1/8` every zero of `heatFamily t` is real

## §1 — the `t = 0` member

A zero `z` of `heatFamily 0` is a node of the total at `s = ½ + i z` (`heatFamily_zero_node_iff`):
`s ≠ 0, 1` and `completedRiemannZeta s = 0` (`spectralPoleReading_eq_completedRiemannZeta`). Off `0`,
`riemannZeta s = completedRiemannZeta s / Gammaℝ s`, so `riemannZeta s = 0`; Mathlib's
`riemannZeta_ne_zero_of_one_le_re` excludes `Re s > 1`, and with `completedRiemannZeta_one_sub` it
excludes `Re s < 0`, so `0 ≤ Re s ≤ 1` (`re_mem_of_completed_zero`). Since `Re s = ½ − Im z`:

  > every zero of `heatFamily 0` lies in `|Im z| ≤ ½` (`heatFamily_zero_zeros_in_the_strip`).

## §2 — the strip at time `t`

`heatFamily t` is the cosine transform of `e^{t v²} · endsClearedKernel v`; the kernel is continuous,
even, nonzero (`endsClearedKernel_ne_zero`) and has the decay `kernel_decay`. So
`the_heat_flow_shrinks_the_strip` at `Δ = ½` gives, for `t ≥ 0`,

  > every zero of `heatFamily t` lies in `|Im z| ≤ √(max (¼ − 2t) 0)` (`heatFamily_zeros_in_the_strip`),

and for `t ≥ 1/8`, where `max (¼ − 2t) 0 = 0`, every zero is real
(`heatFamily_zeros_real_after_an_eighth`). The capstone `the_heat_flow_welds_after_an_eighth` is the
conjunction. Nothing here concerns `0 < t < 1/8` beyond the bound `√(¼ − 2t)`.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheHeatFlowIsTheIteratedBridge
import Mathlib

namespace RET.Convergence.TheHeatFlowWeldsAfterAnEighth

open Complex
open RET.Convergence.TheHeatFamilyOfTheTotal (heatFamily heatFamily_zero_node_iff kernel_decay
  decayConst endsClearedKernel_continuous)
open RET.Convergence.TheEndsClearedWeldKernel (endsClearedKernel endsClearedKernel_even)
open RET.Convergence.TheQuarterTurnReadsTheWeldAsTheReal (quarterTurn)
open RET.Convergence.TheSpectralPoleReadingIsUnique (spectralPoleReading_eq_completedRiemannZeta)
open RET.Convergence.TheHeatFamilyIsAProduct (cosTransform endsClearedKernel_ne_zero)
open RET.Convergence.TheHeatFlowIsTheIteratedBridge (the_heat_flow_shrinks_the_strip)

/-- A zero of the completed zeta off `0, 1` has real part in `[0, 1]`. -/
theorem re_mem_of_completed_zero {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (h : completedRiemannZeta s = 0) : 0 ≤ s.re ∧ s.re ≤ 1 := by
  have hz : ∀ w : ℂ, w ≠ 0 → completedRiemannZeta w = 0 → riemannZeta w = 0 := fun w hw hc => by
    rw [riemannZeta_def_of_ne_zero hw, hc, zero_div]
  constructor
  · by_contra hneg
    push Not at hneg
    have h1 : completedRiemannZeta (1 - s) = 0 := by rw [completedRiemannZeta_one_sub, h]
    have hne : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    exact riemannZeta_ne_zero_of_one_le_re (by simp; linarith) (hz _ hne h1)
  · by_contra hgt
    push Not at hgt
    exact riemannZeta_ne_zero_of_one_le_re hgt.le (hz _ hs0 h)

/-- **The zeros of the `t = 0` member lie in `|Im z| ≤ ½`.** -/
theorem heatFamily_zero_zeros_in_the_strip (z : ℂ) (hz : heatFamily 0 z = 0) : |z.im| ≤ 1 / 2 := by
  obtain ⟨hs0, hs1, hspec⟩ := (heatFamily_zero_node_iff z).mp hz
  rw [spectralPoleReading_eq_completedRiemannZeta hs0 hs1] at hspec
  have hre := re_mem_of_completed_zero hs0 hs1 hspec
  have : (quarterTurn z).re = 1 / 2 - z.im := by simp [quarterTurn]; ring
  rw [this] at hre
  rw [abs_le]; constructor <;> linarith [hre.1, hre.2]

/-- `kernel_decay` in the shape `C · exp(a v² + b|v| − e^{2|v|}/4)` with `a = b = 0`. -/
theorem kernel_decay' (v : ℝ) :
    |endsClearedKernel v| ≤
      decayConst * Real.exp (0 * v ^ 2 + 0 * |v| - Real.exp (2 * |v|) / 4) := by
  simpa using kernel_decay v

/-- **For `t ≥ 0`, the zeros of `heatFamily t` lie in `|Im z| ≤ √(max (¼ − 2t) 0)`.** -/
theorem heatFamily_zeros_in_the_strip {t : ℝ} (ht : 0 ≤ t) (z : ℂ) (hz : heatFamily t z = 0) :
    |z.im| ≤ Real.sqrt (max (1 / 4 - 2 * t) 0) := by
  have h0 : ∀ w : ℂ, cosTransform endsClearedKernel w = 0 → |w.im| ≤ 1 / 2 := fun w hw =>
    heatFamily_zero_zeros_in_the_strip w (by simpa [heatFamily, cosTransform] using hw)
  have h := the_heat_flow_shrinks_the_strip endsClearedKernel_continuous endsClearedKernel_even
    kernel_decay' endsClearedKernel_ne_zero (by norm_num : (0 : ℝ) ≤ 1 / 2) ht h0 z hz
  norm_num at h ⊢
  exact h

/-- **For `t ≥ 1/8`, every zero of `heatFamily t` is real.** -/
theorem heatFamily_zeros_real_after_an_eighth {t : ℝ} (ht : 1 / 8 ≤ t) (z : ℂ)
    (hz : heatFamily t z = 0) : z.im = 0 := by
  have h := heatFamily_zeros_in_the_strip (by linarith) z hz
  rw [max_eq_right (by linarith), Real.sqrt_zero] at h
  exact abs_nonpos_iff.mp h

/-- **Capstone — the heat flow welds after an eighth.** For `t ≥ 0` every zero of `heatFamily t` lies
in `|Im z| ≤ √(max (¼ − 2t) 0)`, and for `t ≥ 1/8` every zero is real. -/
theorem the_heat_flow_welds_after_an_eighth :
    (∀ t : ℝ, 0 ≤ t → ∀ z : ℂ, heatFamily t z = 0 → |z.im| ≤ Real.sqrt (max (1 / 4 - 2 * t) 0)) ∧
    (∀ t : ℝ, 1 / 8 ≤ t → ∀ z : ℂ, heatFamily t z = 0 → z.im = 0) :=
  ⟨fun _ ht z hz => heatFamily_zeros_in_the_strip ht z hz,
    fun _ ht z hz => heatFamily_zeros_real_after_an_eighth ht z hz⟩

/-! ## Axiom footprint -/

#print axioms re_mem_of_completed_zero
#print axioms heatFamily_zero_zeros_in_the_strip
#print axioms heatFamily_zeros_in_the_strip
#print axioms heatFamily_zeros_real_after_an_eighth
#print axioms the_heat_flow_welds_after_an_eighth

end RET.Convergence.TheHeatFlowWeldsAfterAnEighth
