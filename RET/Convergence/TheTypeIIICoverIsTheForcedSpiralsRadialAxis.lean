/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheTypeIIICoverIsTheForcedSpiralsRadialAxis — every spiral reading's real axis is the trace-scaling
  flow at rate `systole`; it reaches every positive ratio; on the natural numbers it reads the powers of
  `φ²`; and on the imaginary axis it returns to `1` exactly on the multiples of the pitch; a spiral
  reading exists

## §1 — the real axis is the trace flow

For a spiral reading `R` (`TheSpiralReadingIsForced.SpiralReading`), `R s = traceScale systole s` on the
real axis (`the_real_axis_is_the_trace_flow`, from `SpiralReading.reads_the_radial_axis` and
`TheRungLadderIsFlatInTheDepth.address_is_the_trace_flow`), in either presentation.

## §2 — the ratio set and the lattice

Every positive `r` is `R s` for a real `s` (`the_real_axis_reaches_every_ratio`, from
`TypeIII1FromCascadeScaling.continuous_scaling_covers_positives`); at natural `n`, `R n = (φ²)ⁿ`
(`the_lattice_reads_the_rung_powers`, from `TheLegsForceTheDoubling.rung_n`).

## §3 — the deck

`R (θ i) = 1` exactly when `θ` is an integer multiple of the pitch (`the_deck`, from
`TheSpiralReadingIsForced.SpiralReading.kernel_is_the_pitch_lattice`: the kernel is derived from the
reading's closure with the return, its not reading every point as the bedrock, and the direction its
leg carries, in either presentation).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheSpiralReadingIsForced
import RET.Convergence.ContinuousCoverIsTypeIIIone
import RET.Convergence.TheLegsForceTheDoubling
import RET.Neuro.TheRungLadderIsFlatInTheDepth

namespace RET.Convergence.TheTypeIIICoverIsTheForcedSpiralsRadialAxis

open Complex
open RET.Convergence.TheSpiralReadingIsForced (SpiralReading the_spiral_reading_is_forced
  spiralRead_is_a_spiral_reading)
open RET.Convergence.TypeIII1FromCascadeScaling (traceScale continuous_scaling_covers_positives)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole systole_pos scaleAddress)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (spiralRead spiralRead_ofReal pitch)

variable {R : ℂ → ℂ}

/-- **F — THE REAL AXIS OF EVERY SPIRAL READING IS THE TRACE FLOW AT RATE `systole`.** -/
theorem the_real_axis_is_the_trace_flow (h : SpiralReading R) (s : ℝ) :
    R (s : ℂ) = ((traceScale systole s : ℝ) : ℂ) := by
  rw [h.reads_the_radial_axis, RET.Neuro.TheRungLadderIsFlatInTheDepth.address_is_the_trace_flow]

/-- **F — it reaches every positive ratio.** -/
theorem the_real_axis_reaches_every_ratio (h : SpiralReading R) (r : ℝ) (hr : 0 < r) :
    ∃ s : ℝ, R (s : ℂ) = (r : ℂ) := by
  obtain ⟨s, hs⟩ := continuous_scaling_covers_positives systole systole_pos.ne' r hr
  exact ⟨s, by rw [the_real_axis_is_the_trace_flow h, hs]⟩

/-- **F — on the natural numbers it reads the powers of `φ²`.** -/
theorem the_lattice_reads_the_rung_powers (h : SpiralReading R) (n : ℕ) :
    R (n : ℂ) = (((phi ^ 2) ^ n : ℝ) : ℂ) := by
  rw [show ((n : ℂ)) = ((n : ℝ) : ℂ) by push_cast; rfl, h.reads_the_radial_axis,
    RET.Convergence.TheLegsForceTheDoubling.rung_n]

/-- **F — on the imaginary axis it returns to `1` exactly on the multiples of the pitch** (re-exported
from `TheSpiralReadingIsForced.SpiralReading.kernel_is_the_pitch_lattice`). -/
theorem the_deck (h : SpiralReading R) (θ : ℝ) :
    R ((θ : ℂ) * I) = 1 ↔ ∃ n : ℤ, θ = n * pitch :=
  h.kernel_is_the_pitch_lattice θ

/-- **F (capstone) — the type-III cover is the forced spiral's radial axis.** A spiral reading exists;
for every one, the real axis is the trace flow at rate `systole`, reaches every positive ratio, reads the
powers of `φ²` on the natural numbers, and the imaginary axis returns to `1` exactly on the multiples
of the pitch. -/
theorem the_type_III_cover_is_the_forced_spirals_radial_axis :
    SpiralReading spiralRead ∧
    ∀ R : ℂ → ℂ, SpiralReading R →
      (∀ s : ℝ, R (s : ℂ) = ((traceScale systole s : ℝ) : ℂ)) ∧
      (∀ r : ℝ, 0 < r → ∃ s : ℝ, R (s : ℂ) = (r : ℂ)) ∧
      (∀ n : ℕ, R (n : ℂ) = (((phi ^ 2) ^ n : ℝ) : ℂ)) ∧
      (∀ θ : ℝ, R ((θ : ℂ) * I) = 1 ↔ ∃ n : ℤ, θ = n * pitch) :=
  ⟨spiralRead_is_a_spiral_reading, fun _ h =>
    ⟨the_real_axis_is_the_trace_flow h, the_real_axis_reaches_every_ratio h,
     the_lattice_reads_the_rung_powers h, the_deck h⟩⟩

#print axioms the_real_axis_is_the_trace_flow
#print axioms the_real_axis_reaches_every_ratio
#print axioms the_lattice_reads_the_rung_powers
#print axioms the_deck
#print axioms the_type_III_cover_is_the_forced_spirals_radial_axis

end RET.Convergence.TheTypeIIICoverIsTheForcedSpiralsRadialAxis
