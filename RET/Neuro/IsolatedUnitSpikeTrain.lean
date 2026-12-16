/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.IsolatedUnitSpikeTrain — one spike is one closure, so the isolated unit's interval
  sequence is periodic with period `base`, its within-burst ratio is `φ²`, and the burst sums to
  `4φ²` times the first interval — all calibration-free

A single unit, no circuit: what does its own interval sequence do?

**The rate is forced, not free.** `TraceScalingAsHopfReturn.traceScale_unit_eq_phiSq` gives the
unit-time trace-scaling factor as `φ²`, with `λ₀ = 2 log φ` the forced generative rate — the
module's own docstring says "not a free dilation parameter". Read through the 24-cell's Cardy
coefficient this is `depthRate = (log φ)/2π`, and the return closes at `gapScale · systole = 2π`.

**One spike is one closure** (maintainer ruling). A closure is one full systole — the minimal
*orientation-closing* return is the square, of length `2 log φ`
(`OrientationBinaryAndSystoleDoubling.systole_from_orientation_order`), not the half-turn. So one
spike advances modular time by one unit and multiplies the unit's scale by exactly `φ²`.

**The depth cycles, because the weld is at the locus.** The radial depth advances one rung per
closure and the level welds it whenever it lands on the fixed locus — every `base` closures, derived
rather than assumed (`LocusDrivenCycle.integer_depth_welds_iff_multiple`). So the *level-visible*
depth is the residue and runs `0, 1, 2, 0, …` (`levelDepth_cycles`).

**Hence the interval law.** With `T₀` the one scale, the `k`-th interval is
`T₀ · φ^{2·(k mod base)}`, and three things follow with no freedom at all:

  * **within a burst the ratio is `φ²`** (`isi_ratio_within_burst`) — successive intervals stand in
    the trace-scaling unit factor, since each spike advances the scale by exactly one;
  * **the sequence is periodic, not a ladder** (`isi_periodic`, `isi_is_not_monotone`) — the weld
    returns the level depth to ground, so intervals *shorten* at the reset. This is where the
    account differs from the older standing prediction of an unbounded golden ladder, and the
    difference is the weld;
  * **the burst sums to `4φ²` times the first interval** (`burst_period`), because
    `1 + φ² + φ⁴ = 4φ²` exactly (`one_add_phiSq_add_phiFour`, from `φ² = φ + 1`).

Every ratio here is **calibration-free** (`ratios_are_calibration_free`): `T₀` cancels. The one scale
is needed only to put a number in seconds, which is the standing Category-II position of the
program, not a gap.

## Honest scope

F (0-sorry, this module): the depth cycle; the interval law's periodicity, within-burst ratio,
non-monotonicity and burst sum; the golden identity `1 + φ² + φ⁴ = 4φ²`; and
calibration-independence of every ratio.

**[X] RETRACTED — "the unit's absolute interval is proportional to its scale".** That step was
carried here as the load-bearing reading and it is a TYPING ERROR, now refuted rather than merely
flagged. `PeriodIsSpectral` iterates the shipped closure: the winding is invariant at every depth
(`spectral_invariant_in_depth`) while the radial displacement carries `φsq^d`
(`radial_scales_in_depth`), and `interval_law_tracks_the_radial_coordinate` shows the factor
`φ^{2d}` in `isi` below **is** that radial multiplier. `spectral_does_not_scale` refutes the swap
with a witness. So `isi` is a law about the SCALE the unit has reached — a radial magnitude — and
not about the rate at which it winds. Everything proved below stands as stated, because every
theorem here is about `isi` itself; what is withdrawn is reading `isi` as the winding's period.

The second step — that the rate is set by the **level-visible** depth (the residue) rather than the
cover's unbounded depth — is `LevelLatticeIsBothRegisters` applied to the unit's own clock, and it
is what makes the sequence periodic rather than a ladder.

NOT claimed: any interval in seconds. That needs the unit's depth address, which is an empirical
input here exactly as `d_now` is for the cosmological sector.

**The modulus.** Statements here are at the modulus `base` (or its powers), the per-rung count of
non-reinforcing cells. Among moduli that count closures, the carry whose firing on the rungs is derived
is the one-rung carry (`TheCarryBetweenLevelsHasModulusOneRung.derivedOnRungs_carryFires_iff`).
-/

import RET.Neuro.LocusDrivenCycle
import RET.Convergence.TraceScalingAsHopfReturn
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.IsolatedUnitSpikeTrain

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole one_lt_phi)
open RET.Convergence.MutualForcingNoSelfMediation (phi_sq')
open RET.Neuro.WeldIsCarryNotErasure (base base_eq_three)

theorem phi_pos : (0 : ℝ) < phi := lt_trans one_pos one_lt_phi

theorem phi_ne : phi ≠ 0 := ne_of_gt phi_pos

theorem one_lt_phiSq : (1 : ℝ) < phi ^ 2 := by
  rw [phi_sq']; linarith [one_lt_phi]

/-! ## §1 — the forced unit-time factor -/

/-- **F (re-exported) — one closure multiplies the scale by exactly `φ²`.** The unit-time
trace-scaling factor, forced as the generative rate rather than chosen as a dilation. With one
spike = one closure, this is the scale advance per spike. -/
theorem spike_scale_factor :
    RET.Convergence.TypeIII1FromCascadeScaling.traceScale
      (2 * Real.log RET.Convergence.GL2ZMobiusOrbits.phi) 1
      = RET.Convergence.GL2ZMobiusOrbits.phi ^ 2 :=
  RET.Convergence.TraceScalingAsHopfReturn.traceScale_unit_eq_phiSq

/-! ## §2 — the level-visible depth cycles with period `base` -/

/-- The **level-visible depth** after `k` closures: the residue against the modulus, which is what a
level sees (`LevelLatticeIsBothRegisters`). -/
def levelDepth (k : ℕ) : ℕ := k % base

/-- **F — the depth cycles with period `base`.** -/
theorem levelDepth_cycles (k : ℕ) : levelDepth (k + base) = levelDepth k := by
  unfold levelDepth; rw [base_eq_three]; omega

/-- **F — and it runs `0, 1, 2, 0`.** The weld returns it to ground on the third closure, which is
`WaveCycleClosure.the_modulus_closures_carry_once` at `m = base`, seen from the unit's own clock. -/
theorem levelDepth_values :
    levelDepth 0 = 0 ∧ levelDepth 1 = 1 ∧ levelDepth 2 = 2 ∧ levelDepth 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · unfold levelDepth; rw [base_eq_three]

/-- **F — the depth never exceeds the modulus.** -/
theorem levelDepth_lt (k : ℕ) : levelDepth k < base := by
  unfold levelDepth
  rw [base_eq_three]
  omega

/-! ## §3 — the interval law -/

/-- The **`k`-th interval** of an isolated unit: the one scale `T₀` times the scale the unit has
reached, `φ²` per closure, read at the level-visible depth. -/
noncomputable def isi (T₀ : ℝ) (k : ℕ) : ℝ := T₀ * phi ^ (2 * levelDepth k)

/-- **F — the interval sequence is periodic with period `base`.** Not a ladder: the weld returns the
level depth to ground, so the sequence repeats every `base` spikes. -/
theorem isi_periodic (T₀ : ℝ) (k : ℕ) : isi T₀ (k + base) = isi T₀ k := by
  unfold isi; rw [levelDepth_cycles]

/-! The four intervals of one burst, written out. -/

theorem isi_zero (T₀ : ℝ) : isi T₀ 0 = T₀ := by
  unfold isi; rw [levelDepth_values.1]; norm_num

theorem isi_one (T₀ : ℝ) : isi T₀ 1 = T₀ * phi ^ 2 := by
  unfold isi; rw [levelDepth_values.2.1]

theorem isi_two (T₀ : ℝ) : isi T₀ 2 = T₀ * phi ^ 4 := by
  unfold isi; rw [levelDepth_values.2.2.1]

theorem isi_three (T₀ : ℝ) : isi T₀ 3 = T₀ := by
  unfold isi; rw [levelDepth_values.2.2.2]; norm_num

/-- **F — within a burst, successive intervals stand in the ratio `φ²`.** Each spike advances the
scale by exactly one unit-time factor. -/
theorem isi_ratio_within_burst (T₀ : ℝ) :
    isi T₀ 1 = phi ^ 2 * isi T₀ 0 ∧ isi T₀ 2 = phi ^ 2 * isi T₀ 1 := by
  rw [isi_zero, isi_one, isi_two]
  constructor <;> ring

/-- **F — and the sequence is NOT monotone: it shortens at the reset.** The third interval is the
longest and the fourth returns to the first. An unbounded interval ladder is therefore *excluded*,
and the excluding structure is the weld. -/
theorem isi_is_not_monotone (T₀ : ℝ) (hT : 0 < T₀) : isi T₀ 3 < isi T₀ 2 := by
  rw [isi_two, isi_three]
  have h1 : (1 : ℝ) < phi ^ 4 := by
    have h := one_lt_phiSq
    nlinarith [pow_pos phi_pos 2]
  nlinarith [hT, h1]

/-! ## §4 — the burst sum: the golden identity -/

/-- **F — `1 + φ² + φ⁴ = 4φ²`.** From `φ² = φ + 1` alone: `φ⁴ = 3φ + 2`, so the sum is `4φ + 4`,
which is `4(φ+1) = 4φ²`. -/
theorem one_add_phiSq_add_phiFour : 1 + phi ^ 2 + phi ^ 4 = 4 * phi ^ 2 := by
  have h := phi_sq'
  nlinarith [h]

/-- **F — the burst sums to `4φ²` times the first interval.** Three spikes, then the reset; the
whole burst period is a fixed multiple of its own first interval, with no calibration entering. -/
theorem burst_period (T₀ : ℝ) :
    isi T₀ 0 + isi T₀ 1 + isi T₀ 2 = 4 * phi ^ 2 * T₀ := by
  rw [isi_zero, isi_one, isi_two]
  linear_combination T₀ * one_add_phiSq_add_phiFour

/-! ## §5 — every ratio is calibration-free -/

/-- **F — the one scale cancels from every ratio.** `T₀` sets seconds and nothing else: the interval
*pattern* is fully forced. -/
theorem ratios_are_calibration_free (T₀ : ℝ) (hT : T₀ ≠ 0) :
    isi T₀ 1 / isi T₀ 0 = phi ^ 2 ∧
    isi T₀ 2 / isi T₀ 0 = phi ^ 4 ∧
    (isi T₀ 0 + isi T₀ 1 + isi T₀ 2) / isi T₀ 0 = 4 * phi ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isi_zero, isi_one]; field_simp
  · rw [isi_zero, isi_two]; field_simp
  · rw [burst_period, isi_zero]; field_simp

/-! ## §6 — capstone -/

/-- **F (capstone) — the isolated unit's interval sequence.**

(i) One spike is one closure, which advances the scale by the forced unit-time factor `φ²`.
(ii) The level-visible depth cycles `0, 1, 2, 0` because the weld sits at the fixed locus.
(iii) So the interval sequence is periodic with period `base`, with within-burst ratio `φ²`, and it
is *not* monotone — it shortens at the reset, which excludes an unbounded ladder.
(iv) The burst sums to `4φ²` times its first interval, by the golden identity `1 + φ² + φ⁴ = 4φ²`.
(v) Every ratio is calibration-free; the one scale sets seconds and nothing else. -/
theorem isolated_unit_spike_train :
    (∀ k : ℕ, levelDepth (k + base) = levelDepth k) ∧
    (levelDepth 0 = 0 ∧ levelDepth 1 = 1 ∧ levelDepth 2 = 2 ∧ levelDepth 3 = 0) ∧
    (∀ T₀ : ℝ, ∀ k : ℕ, isi T₀ (k + base) = isi T₀ k) ∧
    (∀ T₀ : ℝ, isi T₀ 1 = phi ^ 2 * isi T₀ 0 ∧ isi T₀ 2 = phi ^ 2 * isi T₀ 1) ∧
    (∀ T₀ : ℝ, 0 < T₀ → isi T₀ 3 < isi T₀ 2) ∧
    (1 + phi ^ 2 + phi ^ 4 = 4 * phi ^ 2) ∧
    (∀ T₀ : ℝ, isi T₀ 0 + isi T₀ 1 + isi T₀ 2 = 4 * phi ^ 2 * T₀) :=
  ⟨levelDepth_cycles, levelDepth_values, isi_periodic, isi_ratio_within_burst,
   isi_is_not_monotone, one_add_phiSq_add_phiFour, burst_period⟩

/-! ## Axiom footprint -/

#print axioms spike_scale_factor
#print axioms levelDepth_cycles
#print axioms levelDepth_values
#print axioms levelDepth_lt
#print axioms isi_periodic
#print axioms isi_ratio_within_burst
#print axioms isi_is_not_monotone
#print axioms one_add_phiSq_add_phiFour
#print axioms burst_period
#print axioms ratios_are_calibration_free
#print axioms isolated_unit_spike_train

end RET.Neuro.IsolatedUnitSpikeTrain
