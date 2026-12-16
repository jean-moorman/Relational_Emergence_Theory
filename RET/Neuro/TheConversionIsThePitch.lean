/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheConversionIsThePitch — the "absent" cross-register conversion is the pitch, present in
  sixteen modules under another name; one closure is the DIAGONAL move, advancing the radial by half
  a systole and the isometric by one pitch; so the interval ratio is φ per closure and φ² per cycle,
  and the two shipped clock readings are not rivals

The standing diagnosis has been that the neural tree carries two towers with no conversion between
them, evidenced by three counts: `gapScale` at zero occurrences, `spacing_is_closure_winding` at
zero, `pitch_weld` at one module. That diagnosis is a naming artifact.

  > `pitch := π / log φ`        (`BridgeCompositionIsProduct`)
  > `gapScale := π / log φ`     (`YangMillsLambdaScale`)

**They are the same constant** (`pitch_eq_gapScale`), and

  > `pitch_weld : pitch · systole = 2π`
  > `spacing_is_closure_winding : gapScale · systole = 2π`

**are the same statement** (`the_two_weld_names_are_one_theorem`). The conversion rate is not absent
from `RET/Neuro`; it is `pitch`, and it occurs in sixteen modules. What was absent is the theorem
saying so, and the use of it to compare a count against a magnitude. Both are here.

## §2 — what the conversion says

`pitch · systole = 2π` and `exp systole = φ²`: **one systole of radial climb is one full 2π
winding**, and the same step read radially is a factor of `φ²`. The two registers are not
interchangeable — they are reciprocal, and this is the reciprocal.

## §3 — one closure is the DIAGONAL move

The closure cycle's four moves are `flex`, `dual`, their product, and the identity. A closure
advances **both** registers — the winding by exactly one pitch
(`WaveCycleClosure.cycle_im`, re-exported) and the radial coordinate by half a systole. That is the
product move, the diagonal, not either half-turn alone:

  > `one_closure_is_the_diagonal` — `twistRung x = (x.1 + 1, x.2 + 1)`;
  > `two_closures_make_the_cycle` — and two of them are exactly one traversal.

So a closure is half a cycle, and the cycle is two closures. That is forced by the arithmetic of the
carrier, not chosen.

## §4 — hence the interval law, and the fork dissolves

Duration cannot be a magnitude — there is no absolute unit, and a ratio is the only quantity
invariant under a common rescaling (`interval_is_scale_free`). So the interval is a ratio, and the
carrier fixes which:

  > `closure_radial_ratio_is_phi` — one closure multiplies the scale by **φ**;
  > `cycle_radial_ratio_is_phi_squared` — one cycle, by **φ²**;
  > `closure_isometric_step_is_one_pitch` — and each closure advances the winding by exactly one
  > pitch, the same amount every time.

**The two shipped readings are not rivals and both are right about something.** The flat reading is
right that the isometric step is the same at every closure and at every depth
(`spectral_invariant_in_depth`); the radial reading is right that the scale advances
(`radial_scales_in_depth`). Neither is the interval. The interval is the ratio, and it is **φ per
closure**.

`the_per_closure_ratio_is_not_phi_squared` records the consequence: a reference of `φ²` is the
*two*-closure ratio, so scoring a single-closure comparison against it is off by one half-turn. This
is a statement about which comparison a reference belongs to, and it is checkable.

## Honest scope

F (0-sorry, no `native_decide`): every theorem below.

IDENTIFIED (named, and the step that is not proved): that the ratio the carrier fixes **is** what an
interval is. Move 4 forbids an absolute duration and `interval_is_scale_free` gives the formal
content of that — only ratios survive a common rescaling — but "the observable is this ratio" is a
reading, and it is the one everything in §4 rests on. It is not a theorem and is not written as one.

NOT claimed: any rate, any absolute period, or that a closure corresponds to any particular event.

No domain term occurs in any statement.
-/

import RET.Neuro.TheTwoParametersAreTwoForbiddenPartitions
import RET.Neuro.WaveCycleClosure
import RET.Neuro.PeriodIsSpectral
import RET.Convergence.YangMillsLambdaScale
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheConversionIsThePitch

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole systole_pos scaleAddress one_lt_phi)
open RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection (phi_pos)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (pitch pitch_pos pitch_weld)
open RET.Neuro.TheCycleInstantiatedAtTheInnerLevels
  (Rung flexRung dualRung cls rungToCover rung_cycle_climbs)
open RET.Neuro.ClosureCycleIsForcedAtEveryLevel (radial_gain_is_phi_squared)
open RET.Neuro.TheTwoParametersAreTwoForbiddenPartitions (half_systole_exponentiates_to_phi)

/-! ## §1 — the conversion rate is the pitch, under two names -/

/-- **F — `phi` and Mathlib's golden ratio are one number.** Needed because the two names for the
conversion are stated against the two. -/
theorem phi_eq_goldenRatio : phi = Real.goldenRatio := by
  show (1 + Real.sqrt 5) / 2 = Real.goldenRatio
  norm_num [Real.goldenRatio]

/-- **F — THE PITCH IS THE GAP SCALE.** `π / log φ` under both names. The conversion rate the neural
tree was reported to be missing is the constant it carries in sixteen modules. -/
theorem pitch_eq_gapScale : pitch = RET.Convergence.YangMillsLambdaScale.gapScale := by
  show Real.pi / Real.log phi = Real.pi / Real.log Real.goldenRatio
  rw [phi_eq_goldenRatio]

/-- **F — and the two weld names are one theorem.** `pitch · systole = 2π` and
`gapScale · systole = 2π` are the same statement about the same two numbers. -/
theorem the_two_weld_names_are_one_theorem :
    pitch * systole = 2 * Real.pi ∧
    RET.Convergence.YangMillsLambdaScale.gapScale * systole = 2 * Real.pi := by
  refine ⟨pitch_weld, ?_⟩
  rw [← pitch_eq_gapScale]
  exact pitch_weld

/-- **F — the conversion is exported.** `pitch_weld` was `private` where the neural tree first used
it; here it is a public statement at the neural rungs. -/
theorem the_conversion : pitch * systole = 2 * Real.pi := pitch_weld

/-! ## §2 — what the conversion says: one systole is one full winding -/

/-- **F — one systole of radial climb is one full `2π` winding.** This is the whole content of the
weld: the radial quantum and the isometric quantum are reciprocal, with `2π` the invariant. -/
theorem one_systole_is_one_full_turn : systole * pitch = 2 * Real.pi := by
  rw [mul_comm]; exact pitch_weld

/-- **F — and the same step read radially is `φ²`.** So `φ²` and `2π` are two readings of one step,
which is what makes a magnitude ratio convertible into a winding count at all. -/
theorem the_same_step_two_readings :
    Real.exp systole = phi ^ 2 ∧ systole * pitch = 2 * Real.pi :=
  ⟨radial_gain_is_phi_squared, one_systole_is_one_full_turn⟩

/-! ## §3 — one closure is the diagonal move -/

/-- The **closure step** on the level's own carrier: the product move, advancing both registers. -/
def twistRung (x : Rung) : Rung := flexRung (dualRung x)

/-- **F — a closure advances the radial coordinate by one half-systole and the winding by one
pitch.** Both registers, once each: the diagonal, not either half-turn alone. -/
theorem one_closure_is_the_diagonal (x : Rung) : twistRung x = (x.1 + 1, x.2 + 1) := rfl

/-- **F — and two closures are exactly one traversal of the cycle.** So a closure is half a cycle,
by the carrier's own arithmetic. -/
theorem two_closures_make_the_cycle (x : Rung) :
    twistRung (twistRung x) = dualRung (flexRung (dualRung (flexRung x))) := by
  rw [rung_cycle_climbs]
  simp only [twistRung, flexRung, dualRung, Prod.mk.injEq]
  omega

/-- **F — a closure advances the winding by exactly one pitch.** -/
theorem closure_isometric_step_is_one_pitch (x : Rung) :
    (rungToCover (twistRung x)).im = (rungToCover x).im + pitch := by
  simp only [rungToCover, twistRung, flexRung, dualRung]
  push_cast
  ring

/-- **F (re-exported) — which is the level's own shipped closure step**: the wave cycle advances the
isometric coordinate by exactly one pitch, per closure, whatever else it does. -/
theorem the_level_step_is_one_pitch {ι : Type} (m : ℝ) (S : Set ι)
    [DecidablePred (· ∈ S)] (d : ι → ℂ) (i : ι) :
    (RET.Neuro.WaveCycleClosure.cycle m S d i).im = (d i).im + pitch :=
  RET.Neuro.WaveCycleClosure.cycle_im d i

/-! ## §4 — the interval law -/

/-- **F — a ratio is invariant under a common rescaling, and a difference is not.** This is the
formal content of there being no absolute unit: whatever an interval is, only its ratios survive a
change of the level's own unit. -/
theorem interval_is_scale_free (c a b : ℝ) (hc : c ≠ 0) (hb : b ≠ 0) :
    (c * a) / (c * b) = a / b := by
  field_simp

/-- **F — ONE CLOSURE MULTIPLIES THE SCALE BY φ.** The radial half-systole, exponentiated. -/
theorem closure_radial_ratio_is_phi (x : Rung) :
    Real.exp ((rungToCover (twistRung x)).re) = phi * Real.exp ((rungToCover x).re) := by
  have h : (rungToCover (twistRung x)).re = (rungToCover x).re + systole / 2 := by
    simp only [rungToCover, twistRung, flexRung, dualRung]
    push_cast
    ring
  rw [h, Real.exp_add, half_systole_exponentiates_to_phi, mul_comm]

/-- **F — and one CYCLE multiplies it by `φ²`.** Two closures, `φ` each. -/
theorem cycle_radial_ratio_is_phi_squared (x : Rung) :
    Real.exp ((rungToCover (twistRung (twistRung x))).re)
      = phi ^ 2 * Real.exp ((rungToCover x).re) := by
  rw [closure_radial_ratio_is_phi, closure_radial_ratio_is_phi]
  ring

/-- **F (re-exported) — the flat reading is right about the isometric register.** Iterating the
closure leaves the winding invariant at every depth, so a within-register comparison is constant. -/
theorem the_flat_reading_is_right_about_the_isometric (d : ℕ) (z : ℂ) :
    (RET.Convergence.GPNStrongSpectralReturnRealization.outC^[d] z).im = z.im :=
  RET.Neuro.PeriodIsSpectral.spectral_invariant_in_depth d z

/-- **F (re-exported) — and the radial reading is right about the radial register.** The swap is
refuted with a witness, so the two are not two descriptions of one thing. -/
theorem the_radial_reading_is_right_about_the_radial :
    ¬ (∀ (d : ℕ) (z : ℂ), (RET.Convergence.GPNStrongSpectralReturnRealization.outC^[d] z).im
      = RET.Convergence.GPNStrongSpectralReturnRealization.φsq ^ d * z.im) :=
  RET.Neuro.PeriodIsSpectral.spectral_does_not_scale

/-- **F (assembled) — THE INTERVAL LAW.** Every closure advances the winding by the same one pitch
and multiplies the scale by `φ`; two closures make one cycle and multiply it by `φ²`. The two
shipped readings are each right about one register and neither is the ratio. -/
theorem the_interval_law :
    (∀ x : Rung, (rungToCover (twistRung x)).im = (rungToCover x).im + pitch) ∧
    (∀ x : Rung, Real.exp ((rungToCover (twistRung x)).re)
      = phi * Real.exp ((rungToCover x).re)) ∧
    (∀ x : Rung, Real.exp ((rungToCover (twistRung (twistRung x))).re)
      = phi ^ 2 * Real.exp ((rungToCover x).re)) ∧
    (∀ (d : ℕ) (z : ℂ),
      (RET.Convergence.GPNStrongSpectralReturnRealization.outC^[d] z).im = z.im) :=
  ⟨closure_isometric_step_is_one_pitch, closure_radial_ratio_is_phi,
   cycle_radial_ratio_is_phi_squared, the_flat_reading_is_right_about_the_isometric⟩

/-- **F — the per-closure ratio is NOT `φ²`.** `φ² = φ` would force `φ = 1`. So a reference of `φ²`
belongs to a two-closure comparison, and scoring a single-closure one against it is off by exactly
one half-turn. -/
theorem the_per_closure_ratio_is_not_phi_squared : phi ≠ phi ^ 2 := by
  intro h
  have h1 : (1 : ℝ) < phi := one_lt_phi
  nlinarith [h]

/-! ## §5 — false variants, refuted -/

/-- **F — the interval ratio is not `1`.** A flat cross-closure ratio would need `φ = 1`. -/
theorem refutes_flat_across_closures : phi ≠ 1 := by
  have := one_lt_phi; linarith

/-- **F — and the isometric step is not `φ`-scaled.** It is the same pitch at every closure, so the
radial law does not govern the isometric register. -/
theorem refutes_scaled_isometric_step (x : Rung) :
    (rungToCover (twistRung x)).im - (rungToCover x).im = pitch := by
  rw [closure_isometric_step_is_one_pitch]; ring

/-- **F — one closure is not one half-turn.** The diagonal moves both coordinates; either half-turn
alone moves one. -/
theorem refutes_closure_as_a_single_half_turn (x : Rung) :
    twistRung x ≠ flexRung x ∧ twistRung x ≠ dualRung x := by
  constructor <;> · simp [twistRung, flexRung, dualRung]

/-- **F — the two names were not two constants.** So the standing "no conversion rate" diagnosis
cannot be restated in terms of `gapScale` being absent: it is `pitch`. -/
theorem refutes_two_constants : pitch = RET.Convergence.YangMillsLambdaScale.gapScale :=
  pitch_eq_gapScale

/-! ## §6 — capstone -/

/-- **F (capstone) — the conversion is the pitch, a closure is the diagonal, and the ratio is φ.**

(i) `pitch` and `gapScale` are the same constant and `pitch_weld` and `spacing_is_closure_winding`
the same theorem: the conversion rate is not absent from the neural tree, it is the constant sixteen
of its modules already carry.
(ii) Its content is that one systole of radial climb is one full `2π` winding, the same step read
radially being `φ²`.
(iii) A closure advances **both** registers once — the winding by one pitch, the scale by half a
systole — so it is the diagonal move, and two closures are one traversal.
(iv) Hence the interval ratio is `φ` per closure and `φ²` per cycle, while the isometric step is the
same pitch every time; the flat reading is right about the isometric register, the radial reading
about the radial one, and neither is the ratio.
(v) A `φ²` reference therefore belongs to a two-closure comparison. -/
theorem the_conversion_is_the_pitch :
    pitch = RET.Convergence.YangMillsLambdaScale.gapScale ∧
    (pitch * systole = 2 * Real.pi ∧
      RET.Convergence.YangMillsLambdaScale.gapScale * systole = 2 * Real.pi) ∧
    Real.exp systole = phi ^ 2 ∧
    (∀ x : Rung, twistRung x = (x.1 + 1, x.2 + 1)) ∧
    (∀ x : Rung, twistRung (twistRung x) = dualRung (flexRung (dualRung (flexRung x)))) ∧
    (∀ x : Rung, (rungToCover (twistRung x)).im = (rungToCover x).im + pitch) ∧
    (∀ x : Rung, Real.exp ((rungToCover (twistRung x)).re)
      = phi * Real.exp ((rungToCover x).re)) ∧
    (∀ x : Rung, Real.exp ((rungToCover (twistRung (twistRung x))).re)
      = phi ^ 2 * Real.exp ((rungToCover x).re)) ∧
    phi ≠ phi ^ 2 :=
  ⟨pitch_eq_gapScale, the_two_weld_names_are_one_theorem, radial_gain_is_phi_squared,
   one_closure_is_the_diagonal, two_closures_make_the_cycle,
   closure_isometric_step_is_one_pitch, closure_radial_ratio_is_phi,
   cycle_radial_ratio_is_phi_squared, the_per_closure_ratio_is_not_phi_squared⟩

/-! ## Axiom footprint -/

#print axioms phi_eq_goldenRatio
#print axioms pitch_eq_gapScale
#print axioms the_two_weld_names_are_one_theorem
#print axioms the_conversion
#print axioms one_systole_is_one_full_turn
#print axioms the_same_step_two_readings
#print axioms one_closure_is_the_diagonal
#print axioms two_closures_make_the_cycle
#print axioms closure_isometric_step_is_one_pitch
#print axioms the_level_step_is_one_pitch
#print axioms interval_is_scale_free
#print axioms closure_radial_ratio_is_phi
#print axioms cycle_radial_ratio_is_phi_squared
#print axioms the_flat_reading_is_right_about_the_isometric
#print axioms the_radial_reading_is_right_about_the_radial
#print axioms the_interval_law
#print axioms the_per_closure_ratio_is_not_phi_squared
#print axioms refutes_flat_across_closures
#print axioms refutes_scaled_isometric_step
#print axioms refutes_closure_as_a_single_half_turn
#print axioms refutes_two_constants
#print axioms the_conversion_is_the_pitch

end RET.Neuro.TheConversionIsThePitch
