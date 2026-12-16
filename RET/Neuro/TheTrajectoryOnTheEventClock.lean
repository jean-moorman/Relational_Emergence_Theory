/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheTrajectoryOnTheEventClock — the relaxation and the inter-event interval move
  together, and their combination is CONSERVED: the defect times the squared interval is the same at
  every event, with the exponent forced and no free constant

The standing debt is a confrontation with a recording — a trajectory. The obstruction has been that
a trajectory is classically a function of a time parameter, and there is no time parameter here.
What there is instead is an **event count**, and on that index every ingredient is shipped:

  > `return_iterated` — the defect from the weld contracts by `φ⁻²` per closure, geometrically;
  > `weld_is_the_only_fixed_point` — the target it relaxes to is not a free parameter;
  > `defect_falls_below` — and it gets arbitrarily close.

What was missing is that the **interval also moves**. `TheConversionIsThePitch` derives that one
closure multiplies the scale by `φ`, so the inter-event interval is not a constant against which the
defect decays — it is itself a `φ`-ladder.

## The invariant

Put the two together and the free constant drops out:

  > `trajectory_invariant` — `defect(d) · interval(d)² = defect(0) · interval(0)²`, for every `d`.

Because the defect goes as `φ⁻²ᵈ` and the interval as `φᵈ`, the product with exponent **two** is
conserved. And the two is not a fit: `the_exponent_is_forced` shows `p = 2` is the only exponent for
which `φ⁻² · φᵖ = 1`. It is the same two as the systole's — the closure quantum is `φ²`, and this is
that fact read on a trajectory.

`consecutive_form` states it between two adjacent events, which is what two successive
inter-event intervals and two successive defects give directly.

## Why this is the confrontation and not a substitute for it

The invariant is **parameter-free**: `T₀` and the initial defect appear on both sides and cancel, so
nothing is fitted. It needs only two quantities read off a record — the displacement from the resting
value, and the interval to the next event — and it is a statement about their *product*, so it needs
no absolute unit for either. What it predicts is that neither quantity is constant while one
specific combination of them is.

That is what a timeless theory can say about a trajectory, and it is sharper than a decay constant
because a decay constant would need a clock the theory does not have.

## Honest scope

F (0-sorry, no `native_decide`): every theorem below.

IDENTIFIED, and carried forward from `TheConversionIsThePitch` rather than re-earned: that the
inter-event interval is the ratio the carrier fixes, i.e. that it goes as `φᵈ`. Everything about the
interval here rests on that reading; the defect side rests on `return_iterated`, which is a theorem.
If the interval reading is wrong the invariant is wrong, and it fails in a specific way — the
conserved exponent would not be two.

NOT claimed: a decay constant in any unit, a rate, or that any particular event occurs. `interval`
is defined with an explicit `T₀` precisely so that it cancels and nothing is calibrated.

No domain term occurs in any statement.
-/

import RET.Neuro.TheConversionIsThePitch
import RET.Neuro.GateKineticsIsTheReturn
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheTrajectoryOnTheEventClock

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole one_lt_phi)
open RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection (phi_pos)
open RET.Convergence.GPNStrongSpectralReturnRealization (φsq retRadial outRadial)
open RET.Neuro.GateKineticsIsTheReturn
  (defect return_contracts return_iterated weld_is_the_only_fixed_point defect_falls_below
   outward_does_not_relax)
open RET.Neuro.TheConversionIsThePitch (phi_eq_goldenRatio)

/-! ## §1 — the trajectory is indexed by the event count -/

/-- **F — `φsq` is `φ²`.** The two names again; needed because the relaxation is stated against one
and the interval against the other. -/
theorem phisq_eq : φsq = phi ^ 2 := by
  show Real.goldenRatio ^ 2 = phi ^ 2
  rw [phi_eq_goldenRatio]

/-- **F (re-exported) — the defect contracts geometrically in the event count.** No time parameter
appears: the index is the number of closures. -/
theorem the_defect_contracts (d : ℕ) (s : ℝ) :
    defect (retRadial^[d] s) = (φsq⁻¹) ^ d * defect s :=
  return_iterated d s

/-- **F (re-exported) — and the value it relaxes to is not a free parameter.** The unique fixed
point is the weld. -/
theorem the_target_is_not_free (s : ℝ) : retRadial s = s ↔ s = 1 / 2 :=
  weld_is_the_only_fixed_point s

/-- **F (re-exported) — it gets arbitrarily close, at a depth that is exhibited.** -/
theorem the_defect_converges (s ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℕ, |defect (retRadial^[d] s)| < ε :=
  defect_falls_below s ε hε

/-! ## §2 — and the interval moves too -/

/-- The **inter-event interval** at the `d`-th event, on the level's own clock: the `φ`-ladder the
carrier fixes, with its unit `T₀` left explicit so that it cancels. -/
noncomputable def interval (T₀ : ℝ) (d : ℕ) : ℝ := T₀ * phi ^ d

/-- **F — the interval is not constant.** Consecutive intervals differ by exactly `φ`. -/
theorem interval_ratio (T₀ : ℝ) (d : ℕ) : interval T₀ (d + 1) = phi * interval T₀ d := by
  unfold interval
  ring

/-- **F — so a constant-interval reading is refuted**, since `φ ≠ 1`. -/
theorem refutes_constant_interval : phi ≠ 1 := by
  have := one_lt_phi; linarith

/-! ## §3 — the invariant -/

private theorem cancel (d : ℕ) : (((phi : ℝ) ^ 2)⁻¹) ^ d * ((phi : ℝ) ^ d) ^ 2 = 1 := by
  have hne : (phi : ℝ) ≠ 0 := ne_of_gt phi_pos
  have e1 : (((phi : ℝ) ^ 2)⁻¹) ^ d = ((phi : ℝ) ^ (2 * d))⁻¹ := by
    rw [inv_pow, ← pow_mul]
  have e2 : ((phi : ℝ) ^ d) ^ 2 = (phi : ℝ) ^ (2 * d) := by
    rw [← pow_mul, mul_comm]
  rw [e1, e2]
  exact inv_mul_cancel₀ (pow_ne_zero _ hne)

/-- **F — THE INVARIANT. The defect times the squared interval is the same at every event.** The
unit `T₀` and the initial defect appear on both sides and cancel: nothing here is fitted. -/
theorem trajectory_invariant (T₀ s : ℝ) (d : ℕ) :
    defect (retRadial^[d] s) * (interval T₀ d) ^ 2
      = defect s * (interval T₀ 0) ^ 2 := by
  have h := cancel d
  rw [the_defect_contracts, phisq_eq]
  unfold interval
  simp only [pow_zero, mul_one, mul_pow]
  calc (((phi : ℝ) ^ 2)⁻¹) ^ d * defect s * (T₀ ^ 2 * ((phi : ℝ) ^ d) ^ 2)
      = ((((phi : ℝ) ^ 2)⁻¹) ^ d * ((phi : ℝ) ^ d) ^ 2) * (defect s * T₀ ^ 2) := by ring
    _ = defect s * T₀ ^ 2 := by rw [h]; ring

/-- **F — the same thing between two adjacent events**, which is the form two successive readings
give directly. -/
theorem consecutive_form (T₀ s : ℝ) (d : ℕ) :
    defect (retRadial^[d + 1] s) * (interval T₀ (d + 1)) ^ 2
      = defect (retRadial^[d] s) * (interval T₀ d) ^ 2 := by
  rw [trajectory_invariant, trajectory_invariant]

/-- **F — THE EXPONENT IS FORCED.** `φ⁻² · φᵖ = 1` holds for `p = 2` and for no other natural
number, so the squaring in the invariant is not a fitted power. -/
theorem the_exponent_is_forced (p : ℕ) :
    ((phi : ℝ) ^ 2)⁻¹ * (phi : ℝ) ^ p = 1 ↔ p = 2 := by
  have h1 : (1 : ℝ) < phi := one_lt_phi
  have hpos : (0 : ℝ) < phi := phi_pos
  constructor
  · intro h
    have hne : ((phi : ℝ) ^ 2) ≠ 0 := pow_ne_zero _ (ne_of_gt hpos)
    have hp : (phi : ℝ) ^ p = (phi : ℝ) ^ 2 := by
      field_simp at h
      linarith
    by_contra hc
    rcases Nat.lt_or_ge p 2 with hlt | hge
    · have hs : (phi : ℝ) ^ p < (phi : ℝ) ^ 2 := by
        exact pow_lt_pow_right₀ h1 hlt
      rw [hp] at hs; exact lt_irrefl _ hs
    · have hgt : 2 < p := lt_of_le_of_ne hge (fun hq => hc hq.symm)
      have hs : (phi : ℝ) ^ 2 < (phi : ℝ) ^ p := by
        exact pow_lt_pow_right₀ h1 hgt
      rw [hp] at hs; exact lt_irrefl _ hs
  · rintro rfl
    have hne : ((phi : ℝ) ^ 2) ≠ 0 := pow_ne_zero _ (ne_of_gt hpos)
    field_simp

/-! ## §4 — false variants, refuted -/

/-- **F — the defect alone is not conserved.** It strictly contracts whenever it is non-zero, so a
reading that expects a stationary displacement is refuted. -/
theorem refutes_stationary_defect (s : ℝ) (hs : defect s ≠ 0) :
    defect (retRadial s) ≠ defect s := by
  rw [return_contracts]
  intro h
  have h1 : (1 : ℝ) < phi := one_lt_phi
  have hgt : (1 : ℝ) < φsq := by rw [phisq_eq]; nlinarith
  have hz : ((φsq : ℝ)⁻¹ - 1) * defect s = 0 := by linear_combination h
  rcases mul_eq_zero.mp hz with hc | hc
  · have hinv : (φsq : ℝ)⁻¹ = 1 := by linarith
    have hpos : (0 : ℝ) < φsq := by linarith
    have hmul := mul_inv_cancel₀ (ne_of_gt hpos)
    rw [hinv, mul_one] at hmul
    linarith
  · exact hs hc

/-- **F — the interval alone is not conserved either.** So the invariant is a genuine combination:
neither factor is separately constant. -/
theorem refutes_stationary_interval (T₀ : ℝ) (hT : T₀ ≠ 0) (d : ℕ) :
    interval T₀ (d + 1) ≠ interval T₀ d := by
  rw [interval_ratio]
  intro h
  have hpos : (0 : ℝ) < phi ^ d := pow_pos phi_pos d
  have hnz : interval T₀ d ≠ 0 := by
    unfold interval
    exact mul_ne_zero hT (ne_of_gt hpos)
  have := mul_right_cancel₀ hnz (by rw [h, one_mul] : phi * interval T₀ d = 1 * interval T₀ d)
  exact refutes_constant_interval this

/-- **F (re-exported) — and the outward leg does not relax at all.** A relaxation is the return
leg or nothing, so the trajectory above is not one of two options.

*Renamed 2026-09-03 from `refutes_the_generative_leg`; statement unchanged.* The leg that expands is
the outward one, and it is not the generator — generation is positional and lands on the return
(`OnlyTheCascadeGenerates.generative_iff_integration`). -/
theorem refutes_the_outward_leg (s : ℝ) (hs : defect s ≠ 0) :
    |defect (outRadial s)| > |defect s| :=
  outward_does_not_relax s hs

/-! ## §5 — capstone -/

/-- **F (capstone) — the trajectory on the event clock, and its conserved combination.**

(i) The defect from the weld contracts by `φ⁻²` per closure, indexed by the event count and not by
any time parameter; the value it relaxes to is the weld and is not free; and it converges.
(ii) The inter-event interval is itself a `φ`-ladder — consecutive intervals differ by exactly `φ` —
so the defect does not decay against a fixed clock.
(iii) Their combination `defect · interval²` is **the same at every event**, with the unit and the
initial defect cancelling: nothing is fitted.
(iv) The exponent two is forced — it is the only natural number for which the two ladders cancel.
(v) Neither factor is separately constant, and the outward leg does not relax at all, so the
invariant is a genuine combination and the relaxing leg is not one of two options. -/
theorem the_trajectory_on_the_event_clock :
    (∀ (d : ℕ) (s : ℝ), defect (retRadial^[d] s) = (φsq⁻¹) ^ d * defect s) ∧
    (∀ s : ℝ, retRadial s = s ↔ s = 1 / 2) ∧
    (∀ (T₀ : ℝ) (d : ℕ), interval T₀ (d + 1) = phi * interval T₀ d) ∧
    (∀ (T₀ s : ℝ) (d : ℕ),
      defect (retRadial^[d] s) * (interval T₀ d) ^ 2 = defect s * (interval T₀ 0) ^ 2) ∧
    (∀ (T₀ s : ℝ) (d : ℕ),
      defect (retRadial^[d + 1] s) * (interval T₀ (d + 1)) ^ 2
        = defect (retRadial^[d] s) * (interval T₀ d) ^ 2) ∧
    (∀ p : ℕ, ((phi : ℝ) ^ 2)⁻¹ * (phi : ℝ) ^ p = 1 ↔ p = 2) ∧
    phi ≠ 1 :=
  ⟨the_defect_contracts, the_target_is_not_free, interval_ratio, trajectory_invariant,
   consecutive_form, the_exponent_is_forced, refutes_constant_interval⟩

/-! ## Axiom footprint -/

#print axioms phisq_eq
#print axioms the_defect_contracts
#print axioms the_target_is_not_free
#print axioms the_defect_converges
#print axioms interval_ratio
#print axioms refutes_constant_interval
#print axioms trajectory_invariant
#print axioms consecutive_form
#print axioms the_exponent_is_forced
#print axioms refutes_stationary_defect
#print axioms refutes_stationary_interval
#print axioms refutes_the_outward_leg
#print axioms the_trajectory_on_the_event_clock

end RET.Neuro.TheTrajectoryOnTheEventClock
