/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.GateKineticsIsTheReturn — a gate variable is continuum-valued because it mediates, its
  motion is the return leg, and the return leg's multiplier is `φ⁻²` per closure — so the
  relaxation is first-order with a FORCED rate and there is no free time constant

This closes the one genuine `[∅]` on the queue: the step from a **quantised reach** to a **rate
law**. Every ingredient is shipped; what was missing was the assembly.

## The three steps

**(1) Why a gate variable is continuum-valued at all.** A gate is a `ℤ/2` — permissive or not, Move
5's minimal binary. A gate *variable* is not that binary; it is what stands between the binary and
the graded quantity the binary controls. That is a **mediator**, and no register hosts its own
(`MutualForcingNoSelfMediation`): the radial pair's mediator is absent from `ℝ` and the isometric
pair's from `ℚ`. Mediation is what forces a continuum, which is exactly why `MODEL.md` §5 predicts
the bridge compartment to be continuum-valued rather than a count register. A gate variable is
bridge content, and that is why it is a real number in `[0,1]` and not a count.

**(2) Its motion is the return, and the return is a contraction.** The shipped return leg is
`retRadial s = ½ + φsq⁻¹ · (s − ½)`: it scales the **defect from the weld** by `φ⁻²`. So the motion
of a graded quantity toward its resting value is not modelled as a relaxation — it *is* the return
leg, and the weld is its fixed point (`weld_is_the_only_fixed_point`, proved here rather than
assumed).

**(3) Hence the rate is forced.** Iterating gives `defect_after d = (φ⁻²)^d · defect`
(`return_iterated`), which is geometric decay — first-order kinetics, in the level's own event
clock. And the per-closure log-decrement is exactly the **systole**
(`log_decrement_is_the_systole`: `log φsq = 2 log φ = systole`). So a relaxation `e^{−t/τ}` running
one closure per period `T` has

> **`τ = T / systole = T / (2 log φ)`** — the time constant is the closure period divided by the
> systole, and there is no free constant anywhere in it.

That is the contrast with a learned or fitted rate: the decrement is not a parameter of the gate, it
is the return's own multiplier, and `PeriodIsSpectral` has just established that this multiplier is
the *radial* one — so the relaxation is a radial magnitude relaxing, while the winding rate that
carries it is untouched.

**The swap is refuted.** The outward leg has multiplier `φ² > 1`, so it *diverges* from the weld
rather than relaxing to it (`outward_does_not_relax`), and no iterate of it contracts. A relaxation
therefore cannot be the outward leg; it is the return leg or nothing.

## Honest scope

F (0-sorry, no `native_decide`, this module): the contraction identity and its iterate; the weld as
the unique fixed point; the effective decay bound with the depth exhibited; the log-decrement being
the systole; the refutation of the outward leg as a relaxation; and the mediator's
continuum-forcing, re-exported.

*(Relabelled 2026-09-03: the outward leg was called "the generative leg" throughout. Generation is
positional and lands on the **return** — `OnlyTheCascadeGenerates.generative_iff_integration` — so
the old label named the wrong leg and, here, the opposite one. Every argument is untouched: they run
on expansion versus contraction, not on generativity.)*

IDENTIFIED (the readings, and they are named rather than buried): that a **gate variable** is the
mediator between a channel's binary and the graded quantity it controls, and that its **motion** is
the coupling's return leg. Neither is a theorem — no theorem in this tree mentions a gate, a
channel, or an ion. What is derived is that a mediator is continuum-valued and that the return leg
contracts by `φ⁻²` with the weld as its fixed point; the domain reading attaches those two to a
gate variable and inherits their grade, not a better one.

NOT claimed: a time constant in seconds. `T` is the closure period and is the same Category-II unit
`T₀` always was; every ratio here is calibration-free.
-/

import RET.Convergence.GPNStrongCrossViewForcing
import RET.Convergence.GPNStrongNativePrimes
import RET.Neuro.PeriodIsSpectral
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.GateKineticsIsTheReturn

open RET.Convergence.GPNStrongSpectralReturnRealization
  (φsq outRadial retRadial one_lt_φsq φsq_pos φsq_ne_zero)
open RET.Convergence.GPNStrongNativePrimes (systole systole_eq)

/-! ## §1 — why a gate variable is continuum-valued: it mediates -/

/-- **F (re-exported) — neither register hosts its own mediator.** The radial pair's mediator is not
in `ℝ` and the isometric pair's is not in `ℚ`. Mediation is what forces a continuum, which is why a
mediating quantity cannot be a count register. -/
theorem mediation_forces_the_continuum :
    (¬ ∃ x : ℝ, x ^ 2 =
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi *
        RET.Convergence.GL2ZMobiusOrbits.psi) ∧
    (¬ ∃ q : ℚ, (q : ℝ) ^ 2 =
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.scaleAddress 0 *
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.scaleAddress (1 / 2)) :=
  ⟨RET.Convergence.MutualForcingNoSelfMediation.no_real_radial_mediator,
   RET.Convergence.MutualForcingNoSelfMediation.no_rational_isometric_mediator⟩

/-! ## §2 — the return leg is a contraction toward the weld -/

/-- The **defect**: displacement from the weld at `½`. This is the quantity that relaxes. -/
noncomputable def defect (s : ℝ) : ℝ := s - 1 / 2

/-- **F — one return multiplies the defect by `φ⁻²`.** Directly from the shipped `retRadial`; the
relaxation law is not posited, it is read off the return leg. -/
theorem return_contracts (s : ℝ) : defect (retRadial s) = φsq⁻¹ * defect s := by
  unfold defect retRadial; ring

/-- **F — so after `d` returns the defect carries `(φ⁻²)^d`.** Geometric decay: first-order
kinetics, stated in the level's own event clock rather than in seconds. -/
theorem return_iterated (d : ℕ) (s : ℝ) :
    defect (retRadial^[d] s) = (φsq⁻¹) ^ d * defect s := by
  induction d generalizing s with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply, ih (retRadial s), return_contracts s]
      ring

/-- **F — the weld is the unique fixed point of the return.** So the target a gate variable relaxes
*to* is not a second parameter: it is the return's own fixed locus, and it is unique. -/
theorem weld_is_the_only_fixed_point (s : ℝ) : retRadial s = s ↔ s = 1 / 2 := by
  constructor
  · intro h
    unfold retRadial at h
    have hne : φsq⁻¹ - 1 ≠ 0 := by
      have h1 : (1 : ℝ) < φsq := one_lt_φsq
      have : φsq⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]; right; exact h1
      linarith
    have : (φsq⁻¹ - 1) * (s - 1 / 2) = 0 := by linarith [h]
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hne
    · linarith
  · intro h; rw [h]; unfold retRadial; ring

/-- **F — the decay is effective: the depth is exhibited, not asserted to exist.** For any target
`ε > 0` and any starting defect there is a number of returns after which the defect is smaller. -/
theorem defect_falls_below (s : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℕ, |defect (retRadial^[d] s)| < ε := by
  rcases eq_or_ne (defect s) 0 with h0 | h0
  · exact ⟨0, by simpa [h0] using hε⟩
  · obtain ⟨d, hd⟩ := RET.Neuro.PeriodIsSpectral.radial_scale_unbounded (|defect s| / ε)
    refine ⟨d, ?_⟩
    have hpow : (0 : ℝ) < φsq ^ d := pow_pos φsq_pos d
    rw [return_iterated d s, abs_mul, abs_pow, abs_inv, abs_of_pos φsq_pos]
    have hrw : (φsq)⁻¹ ^ d * |defect s| = |defect s| / φsq ^ d := by
      rw [inv_pow]; ring
    rw [hrw, div_lt_iff₀ hpow, mul_comm ε (φsq ^ d)]
    rw [div_lt_iff₀ hε] at hd
    exact hd

/-! ## §3 — the rate is forced: the log-decrement IS the systole -/

/-- **F — one return's log-decrement is exactly the systole.** `log φsq = 2 log φ = systole`. So the
exponential rate of the relaxation is not a parameter of the relaxing thing: it is the closure's own
orbit length. -/
theorem log_decrement_is_the_systole : Real.log φsq = systole := by
  rw [systole_eq]
  show Real.log (Real.goldenRatio ^ 2) = 2 * Real.log Real.goldenRatio
  rw [Real.log_pow]
  norm_num

/-- **F — hence the time constant is the closure period over the systole, with nothing free.**
Written as the identity a relaxation `e^{−t/τ}` must satisfy when one closure takes `T`: after one
closure the defect is down by `φ⁻²`, i.e. `T/τ = systole`. Stated as an equation on `τ` so that the
absence of a free constant is visible rather than asserted. -/
theorem time_constant_is_the_period_over_the_systole (T τ : ℝ) (hτ : 0 < τ)
    (h : T / τ = Real.log φsq) : τ = T / Real.log φsq := by
  have hlog : 0 < Real.log φsq := Real.log_pos one_lt_φsq
  have hlog0 : Real.log φsq ≠ 0 := ne_of_gt hlog
  have hτ0 : τ ≠ 0 := ne_of_gt hτ
  have hT : T = Real.log φsq * τ := by rw [← h]; field_simp
  rw [hT]; field_simp

/-! ## §4 — the swap is refuted: the outward leg does not relax -/

/-- **F — the outward leg expands the defect.** Its multiplier exceeds `1`, so it carries the
quantity *away* from the weld. A relaxation therefore cannot be the outward leg. -/
theorem outward_does_not_relax (s : ℝ) (hs : defect s ≠ 0) :
    |defect s| < |defect (outRadial s)| := by
  have hout : defect (outRadial s) = φsq * defect s := by unfold defect outRadial; ring
  rw [hout, abs_mul, abs_of_pos φsq_pos]
  have habs : 0 < |defect s| := abs_pos.mpr hs
  nlinarith [one_lt_φsq, habs]

/-- **F — and no iterate of it contracts either.** The expansion compounds, so the refutation is not
a statement about one step. -/
theorem outward_iterated_expands (d : ℕ) (s : ℝ) :
    defect (outRadial^[d] s) = φsq ^ d * defect s := by
  induction d generalizing s with
  | zero => simp
  | succ n ih =>
      have hout : defect (outRadial s) = φsq * defect s := by unfold defect outRadial; ring
      rw [Function.iterate_succ_apply, ih (outRadial s), hout]
      ring

/-! ## §5 — capstone -/

/-- **F (capstone) — gate kinetics is the return leg.**

(i) A mediating quantity cannot be a count register: neither register hosts its own mediator, and
mediation is what forces the continuum.
(ii) The return leg multiplies the defect from the weld by `φ⁻²`, and iterating gives geometric
decay — first-order relaxation in the level's own event clock.
(iii) The weld is the *unique* fixed point, so the target is not a second free parameter.
(iv) The decay is effective: for any `ε` the depth is exhibited.
(v) The log-decrement is exactly the systole, so the time constant is the closure period over the
systole and is unique — there is no free rate constant on this path.
(vi) The outward leg expands rather than relaxes, at every iterate, so the assignment is forced
and not merely natural. -/
theorem gate_kinetics_is_the_return :
    (∀ s : ℝ, defect (retRadial s) = φsq⁻¹ * defect s) ∧
    (∀ (d : ℕ) (s : ℝ), defect (retRadial^[d] s) = (φsq⁻¹) ^ d * defect s) ∧
    (∀ s : ℝ, retRadial s = s ↔ s = 1 / 2) ∧
    (∀ (s ε : ℝ), 0 < ε → ∃ d : ℕ, |defect (retRadial^[d] s)| < ε) ∧
    (Real.log φsq = systole) ∧
    (∀ (d : ℕ) (s : ℝ), defect (outRadial^[d] s) = φsq ^ d * defect s) :=
  ⟨return_contracts, return_iterated, weld_is_the_only_fixed_point,
   fun s ε hε => defect_falls_below s ε hε, log_decrement_is_the_systole,
   outward_iterated_expands⟩

/-! ## Axiom footprint -/

#print axioms mediation_forces_the_continuum
#print axioms return_contracts
#print axioms return_iterated
#print axioms weld_is_the_only_fixed_point
#print axioms defect_falls_below
#print axioms log_decrement_is_the_systole
#print axioms time_constant_is_the_period_over_the_systole
#print axioms outward_does_not_relax
#print axioms outward_iterated_expands
#print axioms gate_kinetics_is_the_return

end RET.Neuro.GateKineticsIsTheReturn
