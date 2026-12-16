/-
Copyright (c) 2026 RET program. GPL-3.0.

# FrobFlowPhaseCircleWiring — wiring source/sink on the phase circle to the parameter-plane locus.

The construction-level test (M3), built so the math adjudicates. The phase circle carries the sink (`flowU2`,
spectral) and source (`frob`, discrete) views; the spectral map `λ = lam s z = exp(s·z)` carries the
parameter plane (`z = ρ−½`) to the eigenvalue. The shipped `closedLocus_iff_norm_one` says the parameter-plane
critical line is the eigenvalue **unit circle**: `z ∈ closedLocus returnP ↔ ‖λ‖ = 1`. So the question
"does the construction force the zeros onto the critical line?" becomes "does it force their eigenvalues onto
the unit circle?" — and we wire it and read off the answer.

## What the math returns (0-sorry)

* `sink_spectrum_on_unit_circle` — the flow's native spectrum lives **on** the unit circle
  (`‖fourier n θ‖ = 1`): the construction's content is on-circle by construction.
* `unit_circle_is_critical_line` — the eigenvalue unit circle IS the parameter-plane critical line
  (`closedLocus_iff_norm_one`).
* `centered_on_line_iff_eigenvalue_unimodular` — a (centered) parameter is on the line iff its eigenvalue is on
  the unit circle.
* `offline_eigenvalue_off_unit_circle` — an off-line parameter's eigenvalue is **off** the unit circle.

## The adjudication (honest)

The math returns a clean verdict on the construction: **the flow construction lives entirely on the unit
circle = the critical line, and any off-line content has its eigenvalue off that circle — exterior to the
construction's spectrum.** So the construction *forces its own native content on-line*, and off-line content
is provably *exterior* to it (not produced by the flow). That is exactly the source/sink-on-the-circle picture.

What the math does **not** return, and I will not dress as if it did: that `ζ`'s actual zeros are all interior
to the construction (eigenvalues on the circle). The construction forces on-line; an off-line zero would be a
zero of `Z_L = ζ` whose eigenvalue sits off the circle — exterior content. Whether such exterior zeros exist
is the one arithmetic fact the wiring leaves open; it is where the GPN-strong prohibition of non-native
(exterior) content is invoked, and where the membership = RH still lives. The wiring locates the construction
precisely on-line and renders off-line content exterior; it does not, by itself, prove `ζ` has no exterior
zeros.
-/

import RET.Convergence.CompletedCascadeClosure
import RET.Convergence.CharacterGenuineOnGround
import RET.Convergence.PhaseCircleDualSynthesis
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.FrobFlowPhaseCircleWiring

open RET.Convergence.ReturnClosureLaw
open RET.Convergence.ReturnProjectionCriticalLine
open RET.Convergence.CompletedCascadeClosure
open RET.Convergence.CharacterGenuineOnGround
open RET.Convergence.RotationFlowEigenvalue

/-! ## §1 — The sink (flow) spectrum lives on the unit circle -/

/-- **REAL — the construction's native spectrum is on the unit circle.** The flow's eigenvalues
`fourier n θ` all have modulus 1: the spectral (sink) content the construction produces lies on the unit
circle, by construction (Haar-isometry of the flow). -/
theorem sink_spectrum_on_unit_circle (θ : ℝ) (n : ℤ) :
    ‖fourier n (↑θ : PhaseCircle)‖ = 1 :=
  character_eigenvalue_unimodular θ n

/-! ## §2 — The unit circle IS the critical line (the parameter-plane wiring) -/

/-- **REAL — the eigenvalue unit circle is the parameter-plane critical line.** Via the spectral map
`λ = lam s z`, the return's closed locus (the critical line) is exactly `‖λ‖ = 1` (the unit circle). Shipped
`closedLocus_iff_norm_one`. -/
theorem unit_circle_is_critical_line (s : ℝ) (hs : 0 < s) (z : ℂ) :
    z ∈ closedLocus returnP ↔ ‖lam s z‖ = 1 :=
  closedLocus_iff_norm_one s hs z

/-- **REAL — on-line iff eigenvalue on the unit circle (centered coordinate).** A centered parameter `z`
(`z = ρ−½`) has `z.re = 0` (i.e. `Re ρ = ½`) iff its eigenvalue `lam s z` is on the unit circle. -/
theorem centered_on_line_iff_eigenvalue_unimodular (s : ℝ) (hs : 0 < s) (z : ℂ) :
    z.re = 0 ↔ ‖lam s z‖ = 1 := by
  rw [norm_lam]
  constructor
  · intro h; rw [h, mul_zero, Real.exp_zero]
  · intro h
    have he : Real.exp (s * z.re) = Real.exp 0 := by rw [Real.exp_zero]; exact h
    rcases mul_eq_zero.mp (Real.exp_eq_exp.mp he) with h0 | hz
    · exact absurd h0 (ne_of_gt hs)
    · exact hz

/-! ## §3 — Off-line content is exterior to the construction -/

/-- **REAL — an off-line parameter's eigenvalue is OFF the unit circle.** If `z.re ≠ 0` (off the critical
line), then `‖lam s z‖ ≠ 1`: the eigenvalue is exterior to the unit circle the construction lives on — content
the flow does not produce. -/
theorem offline_eigenvalue_off_unit_circle (s : ℝ) (hs : 0 < s) (z : ℂ) (hoff : z.re ≠ 0) :
    ‖lam s z‖ ≠ 1 := by
  intro h
  exact hoff ((centered_on_line_iff_eigenvalue_unimodular s hs z).mpr h)

/-- **REAL — the verdict.** The construction's content is on the unit circle = the critical line
(`sink_spectrum_on_unit_circle`, `unit_circle_is_critical_line`); off-line content is exterior to it
(`offline_eigenvalue_off_unit_circle`). Stated together: a centered parameter is in the construction's locus
(`closedLocus returnP`, the unit circle) iff it is on the line — and off-line ⟹ outside the locus. The
construction forces its native content on-line; off-line content is exterior. -/
theorem construction_locus_is_the_line (s : ℝ) (hs : 0 < s) (z : ℂ) :
    z ∈ closedLocus returnP ↔ z.re = 0 := by
  rw [unit_circle_is_critical_line s hs z, ← centered_on_line_iff_eigenvalue_unimodular s hs z]

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `sink_spectrum_on_unit_circle` (the flow's native spectrum on the unit circle);
   `unit_circle_is_critical_line` (the eigenvalue unit circle = the parameter-plane critical line, shipped
   `closedLocus_iff_norm_one`); `centered_on_line_iff_eigenvalue_unimodular` (`z.re=0 ↔ ‖λ‖=1`);
   `offline_eigenvalue_off_unit_circle` (off-line ⟹ eigenvalue off the unit circle);
   `construction_locus_is_the_line` (the construction's locus IS the critical line).

2. **What the math adjudicated.** The flow construction lives entirely on the unit circle = the critical line;
   off-line content has its eigenvalue off that circle, exterior to the construction's spectrum. The
   construction forces its native (produced) content on-line, and off-line content is provably exterior to it.
   The source/sink views meet on this one circle.

3. **What it did NOT prove (honest).** That `ζ`'s actual zeros are all interior to the construction
   (eigenvalues on the circle). An off-line zero would be a zero of `Z_L = ζ` with eigenvalue off the circle —
   exterior content. The wiring locates the construction on-line and renders off-line exterior; whether `ζ`
   has exterior (off-line) zeros is the membership, where GPN-strong's prohibition of non-native content is
   invoked and where RH still lives. Not dressed as closed.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms sink_spectrum_on_unit_circle
#print axioms construction_locus_is_the_line
#print axioms offline_eigenvalue_off_unit_circle

end RET.Convergence.FrobFlowPhaseCircleWiring
