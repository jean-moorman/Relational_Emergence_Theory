/-
Copyright (c) 2026 RET program. GPL-3.0.

# EulerFormulaReturnAndDiscriminant — the return multiplier as ONE exponential,
  and √5 as the half-turn's contribution to the branch discriminant

## §1 — Euler's formula proper: one exponential, two slots

`YangMillsGapAsSpacing` splits the closure across two coordinate theorems — `closure_scales_radial`
(the real part scales by `φ²`) and `closure_preserves_spectral` (the imaginary part is preserved,
proved `rfl`). Those are the two faces of a single object:

  `returnMultiplier ℓ θ = exp (ℓ + θ·i)`

whose **real slot carries generation** (the radial/scale face: modulus `e^ℓ`) and whose **imaginary
slot carries closure** (the spectral/winding face: phase `θ`). Euler's formula
(`returnMultiplier_euler`) is exactly the statement that these are one map, and it is why
`closure_preserves_spectral` holds: the closure's spectral action is a *full* winding `θ = 2π`,
whose phase factor is `1`.

Three evaluations, one object:

  * `full_closure`  : `exp(2 log φ + 2πi) = φ²`  — generation retained, winding closed
  * `half_closure`  : `exp(log φ + πi)   = −φ`   — the half-return, both slots halved
  * `euler_identity`: `exp(0 + πi) + 1   =  0`   — the ungenerated half-return: the ambient

Euler's identity is the return multiplier with the generative slot emptied.

## §2 — Where `√5` comes from: the half-turn opens the branch discriminant

A return with trace `t` and orientation `d` has branch discriminant `t² − 4d`, and its two branches
are `(t ± √(t²−4d))/2`. The orientation enters **only** through `−4d` — i.e. through the half-turn
value `d = e^{iπ} = −1` (`OrientationBinaryAndSystoleDoubling.halfTurn_eq_orient`). At the identity
trace `t = 1` (the two branches sum to the terminal `1` — `phi_add_psi`):

  * **without** the half-turn (`d = +1`): `1 − 4 = −3 < 0` — **elliptic**. No real branches, spectral
    radius `1`, no expansion: a pure rotation, trivial structure, no generation
    (`discriminant_without_halfTurn`).
  * **with** the half-turn (`d = −1`): `1 + 4 = 5 > 0` — **hyperbolic**. Real branches `φ`, `ψ`,
    spectral radius `φ > 1`: generation (`discriminant_with_halfTurn`).

So `√5` is not an input. It is `√(t² − 4d)` at `(t,d) = (identity, half-turn) = (1, −1)`, and the
`+4` is precisely `−4·e^{iπ}` — the half-turn's contribution. Equivalently `√5 = φ − ψ`
(`sqrt5_is_branch_separation`): **`√5` is the separation between the two branches of the
half-return**, which is the dim-2 (two-branch) content the bridge aspect of the trinary carries —
simultaneously the composition of the two roots into the quadratic and the regularizer that makes
the eigenvalues real.

## §3 — What this bears on: `GenerativeRateForcedEndToEnd`'s Premise A

That module forces `2 log φ` as the minimal generative entropy, but *given* **Premise A** — "the
generative dynamics is a hyperbolic **det-1** automorphism with integer-forced **trace `t ≥ 3`**" —
which it flags honestly as an open substrate premise, not a theorem. Both halves of Premise A are
the *square* of the half-return, computed here:

  `trace_sq_identity`        : `tr(M²) = (tr M)² − 2·det M`
  `trace_three_from_halfTurn`: `tr(Mφ²) = 1² − 2·(−1) = 3`
  `det_one_from_halfTurn`    : `det(Mφ²) = (−1)² = 1`

So `det = 1` and `trace = 3` are not assumptions about the generative dynamics; they are what
`(trace, det) = (1, −1)` becomes on squaring — the orientation closure of
`OrientationBinaryAndSystoleDoubling`. And `t = 1` is itself the minimal *generative* trace in the
half-turn sector: `t = 0` gives spectral radius exactly `1` (an involution — no expansion, entropy
`0`, `trace_zero_not_generative`), while `t = 1` gives `φ > 1` (`trace_one_generative`).

## Verification

0-sorry, standard trio, no `native_decide`.

`(1,−1)` squares to `(3,+1)`, `t = 0` is non-generative, and the discriminant `5` is the half-turn's
contribution — so the arena's `det = 1` and integer trace `t ≥ 3` are the
half-return's square, computed here rather than supplied.
-/

import RET.Convergence.OrientationBinaryAndSystoleDoubling
import RET.Convergence.GPNStrongSpectralReturnRealization
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

namespace RET.Convergence.EulerFormulaReturnAndDiscriminant

open RET.Convergence.GL2ZMobiusOrbits

/-! ## §1 — Euler's formula proper: the return multiplier is ONE exponential -/

/-- The **return multiplier**: one exponential whose **real slot** `ℓ` carries generation (the
radial/scale face) and whose **imaginary slot** `θ` carries closure (the spectral/winding face). -/
noncomputable def returnMultiplier (ℓ θ : ℝ) : ℂ :=
  Complex.exp ((ℓ : ℂ) + (θ : ℂ) * Complex.I)

/-- **Euler's formula.** The return multiplier factors into a modulus carrying the
generation and a phase carrying the closure: `exp(ℓ + iθ) = e^ℓ·(cos θ + i sin θ)`. The radial and
spectral faces of the closure are one map, not two coordinate facts. -/
theorem returnMultiplier_euler (ℓ θ : ℝ) :
    returnMultiplier ℓ θ = (Real.exp ℓ : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) := by
  unfold returnMultiplier
  rw [Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp]

/-- **the real slot IS the generation**: the modulus is `e^ℓ`, independent of the winding. -/
theorem returnMultiplier_modulus (ℓ θ : ℝ) : ‖returnMultiplier ℓ θ‖ = Real.exp ℓ := by
  unfold returnMultiplier
  rw [Complex.norm_exp]
  simp

/-- **the imaginary slot IS the closure**: an ungenerated multiplier (`ℓ = 0`) has modulus
`1` — pure winding, no scaling. This is the `λ = 0` unitary face of `spiralFlow`. -/
theorem ungenerated_is_pure_winding (θ : ℝ) : ‖returnMultiplier 0 θ‖ = 1 := by
  rw [returnMultiplier_modulus]; simp

/-! ### The three evaluations of the one object -/

/-- **the FULL closure**: `exp(2 log φ + 2πi) = φ²`. The generative slot retains the
systole's multiplier; the spectral slot completes one winding, whose phase factor is `1`. This is
*why* `YangMillsGapAsSpacing.closure_preserves_spectral` holds. -/
theorem full_closure :
    returnMultiplier (2 * Real.log Real.goldenRatio) (2 * Real.pi)
      = ((Real.goldenRatio ^ 2 : ℝ) : ℂ) := by
  have hgp : (0 : ℝ) < Real.goldenRatio := by
    have := Real.one_lt_goldenRatio; linarith
  unfold returnMultiplier
  rw [Complex.exp_add]
  have hspec : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast
    exact Complex.exp_two_pi_mul_I
  rw [hspec, mul_one, ← Complex.ofReal_exp]
  congr 1
  rw [show 2 * Real.log Real.goldenRatio = Real.log (Real.goldenRatio ^ 2) by
        rw [Real.log_pow]; push_cast; ring]
  exact Real.exp_log (by positivity)

/-- **the HALF closure**: `exp(log φ + πi) = −φ`. Both slots halved: the generative slot
gives `φ` (the half-return's multiplier), the spectral slot gives the half-turn `e^{iπ} = −1`. -/
theorem half_closure :
    returnMultiplier (Real.log Real.goldenRatio) Real.pi = -((Real.goldenRatio : ℝ) : ℂ) := by
  unfold returnMultiplier
  have hgp : (0 : ℝ) < Real.goldenRatio := by
    have := Real.one_lt_goldenRatio; linarith
  rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log hgp]
  ring

/-- **Euler's identity**: the return multiplier with the generative slot **emptied**
(`ℓ = 0`) and the spectral slot at the half-turn returns the ambient. -/
theorem euler_identity : returnMultiplier 0 Real.pi + 1 = 0 := by
  unfold returnMultiplier
  rw [show ((0 : ℝ) : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) * Complex.I by
    push_cast; ring]
  rw [Complex.exp_pi_mul_I]
  ring

/-! ## §2 — The branch discriminant: `√5` is the half-turn's contribution -/

/-- The **branch discriminant** of a return with trace `t` and orientation `d`: the two branches
are `(t ± √(t²−4d))/2`. The orientation enters only through `−4d`. -/
def branchDiscriminant (t d : ℝ) : ℝ := t ^ 2 - 4 * d

/-- **in the half-turn sector the discriminant is `t² + 4`**: the orientation reversal
contributes `−4·(−1) = +4`, always opening the branches. -/
theorem discriminant_at_halfTurn (t : ℝ) : branchDiscriminant t (-1) = t ^ 2 + 4 := by
  unfold branchDiscriminant; ring

/-- **WITH the half-turn, at the identity trace, the discriminant is `5`.** -/
theorem discriminant_with_halfTurn : branchDiscriminant 1 (-1) = 5 := by
  unfold branchDiscriminant; norm_num

/-- **WITHOUT the half-turn, at the same trace, the discriminant is NEGATIVE.** `1 − 4 = −3`:
elliptic — no real branches, no expansion, no generation. The half-turn is exactly what makes the
return generative rather than a pure rotation. -/
theorem discriminant_without_halfTurn : branchDiscriminant 1 1 < 0 := by
  unfold branchDiscriminant; norm_num

/-- **`√5` IS the branch separation** `φ − ψ` of the half-return. -/
theorem sqrt5_is_branch_separation : phi - psi = Real.sqrt 5 := by
  unfold phi psi
  have h : Real.sqrt 5 = Real.sqrt 5 := rfl
  ring_nf

/-- **the branch separation is the square root of the discriminant.** -/
theorem branch_separation_sq :
    (phi - psi) ^ 2 = branchDiscriminant (phi + psi) (phi * psi) := by
  unfold branchDiscriminant; ring

/-- **the half-return's own `(trace, det)` is `(1, −1)`**, i.e. `(identity, half-turn)`:
the branches sum to the terminal `1` and multiply to `e^{iπ} = −1`. -/
theorem halfReturn_trace_det_is_identity_halfTurn :
    phi + psi = 1 ∧ phi * psi = -1 :=
  ⟨phi_add_psi, phi_mul_psi⟩

/-! ## §3 — `t = 1` is the minimal GENERATIVE trace in the half-turn sector -/

/-- The larger branch at trace `t`, orientation `d`. -/
noncomputable def branch (t d : ℝ) : ℝ := (t + Real.sqrt (branchDiscriminant t d)) / 2

/-- **trace `0` is NOT generative**: at the half-turn its larger branch is exactly `1` —
an involution, spectral radius `1`, entropy `0`. No expansion. -/
theorem trace_zero_not_generative : branch 0 (-1) = 1 := by
  unfold branch
  rw [discriminant_at_halfTurn,
      show (0:ℝ) ^ 2 + 4 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

/-- **trace `1` IS generative**: its larger branch is `φ > 1`. -/
theorem trace_one_generative : branch 1 (-1) = phi ∧ 1 < branch 1 (-1) := by
  have hb : branch 1 (-1) = phi := by
    unfold branch phi
    rw [discriminant_with_halfTurn]
  exact ⟨hb, by rw [hb]; exact one_lt_phi⟩

/-- **`φ` is the MINIMAL generative branch in the half-turn sector.** For every trace
`t ≥ 1` the larger branch is at least `φ`, so `t = 1` is not merely a checked point: it is the
minimum. (Mirror of `GenerativeRateMinimality.eigenvalue_ge_phiSq`, which is the same minimality
in the `det = +1` sector — and that sector's minimum `φ²` is this one squared.) -/
theorem branch_ge_phi_of_one_le (t : ℝ) (ht : 1 ≤ t) : phi ≤ branch t (-1) := by
  unfold branch phi
  rw [discriminant_at_halfTurn]
  have h5 : Real.sqrt 5 ≤ Real.sqrt (t ^ 2 + 4) := by
    apply Real.sqrt_le_sqrt; nlinarith
  linarith

/-! ## §4 — Premise A's `(det = 1, trace ≥ 3)` is the SQUARE of `(1, −1)` -/

/-- **the trace of a square**: `tr(M²) = (tr M)² − 2·det M` for `2×2` matrices. -/
theorem trace_sq_identity (M : Mat) :
    Matrix.trace (M ^ 2) = (Matrix.trace M) ^ 2 - 2 * Matrix.det M := by
  rw [pow_two]
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- **trace `3` is DERIVED from `(1, −1)`**: `1² − 2·(−1) = 3`. Premise A's integer-forced
trace is the square of the half-return's identity trace, with the `+2` supplied by the half-turn. -/
theorem trace_three_from_halfTurn : Matrix.trace (Mφ ^ 2) = 3 := by
  rw [trace_sq_identity, trace_Mφ, det_Mφ]; norm_num

/-- **det `1` is DERIVED from `(1, −1)`**: `(−1)² = 1`. Premise A's `SL₂` restriction is the
orientation closure of the half-return. -/
theorem det_one_from_halfTurn : Matrix.det (Mφ ^ 2) = 1 := by
  rw [Matrix.det_pow, det_Mφ]; norm_num

/-- **and the squared discriminant is the SAME `5`.** `(3,+1)` and `(1,−1)` are two
orientation sectors of one real-quadratic content — the `√5` is not re-introduced on squaring. -/
theorem squared_sector_same_discriminant :
    branchDiscriminant 3 1 = 5 ∧ branchDiscriminant 1 (-1) = 5 := by
  constructor <;> (unfold branchDiscriminant; norm_num)

/-! ## §5 — Capstone -/

/-- **Euler's formula is the return multiplier; `√5` is the half-turn's contribution to it.**

* the return multiplier is ONE exponential — real slot = generation, imaginary slot = closure
  (`returnMultiplier_euler`, `returnMultiplier_modulus`);
* its three evaluations are the full closure `φ²`, the half closure `−φ`, and — with the
  generative slot emptied — Euler's identity `e^{iπ} + 1 = 0`;
* the orientation enters the branch discriminant only as `−4d`, so the half-turn `d = −1` is
  exactly what carries `1 − 4 = −3` (elliptic, no generation) to `1 + 4 = 5` (hyperbolic,
  generation) — `√5 = φ − ψ`, the branch separation;
* `t = 0` is non-generative and `t = 1` gives `φ`, so `(1,−1)` is the minimal generative sector;
* Premise A's `(det = 1, trace = 3)` is that sector squared, same discriminant `5`. -/
theorem euler_formula_return_and_discriminant :
    (∀ ℓ θ : ℝ, returnMultiplier ℓ θ
        = (Real.exp ℓ : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I)) ∧
    (∀ ℓ θ : ℝ, ‖returnMultiplier ℓ θ‖ = Real.exp ℓ) ∧
    (returnMultiplier (2 * Real.log Real.goldenRatio) (2 * Real.pi)
        = ((Real.goldenRatio ^ 2 : ℝ) : ℂ)) ∧
    (returnMultiplier (Real.log Real.goldenRatio) Real.pi = -((Real.goldenRatio : ℝ) : ℂ)) ∧
    (returnMultiplier 0 Real.pi + 1 = 0) ∧
    (branchDiscriminant 1 1 < 0 ∧ branchDiscriminant 1 (-1) = 5) ∧
    (phi - psi = Real.sqrt 5) ∧
    (branch 0 (-1) = 1 ∧ branch 1 (-1) = phi) ∧
    (Matrix.trace (Mφ ^ 2) = 3 ∧ Matrix.det (Mφ ^ 2) = 1) :=
  ⟨returnMultiplier_euler, returnMultiplier_modulus, full_closure, half_closure, euler_identity,
   ⟨discriminant_without_halfTurn, discriminant_with_halfTurn⟩, sqrt5_is_branch_separation,
   ⟨trace_zero_not_generative, trace_one_generative.1⟩,
   ⟨trace_three_from_halfTurn, det_one_from_halfTurn⟩⟩

/-! ## Axiom footprint -/

#print axioms euler_formula_return_and_discriminant
#print axioms returnMultiplier_euler
#print axioms full_closure
#print axioms half_closure
#print axioms euler_identity
#print axioms discriminant_without_halfTurn
#print axioms sqrt5_is_branch_separation
#print axioms trace_three_from_halfTurn
#print axioms trace_zero_not_generative
#print axioms branch_ge_phi_of_one_le

end RET.Convergence.EulerFormulaReturnAndDiscriminant
