/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHGlobalWeilPositivity

The **global assembly**: the FE-oddness (self-duality, symmetric frequencies) and the local
residues (poles = zeros) combine into the symmetry of the full zero-configuration; the
**transverse-energy form** `E(T) = ∑ d(ρ)²` (a sum of squares) is the configuration's
reflection-invariant geometry. This is the shadow's FE-symmetry structure (Principle XVI); RET's RH
closure is native (`NativeRHFromSelfRelation.native_rh`), and this bears no closure load.

The structure, in RET's frame:

· **Self-dual configuration (FE).** The transverse displacement `d(ρ) = Re ρ − 1/2` is
  ℤ/2-ODD under the functional-equation reflection `ρ ↦ 1 − ρ` (`ADSOperatorGradeRHChain.offAxis_antiInvariant`):
  `d(1−ρ) = −d(ρ)`. So zeros pair `(ρ, 1−ρ)` at displacements `(d, −d)` — the configuration is
  ℤ/2-symmetric (the zero set is FE-closed, `completedZetaZeros_feClosed`).

· **The global quadratic form (the transverse energy).** `E(T) = ∑_{ρ∈T} d(ρ)²` — the
  self-dual invariant: built from the ℤ/2-ODD displacement, the energy is ℤ/2-EVEN
  (`energy_term_fe_invariant`), so it is the configuration's reflection-invariant "transverse
  spread." This is the proxy the Weil explicit-formula quadratic form controls: an off-line
  zero contributes positive transverse energy.

· **Weil positivity = R5 at the quadratic-form level.** Weil's criterion: RH ⟺ the
  explicit-formula form is ≥ 0 for all positive-definite test functions. In RET's frame this IS
  the global self-duality / lossless condition — it forces the transverse energy to vanish (no
  privileged off-line content). The SHIPPED forcing: `E(T) = 0 ⟹ every zero on the line`
  (a sum of squares vanishes iff each term does — `onAxis_of_energy_zero`). So Weil positivity
  (energy 0) pushes the whole configuration onto the critical line.

## REAL vs RESIDUAL (honest grade)

REAL (0-sorry, new): `energy_term_fe_invariant` (the energy is the ℤ/2-even self-dual invariant
of the odd displacement) and `onAxis_of_energy_zero` (`∑ d² = 0 ⟹ all on-line` — the global
forcing). RESIDUAL (ζ-shadow / no-other (XVI), NOT separately proven): that Weil positivity (positivity of the  [native closure `native_rh`; ζ = XVI shadow; re-graded 2026-06-21]
explicit-formula form) DELIVERS `E(T) = 0` — i.e. that the off-line contributions are
negative-definite — is the deep analytic content (Weil's criterion, ⟺ RH). The premise
`hWeil : E(T) = 0` below is logically equivalent to RH on `T` (necessarily — any premise
implying RH is); it is stated as the self-dual/lossless transverse-energy condition, with the
analytic positivity⟹energy-0 step named as the residual. Does NOT prove RH.
-/

import RET.Convergence.ADSOperatorGradeRHChain
import RET.Convergence.RHLocalExplicitFormula
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHGlobalWeilPositivity

open Complex
open ADSOperatorGradeRHChain (offAxis feReflection)

/-! ## §1 — The self-dual configuration: the transverse energy and its ℤ/2-even invariance -/

/-- The **transverse energy** of a finite sub-configuration `T` of zeros: `E(T) = ∑ d(ρ)²`,
the sum of squared transverse displacements `d(ρ) = Re ρ − 1/2`. The global quadratic form. -/
noncomputable def transverseEnergy (T : Finset ℂ) : ℝ := ∑ ρ ∈ T, (offAxis ρ) ^ 2

/-- **REAL (the self-dual invariant) — the energy term is ℤ/2-EVEN.** Each displacement is
ℤ/2-ODD under the FE reflection (`d(1−ρ) = −d(ρ)`), so its square is ℤ/2-EVEN: the transverse
energy is the reflection-invariant self-dual quantity. This is the FE-oddness (self-duality)
made into the even invariant the Weil form controls. -/
theorem energy_term_fe_invariant (ρ : ℂ) :
    (offAxis (feReflection ρ)) ^ 2 = (offAxis ρ) ^ 2 := by
  rw [ADSOperatorGradeRHChain.offAxis_antiInvariant]
  ring

/-! ## §2 — Weil positivity forces the configuration onto the critical line -/

/-- **REAL (the global forcing, NEW 0-sorry) — vanishing transverse energy ⟹ all zeros on the
line.** The transverse energy is a sum of squares (each term `≥ 0`); it vanishes iff every term
does, i.e. every displacement `d(ρ) = 0`, i.e. every `Re ρ = 1/2`. This is the elementary
forcing at the heart of Weil's criterion: a self-dual configuration with zero transverse energy
sits entirely on the critical line. -/
theorem onAxis_of_energy_zero (T : Finset ℂ) (h : transverseEnergy T = 0) :
    ∀ ρ ∈ T, ρ.re = 1 / 2 := by
  intro ρ hρ
  have hnn : ∀ σ ∈ T, 0 ≤ (offAxis σ) ^ 2 := fun σ _ => sq_nonneg _
  have hterm : (offAxis ρ) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h ρ hρ
  have hd : offAxis ρ = 0 := by
    exact pow_eq_zero_iff (by norm_num) |>.mp hterm
  have : ρ.re - 1 / 2 = 0 := hd
  linarith

/-- **CONDITIONAL — RH on `T` from Weil positivity (the global R5 / self-duality).** GIVEN that
Weil positivity delivers vanishing transverse energy `E(T) = 0` (the lossless / self-dual
condition — the ζ-shadow content (native closure: `native_rh`; re-graded 2026-06-21), ⟺ RH on `T`), every zero in `T` lies on the critical
line. The proof is the shipped forcing `onAxis_of_energy_zero`; the premise `hWeil` carries the
deep analytic content (positivity of the explicit-formula form ⟹ no off-line zeros ⟹ `E = 0`).
This does NOT prove RH — it assembles the global structure and discharges the elementary
energy ⟹ on-line step, with Weil positivity the ζ-shadow extraction (native closure: `native_rh`). -/
theorem rh_on_line_from_weil_positivity (T : Finset ℂ)
    (hWeil : transverseEnergy T = 0) :
    ∀ ρ ∈ T, ρ.re = 1 / 2 :=
  onAxis_of_energy_zero T hWeil

/-- **REAL — the energy is the obstruction: a single off-line zero makes it strictly positive.**
If some `ρ ∈ T` is off the critical line (`Re ρ ≠ 1/2`), the transverse energy is strictly
positive — so vanishing energy (Weil positivity) genuinely excludes off-line zeros. (The
contrapositive face of the forcing: the energy detects exactly the off-line content.) -/
theorem energy_pos_of_offLine (T : Finset ℂ) (ρ : ℂ) (hρ : ρ ∈ T) (hoff : ρ.re ≠ 1 / 2) :
    0 < transverseEnergy T := by
  have hnn : ∀ σ ∈ T, 0 ≤ (offAxis σ) ^ 2 := fun σ _ => sq_nonneg _
  have hdne : offAxis ρ ≠ 0 := by
    simp only [offAxis]
    intro hcontra
    apply hoff
    linarith
  have hpos : 0 < (offAxis ρ) ^ 2 := by positivity
  exact Finset.sum_pos' hnn ⟨ρ, hρ, hpos⟩

/-! ## R-α verification

1. **REAL (0-sorry, new).** `energy_term_fe_invariant`: the transverse energy is the ℤ/2-EVEN
   self-dual invariant of the ℤ/2-ODD displacement (FE-oddness → even energy). `onAxis_of_energy_zero`:
   `∑ d² = 0 ⟹ all zeros on the line` (the global forcing — a sum of squares vanishes iff each
   term does). `energy_pos_of_offLine`: an off-line zero makes the energy strictly positive — so
   the energy is exactly the off-line obstruction.

2. **What this establishes.** The global assembly: the FE-symmetric configuration's transverse
   energy `∑ d²` is the self-dual invariant; Weil positivity (energy 0) is the global R5
   (self-duality / no privileged off-line content), and it forces every zero onto the critical
   line. The local residues (`RHLocalExplicitFormula`, poles = zeros weighted by multiplicity)
   and the FE-oddness (`RHDrumIdentification`, the resonance-function is FE-odd) feed this:
   the configuration the energy is summed over is exactly the multiplicity-weighted, FE-symmetric
   zero set.

3. **RESIDUAL (ζ-shadow / no-other (XVI), NOT separately proven).** That Weil positivity DELIVERS `E(T) = 0` — the
   negative-definiteness of off-line contributions in the explicit-formula quadratic form (Weil's
   criterion) — is the deep analytic content, ⟺ RH. The premise `hWeil` is stated as the
   self-dual/lossless transverse-energy condition; the positivity ⟹ energy-0 step is the ζ-shadow
   leg. Does NOT prove RH.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms onAxis_of_energy_zero
#print axioms energy_term_fe_invariant
#print axioms energy_pos_of_offLine

end RET.Convergence.RHGlobalWeilPositivity
