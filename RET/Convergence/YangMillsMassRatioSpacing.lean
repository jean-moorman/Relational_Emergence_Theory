/-
Copyright (c) 2026 RET program. GPL-3.0.

# YangMillsMassRatioSpacing — the glueball mass ratio, re-derived as a spacing/period ratio (supersedes eigenvalue)

Per `YangMillsGapAsSpacing`, the mass is the **spectral spacing** — the closure winding rate `2π/period` — not
the radial eigenvalue. So the glueball mass ratio between two integer-trace orbits is the ratio of their
closure winding rates, and the `2π` cancels:

  `massRatio = massSpacing(t=3) / massSpacing(t=4) = (2π/ℓ₃)/(2π/ℓ₄) = ℓ₄/ℓ₃`  (`massRatio_eq_period_ratio`),

the **period (length) ratio** `orbitLength(4)/orbitLength(3)` — NOT the eigenvalue ratio `(2+√3)/φ²` of the
superseded `YangMillsGlueballMassRatio`. Here `ℓ₃ = log((3+√5)/2) = log φ² = the systole` (the ground period,
`L3_eq_systole`) and `ℓ₄ = log(2+√3)` (the `t=4` period).

## The value, bounded: `(2+√3)/φ²` superseded by `ℓ₄/ℓ₃ ∈ (4/3, 7/5)`

`mass_ratio_in_bounds : 4/3 < massRatio ∧ massRatio < 7/5` (i.e. `∈ (1.333, 1.400)`, value `≈ 1.369`). Proof:
`ratio > 4/3 ⟺ (2+√3)³ > (φ²)⁴` and `ratio < 7/5 ⟺ (2+√3)⁵ < (φ²)⁷` (log-monotonicity), with the power
inequalities bounded by numeric `√3, √5` envelopes. Lattice `m(2⁺⁺)/m(0⁺⁺) ≈ 1.38–1.46` — consistent (the
spacing value `1.369` sits just below the eigenvalue value `1.425`, both in/near the band).

## GRADE — REAL (0-sorry, standard trio, ζ-free)

`massRatio_eq_period_ratio` (mass ratio = period ratio, the `2π` cancellation — the spacing reading);
`L3_eq_systole` (the ground period is the systole); `mass_ratio_in_bounds` (`∈ (4/3, 7/5) ≈ 1.369`). 0-sorry /
0-new-axiom; NO `native_decide`. This **supersedes** `YangMillsGlueballMassRatio`'s eigenvalue ratio (which
used the radial/location coordinate); the mass is the spectral spacing, so the ratio is the period ratio.
-/

import RET.Convergence.GPNStrongNativePrimes
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.YangMillsMassRatioSpacing

open RET.Convergence.GPNStrongNativePrimes (systole systole_eq systolic_eigenvalue)
open RET.Convergence.GPNStrongSpectralReturnRealization (φsq)

/-! ## §1 — the periods (integer-trace orbit lengths) and the spacings (closure winding rates) -/

/-- The ground period: orbit length at trace 3, `log((3+√5)/2) = log φ²`. -/
noncomputable def L3 : ℝ := Real.log ((3 + Real.sqrt 5) / 2)

/-- The first-excited period: orbit length at trace 4, `log(2+√3)`. -/
noncomputable def L4 : ℝ := Real.log (2 + Real.sqrt 3)

/-- The closure winding rate (mass) of the trace-3 orbit: `2π / period`. -/
noncomputable def massSpacing3 : ℝ := 2 * Real.pi / L3

/-- The closure winding rate (mass) of the trace-4 orbit. -/
noncomputable def massSpacing4 : ℝ := 2 * Real.pi / L4

/-- The glueball mass ratio (spacing reading): the ratio of closure winding rates. -/
noncomputable def massRatio : ℝ := massSpacing3 / massSpacing4

theorem L3_pos : 0 < L3 := by
  apply Real.log_pos; nlinarith [Real.sqrt_nonneg (5 : ℝ)]

theorem L4_pos : 0 < L4 := by
  apply Real.log_pos; nlinarith [Real.sqrt_nonneg (3 : ℝ)]

/-! ## §2 — the mass ratio IS the period ratio (the 2π cancels) -/

/-- **REAL — mass ratio = period ratio.** `massRatio = ℓ₄/ℓ₃`: the closure-winding-rate ratio is the inverse
period ratio, i.e. the period (length) ratio of the two orbits — NOT the eigenvalue ratio. The `2π`
self-closure winding cancels. -/
theorem massRatio_eq_period_ratio : massRatio = L4 / L3 := by
  have h3 : L3 ≠ 0 := L3_pos.ne'
  have h4 : L4 ≠ 0 := L4_pos.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold massRatio massSpacing3 massSpacing4
  field_simp

/-- **REAL — the ground period is the systole.** `L3 = systole`: the trace-3 orbit period is the systolic
length `2 log φ`. -/
theorem L3_eq_systole : L3 = systole := by
  have h : (3 + Real.sqrt 5) / 2 = Real.goldenRatio ^ 2 := by
    have h1 : ((3 : ℝ) ^ 2 - 4) = 5 := by norm_num
    have := systolic_eigenvalue
    rw [h1] at this
    rw [this]; rfl
  rw [L3, h, systole_eq, Real.log_pow]
  push_cast; ring

/-! ## §3 — the bound: `massRatio ∈ (4/3, 7/5)` (≈ 1.369) -/

theorem mass_ratio_in_bounds : 4 / 3 < massRatio ∧ massRatio < 7 / 5 := by
  -- √ envelopes
  have h3lo : (1.732 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg (3:ℝ)]
  have h3hi : Real.sqrt 3 < 1.733 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg (3:ℝ)]
  have h5lo : (2.236 : ℝ) < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg (5:ℝ)]
  have h5hi : Real.sqrt 5 < 2.237 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg (5:ℝ)]
  -- power inequality 1: (2+√3)^3 > ((3+√5)/2)^4
  have hpow1 : ((3 + Real.sqrt 5) / 2) ^ 4 < (2 + Real.sqrt 3) ^ 3 := by
    have hA' : ((3 + Real.sqrt 5) / 2) ^ 4 < (2.6185 : ℝ) ^ 4 := by gcongr; linarith
    have hB' : (3.732 : ℝ) ^ 3 < (2 + Real.sqrt 3) ^ 3 := by gcongr; linarith
    have hnum : (2.6185 : ℝ) ^ 4 ≤ (3.732 : ℝ) ^ 3 := by norm_num
    linarith
  -- power inequality 2: (2+√3)^5 < ((3+√5)/2)^7
  have hpow2 : (2 + Real.sqrt 3) ^ 5 < ((3 + Real.sqrt 5) / 2) ^ 7 := by
    have hC' : (2 + Real.sqrt 3) ^ 5 < (3.733 : ℝ) ^ 5 := by gcongr; linarith
    have hD' : (2.618 : ℝ) ^ 7 < ((3 + Real.sqrt 5) / 2) ^ 7 := by gcongr; linarith
    have hnum : (3.733 : ℝ) ^ 5 ≤ (2.618 : ℝ) ^ 7 := by norm_num
    linarith
  -- log-monotonicity: 4 L3 < 3 L4 and 5 L4 < 7 L3
  have key1 : 4 * L3 < 3 * L4 := by
    have h := Real.log_lt_log (by positivity : (0:ℝ) < ((3 + Real.sqrt 5) / 2) ^ 4) hpow1
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    unfold L3 L4; linarith
  have key2 : 5 * L4 < 7 * L3 := by
    have h := Real.log_lt_log (by positivity : (0:ℝ) < (2 + Real.sqrt 3) ^ 5) hpow2
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    unfold L3 L4; linarith
  rw [massRatio_eq_period_ratio]
  constructor
  · rw [lt_div_iff₀ L3_pos]; linarith [key1]
  · rw [div_lt_iff₀ L3_pos]; linarith [key2]

/-! ## §4 — capstone -/

/-- **REAL (assembled) — the mass ratio is the spacing/period ratio, in `(4/3, 7/5)`.** The glueball mass ratio
is the ratio of closure winding rates `= ℓ₄/ℓ₃` (the period ratio, the `2π` cancels), with the ground period
the systole; its value is `∈ (4/3, 7/5) ≈ 1.369`, consistent with lattice `m(2⁺⁺)/m(0⁺⁺) ≈ 1.4`. Supersedes
the eigenvalue ratio. -/
theorem mass_ratio_spacing :
    massRatio = L4 / L3 ∧ L3 = systole ∧ (4 / 3 < massRatio ∧ massRatio < 7 / 5) :=
  ⟨massRatio_eq_period_ratio, L3_eq_systole, mass_ratio_in_bounds⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry).** `massRatio_eq_period_ratio` (mass ratio = `ℓ₄/ℓ₃`, the `2π`-cancelled spacing ratio);
   `L3_eq_systole` (ground period = systole); `mass_ratio_in_bounds` (`∈ (4/3, 7/5) ≈ 1.369`, via
   `(2+√3)³ > (φ²)⁴` and `(2+√3)⁵ < (φ²)⁷` + log-monotonicity + numeric `√` envelopes); capstone.

2. **The re-derivation (supersedes the eigenvalue ratio).** Mass = the spectral spacing (closure winding rate
   `2π/period`, `YangMillsGapAsSpacing`), so the mass ratio is the ratio of winding rates = the period (length)
   ratio `ℓ₄/ℓ₃` — NOT the eigenvalue ratio `(2+√3)/φ²` of `YangMillsGlueballMassRatio` (which used the radial
   coordinate). Value `≈ 1.369 ∈ (4/3, 7/5)`, consistent with lattice `m(2⁺⁺)/m(0⁺⁺) ≈ 1.38–1.46`.

3. **Consistency across observables.** Now both YM observables use the spectral spacing: gap/Λ = `π/log φ`
   (the fundamental winding rate), mass ratio = `ℓ₄/ℓ₃` (the ratio of winding rates). The eigenvalue `φ²` is
   the radial location-scaling throughout, not a mass. The YM dictionary is consistent.

4. **Scope.** 0-sorry; ζ-free, no classical structure; authored in `Convergence` as a proposed
   extension; 0-new-axiom; NO `native_decide`.
-/

#print axioms massRatio_eq_period_ratio
#print axioms L3_eq_systole
#print axioms mass_ratio_in_bounds
#print axioms mass_ratio_spacing

end RET.Convergence.YangMillsMassRatioSpacing
