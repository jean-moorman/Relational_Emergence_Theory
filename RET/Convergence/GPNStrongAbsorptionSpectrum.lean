/-
Copyright (c) 2026 RET program. GPL-3.0.

# GPNStrongAbsorptionSpectrum — the contraction's absorption spectrum as the resonance content

The native zeros are not "where ζ vanishes" but the **absorption / scattering spectrum of the return-flow
contraction** (`RHCreationSlotCokernel`). This module constructs that spectrum natively and exhibits it as
the **resonance content**, identifying the absorption resonances with the native primitive-orbit lengths
(`GPNStrongNativePrimes`) via the single-orbit Selberg/Poisson trace duality.

## The construction

The return flow's contraction, per primitive orbit of length `ℓ`, has transfer weight
`transferWeight ℓ s = exp(−sℓ)`:

  * `transfer_isContraction` — for `Re(sℓ) > 0` the weight has modulus `< 1`: a genuine contraction (the
    interior, absorption/escape);
  * the **absorption resonances** are its boundary, where the weight returns to modulus 1
    (`IsAbsorptionResonance ℓ s := transferWeight ℓ s = 1`);
  * `resonance_iff` — the resonances are exactly the lattice **dual to the orbit length**: `sℓ ∈ 2πi·ℤ`.
    This is the native Selberg trace duality — the geometric datum `ℓ` *determines* the spectral
    (resonance) datum;
  * `systolicResonance` + `systolicResonance_is_resonance` — the systolic absorption spectrum, the
    resonance lattice dual to the systole `2 log φ` (spacing `π / log φ`);
  * `systolic_trace_duality` — `(spacing) · (length) = 2π`: the geometric length and the spectral resonance
    spacing are Fourier/Poisson dual.

So the absorption spectrum IS the contraction's resonance content, and the resonances are identified with
the native orbit lengths via the trace duality. The on-circle locus (`Re = ½`) is forced separately
(`GPNStrongSpectralReturnRealization.outC_fixed_iff`, since `φ² ≠ 1`), so the native zeros sit at
`{½ + i·(resonance height)}`.

## GRADE — REAL for the native content; the ζ-identification is the EXPLICIT open

REAL (0-sorry, standard trio): the contraction (`transfer_isContraction`), the absorption resonances and
their duality to the orbit lengths (`resonance_iff`, `systolicResonance_is_resonance`,
`systolic_trace_duality`). This is RET's **native** resonance content — ζ-free, determined by RET's own
orbit-length spectrum.

OPEN (stated, not smuggled): (i) the **full** multi-orbit absorption spectrum (all primitive orbits, not
just the systole) — the full Selberg trace sum; (ii) the **arithmetic identification** that this native
resonance spectrum coincides with `{ρ : ζ(ρ) = 0}` (the `spectrumEqualsZetaZeros` `Unit`). The on-circle
LOCUS is forced; the SPECTRUM CONTENT (which resonances, and = ζ's zeros) is open. The identification (ii)
is equivalent to RH (`RETContentBridges.convergence_iff_RH`) and unproved; RH is open. No `riemannZeta` in
any theorem here. 0-sorry / 0-new-axiom; NO `native_decide`.
-/

import RET.Convergence.GPNStrongNativePrimes
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.GPNStrongAbsorptionSpectrum

open RET.Convergence.GPNStrongNativePrimes (systole systole_eq one_lt_goldenRatio)

/-! ## §1 — the contraction's transfer weight -/

/-- The return-flow contraction's transfer weight for a primitive orbit of length `ℓ` at spectral
parameter `s`: `exp(−sℓ)`. -/
noncomputable def transferWeight (ℓ s : ℂ) : ℂ := Complex.exp (-(s * ℓ))

/-- **REAL — a genuine contraction.** When `Re(sℓ) > 0`, the transfer weight has modulus `< 1`: the
interior (absorption / escape) of the return contraction. -/
theorem transfer_isContraction (ℓ s : ℂ) (h : 0 < (s * ℓ).re) :
    ‖transferWeight ℓ s‖ < 1 := by
  unfold transferWeight
  rw [Complex.norm_exp, Real.exp_lt_one_iff, Complex.neg_re]
  linarith

/-! ## §2 — the absorption resonances are the lattice dual to the orbit length -/

/-- The **absorption resonances**: the boundary of the contraction, where the transfer weight returns to
modulus 1. -/
def IsAbsorptionResonance (ℓ s : ℂ) : Prop := transferWeight ℓ s = 1

/-- **REAL — the resonances are exactly the lattice dual to the orbit length.** `IsAbsorptionResonance ℓ s`
iff `sℓ ∈ 2πi·ℤ`: the orbit length `ℓ` *determines* the resonance spectrum (the native Selberg trace
duality — geometric ⟷ spectral). -/
theorem resonance_iff (ℓ s : ℂ) :
    IsAbsorptionResonance ℓ s ↔ ∃ n : ℤ, s * ℓ = (n : ℂ) * (2 * ↑Real.pi * Complex.I) := by
  unfold IsAbsorptionResonance transferWeight
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨-n, by push_cast; linear_combination -hn⟩
  · rintro ⟨n, hn⟩; exact ⟨-n, by push_cast; linear_combination -hn⟩

/-! ## §3 — the systolic absorption spectrum (dual to 2 log φ) -/

/-- The `n`-th systolic absorption resonance: the resonance lattice dual to the systole `2 log φ`, spacing
`π / log φ`, on the imaginary axis. -/
noncomputable def systolicResonance (n : ℤ) : ℂ :=
  (n : ℂ) * ((Real.pi / Real.log Real.goldenRatio : ℝ) : ℂ) * Complex.I

/-- **REAL — the systolic resonances ARE absorption resonances of the systolic orbit.** The absorption
spectrum dual to the systole `2 log φ` is the lattice `{n · (π / log φ) · i}`. -/
theorem systolicResonance_is_resonance (n : ℤ) :
    IsAbsorptionResonance (systole : ℂ) (systolicResonance n) := by
  rw [resonance_iff]
  refine ⟨n, ?_⟩
  have hlog : Real.log Real.goldenRatio ≠ 0 := ne_of_gt (Real.log_pos one_lt_goldenRatio)
  have hlogC : ((Real.log Real.goldenRatio : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlog
  have hs : ((systole : ℝ) : ℂ) = ((2 * Real.log Real.goldenRatio : ℝ) : ℂ) := by
    rw [systole_eq]
  unfold systolicResonance
  rw [hs]
  push_cast
  field_simp

/-- **REAL — the Selberg/Poisson trace duality.** `(resonance spacing) · (orbit length) = 2π`: the
geometric length `2 log φ` and the spectral resonance spacing `π / log φ` are Fourier-dual. -/
theorem systolic_trace_duality :
    (Real.pi / Real.log Real.goldenRatio) * systole = 2 * Real.pi := by
  rw [systole_eq]
  have hlog : Real.log Real.goldenRatio ≠ 0 := ne_of_gt (Real.log_pos one_lt_goldenRatio)
  field_simp

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `transferWeight` + `transfer_isContraction` (the genuine contraction);
   `IsAbsorptionResonance` + `resonance_iff` (the absorption spectrum = the resonance lattice dual to the
   orbit length — the native Selberg trace duality); `systolicResonance` + `systolicResonance_is_resonance`
   (the systolic absorption spectrum, dual to `2 log φ`); `systolic_trace_duality` (spacing · length = 2π).

2. **What this constructs (native, ζ-free).** The absorption spectrum is exhibited AS the contraction's
   resonance content, and the resonances are identified with the native primitive-orbit lengths via the
   trace duality (`sℓ ∈ 2πi·ℤ`). The on-circle LOCUS is forced separately (`Re = ½`, φ²≠1), so the native
   zeros sit at `{½ + i·height}`.

3. **Open (ζ side).** RH is open: the weld theorem (`WeldFixedLocus.selfRelation_on_weld`) concerns fixed
   points of `gccCollapse` and does not mention ζ, and the step from ζ's zeros to the weld is equivalent to
   RH (`RETContentBridges.convergence_iff_RH`) and unproved. (i) The full multi-orbit spectrum (all primitive orbits,
   the full Selberg trace sum) — only the systolic orbit is built here. (ii) The arithmetic identification
   that this native resonance spectrum equals `{ζ = 0}` (`spectrumEqualsZetaZeros`, a `Unit`). The locus is
   forced; the spectrum content and the ζ-match are open. No `riemannZeta` in any theorem — this is RET's
   own resonance content, not a claim about ζ's zeros.

4. **Scope.** 0-sorry. Authored in `Convergence` as a proposed extension; 0-new-axiom; NO `native_decide`.
-/

#print axioms transfer_isContraction
#print axioms resonance_iff
#print axioms systolicResonance_is_resonance
#print axioms systolic_trace_duality

end RET.Convergence.GPNStrongAbsorptionSpectrum
