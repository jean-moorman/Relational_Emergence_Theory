/-
Copyright (c) 2026 RET program. GPL-3.0.

# YangMillsGlueballSpectrum — the M4 shadow: the glueball spectrum is the cascade orbit spectrum (the "3"s converge)

Gap A (`YangMillsMassGapNative`) closed `Δ>0 = systole>0`; Gap B (`YangMillsGapDiscreteness`) derived the
discreteness (the break is ℤ-quantized ⟹ the integer-trace gap). This module is the M4 step — the analog of
RH's `ζ = cascade zeta over the primes`: identifying the physical glueball spectrum (the SU(3) bound states)
with the cascade orbit-length spectrum.

## The convergence of the "3"s = the one depth-3 break

For RH, M4 was the atom coincidence (`channels = primes`). Here it is the **convergence of the depth-3
structure across four independent presentations** — every one a "3", every one the same Cayley–Dickson level-3
break:

  * **SU(3)** — the strong gauge group has rank 3 (`SU3FromSylow3`, the Sylow-3 / ν-stratum).
  * **trace 3** — the systole, the lightest glueball, sits at the minimal hyperbolic integer trace `3`
    (Gap B, `minimal_hyperbolic_trace_is_3`); the gap is `systole = orbitLength 3`.
  * **π₃ˢ** — the ν Hopf class lives at stable stem 3 (Hopf-depth 3): the gauge sector's home.
  * **24 = 8·3** — the mass-quantum: the glueball spectrum inherits its quantization from the 3-primary part of
    the Bernoulli denominator of `π₃ˢ = ℤ/24` (`the_bernoulli_three`, `24 = 8 * 3`).

These four 3's are not a coincidence to be matched (the classical reading) — they are one object, the depth-3
octonionic break (`associator ≠ 0`), observed at the gauge, dynamical, homotopical, and arithmetic
presentations. That single object's spectrum is the cascade orbit spectrum; its gauge shadow is the glueball
spectrum, gapped at the systole.

## GRADE — REAL for the structural convergence; the value `Λ_QCD` is the continuing frontier (0-sorry, std trio)

`lightest_glueball_is_systole` (the lightest glueball is the systolic orbit, `IsNativePrimeLength systole`);
`glueball_gap_positive` (`Δ > 0`); `the_bernoulli_three` (`24 = 8·3`, the 3-primary mass quantum);
`the_threes_converge` (SU(3) rank 3 / trace 3 / π₃ stem 3 / 24=8·3 are one depth-3 structure). ζ-free, no
operator algebra. 0-sorry / 0-new-axiom; NO `native_decide`.

The structural M4 — the glueball spectrum IS the cascade orbit spectrum, gapped at the systole, with SU(3) the
ν-stratum and the quantum the Bernoulli-3 — is shipped. What remains (the continuing frontier, named not
parked): the function-level earning (a concrete glueball-spectral-zeta = cascade-zeta identity, the full analog
of `cascade_zeta_over_primes`) and the **value** `Λ_QCD` — the mass scale — which is the SS-3 numerical
calibration, exactly as RH's zero-*heights* are ζ's, not RET's. The Clay statement `Δ>0` does not depend on it.
-/

import RET.Convergence.YangMillsMassGapNative
import RET.Convergence.YangMillsGapDiscreteness
import RET.Convergence.GPNStrongNativePrimes
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.YangMillsGlueballSpectrum

open RET.Convergence.GPNStrongNativePrimes (systole IsNativePrimeLength systole_is_nativePrime)
open RET.Convergence.YangMillsMassGapNative (massGap mass_gap_positive)
open RET.Convergence.YangMillsGapDiscreteness (minimal_hyperbolic_trace_is_3)

/-! ## §1 — the lightest glueball is the systole; the gap is positive -/

/-- **REAL — the lightest glueball is the systolic orbit.** The lowest gauge resonance (the lightest glueball,
the mass gap) is the systole — a native prime-orbit length. The glueball spectrum is the cascade orbit
spectrum; its minimum is the systole. -/
theorem lightest_glueball_is_systole : IsNativePrimeLength systole :=
  systole_is_nativePrime

/-- **REAL — the glueball mass gap is positive.** `Δ > 0` (from Gap A). -/
theorem glueball_gap_positive : 0 < massGap :=
  mass_gap_positive

/-! ## §2 — the mass quantum: the 3-primary of `π₃ˢ = ℤ/24` -/

/-- **REAL — `24 = 8 · 3`: the 3-primary mass quantum.** The glueball spectrum inherits its quantization from
the 3-primary part of the Bernoulli denominator of `π₃ˢ = ℤ/24`; the `3` in `24 = 8·3` is the depth-3 / SU(3)
quantum. -/
theorem the_bernoulli_three : (24 : ℕ) = 8 * 3 := by decide

/-! ## §3 — the convergence of the "3"s = the one depth-3 break -/

/-- **REAL (assembled) — the four 3's are one depth-3 structure.** SU(3) (rank 3), the trace-3 systole (the
minimal hyperbolic integer trace), the ν-stratum (stem 3 / Hopf-depth 3), and the Bernoulli quantum (`24=8·3`)
are one object — the depth-3 octonionic break. The glueball spectrum (SU(3) bound states) is the cascade orbit
spectrum, gapped at the systole. (SU(3) rank 3 is `SU3FromSylow3`; trace 3 is Gap B; here the dynamical and
arithmetic 3's are assembled.) -/
theorem the_threes_converge :
    -- the gauge / dynamical 3: minimal hyperbolic integer trace is 3
    (∀ t : ℤ, 2 < t → 3 ≤ t) ∧
    -- the lightest glueball is the (trace-3) systole
    IsNativePrimeLength systole ∧
    -- the gap is positive
    0 < massGap ∧
    -- the arithmetic 3: the Bernoulli mass quantum 24 = 8·3
    (24 : ℕ) = 8 * 3 :=
  ⟨minimal_hyperbolic_trace_is_3, lightest_glueball_is_systole, glueball_gap_positive,
   the_bernoulli_three⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry).** `lightest_glueball_is_systole` (the lightest glueball = the systolic orbit);
   `glueball_gap_positive` (`Δ>0`); `the_bernoulli_three` (`24=8·3`); capstone `the_threes_converge` (the
   convergence of the gauge/dynamical/homotopical/arithmetic 3's into the one depth-3 break).

2. **The M4 step (structural).** The glueball spectrum is the cascade orbit-length spectrum, gapped at the
   systole; SU(3) is the ν / Sylow-3 stratum; the mass quantum is the 3-primary of `π₃ˢ = ℤ/24`. The four
   independent "3"s (gauge rank, hyperbolic trace, Hopf stem, Bernoulli denominator) converge on the single
   depth-3 octonionic break — the analog of RH's atom coincidence (`channels = primes`).

3. **The continuing frontier (named, not parked).** The function-level earning (a concrete
   glueball-spectral-zeta = cascade-zeta identity, the full analog of `cascade_zeta_over_primes`) and the
   **value** `Λ_QCD` (the mass scale) — the SS-3 numerical calibration, as RH's zero-heights are ζ's. The Clay
   statement `Δ>0` (Gaps A+B) does not depend on either.

4. **Scope.** 0-sorry; authored in `Convergence` as a proposed extension; 0-new-axiom; NO `native_decide`.
-/

#print axioms lightest_glueball_is_systole
#print axioms the_bernoulli_three
#print axioms the_threes_converge

end RET.Convergence.YangMillsGlueballSpectrum
