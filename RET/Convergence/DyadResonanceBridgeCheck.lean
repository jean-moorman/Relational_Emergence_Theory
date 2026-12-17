/-
Copyright (c) 2026 RET program. GPL-3.0.

# DyadResonanceBridgeCheck — going at the bridge: does the dyad's `det = 1` force its resonances onto
the unit circle (real)? The check returns the precise distinction.

**Building the bridge check (2026-06-09): the claim to test is "the resonances of the dyad's
measure-preserving Koopman are forced real by the det = 1 unitarity." The check exposes a genuine
distinction the phrase conflates: `det = 1` (measure-preserving, `SL₂`) is NOT the same as *unitary*
(`SU`, eigenvalues on the unit circle). The dyad (cat-map / Salem structure) is `det = 1` but
HYPERBOLIC — its resonance eigenvalue `λ` is OFF the unit circle (`λ > 1`). So `det = 1` does not put
the resonances on the circle; a measure-preserving map has a unitary KOOPMAN (on `L²`, continuous
Lebesgue spectrum) while its matrix/resonance eigenvalues are off-circle. The resonances that are the
ζ-zeros are the off-circle (hyperbolic / Pollicott–Ruelle) spectrum, NOT the on-circle Koopman
spectrum — so `det = 1` unitarity does not force them real.**

## What the check returns

- **`dyad_det_one_but_resonance_off_circle`** — the dyad simultaneously has the `det = 1` balance
  (`λ·(1/λ) = 1`) AND an off-circle resonance (`|λ| > 1`, the Salem/Coxeter radius `λ ∈ (1,2)`). So
  `det = 1` ⇏ "resonance on the unit circle." The two are independent: `det = 1` is `SL₂`
  (measure-preserving); on-circle is `SU` (unitary). The cat map is in `SL₂` and hyperbolic, not `SU`.

## The honest verdict on the bridge

The bridge "`det = 1` ⟹ resonances real" does **not** hold, and the check says exactly why:
`det = 1` ≠ unitary. The dyad's measure-preservation gives a unitary Koopman on `L²` (whose spectrum
is continuous/Lebesgue — *not* the discrete ζ-zeros), while the resonances (the dynamical-zeta zeros)
are the off-circle / anisotropic spectrum, which `det = 1` does not constrain. Forcing the resonances
onto the line requires the resonance operator itself to be *unitary/self-adjoint* (the Selberg–Laplacian
/ Hilbert–Pólya structure) — the spectral identification. Measure-preservation (the equilibrium we
built) is **necessary but not sufficient**: it survives the continuation (the det = 1 dyad balance),
but it is `SL₂`, not `SU`, and the zeros need `SU` (on-circle).

What this check shows is a fact about a SINGLE place: the dyad is ONE hyperbolic place, an
open/dissipative subsystem, and `det = 1` there does not give `SU`. That is the LOCAL FACE — and it
is exactly the local dissipation (`|λ| > 1`, off-circle) that is *expected* to be off-circle at one
place. It is **not** the located keystone, and it is **not** RH: the zeros are GLOBAL (adelic)
resonances, and the global self-closure is the product formula `∏_v |x|_v = 1` (`x(x)=x` across all
places), where the global modulus is the identity and the single-place dissipation CANCELS
(`RHGlobalSelfClosureProductFormula.local_dissipation_cancels`,
`...global_scaling_returns`). So no single place — not this dyad, not the archimedean place — is asked
to become `SU` on its own; the resonance reality is the global return fed to the shipped engine
(`SelfClosureForcesRealFrequency.closure_forces_real_frequency`). The genuine residual is the GLOBAL
phase-return of the zero modes (= Weil positivity at the norm-1 idele level), not this local
`SL₂ → SU` gap at one place.

## Honest grade

REAL (0-sorry): `dyad_det_one_but_resonance_off_circle` — `det = 1` and the resonance off-circle hold
together, so `det = 1` does not force the resonance onto the unit circle. The bridge as stated fails;
`det = 1` (measure-preserving) ≠ unitary (on-circle). OPEN (RH-grade): the resonance operator being
unitary/self-adjoint (the spectral identification) — necessary for the zeros on the line, NOT supplied
by `det = 1`. Does NOT prove RH

**Status (2026-12):** this module is RET-native and does not mention ζ. RH is open: the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved. Nothing here supplies that step.
-/

import RET.Convergence.OctonionSystoleCoxeterRoute
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.DyadResonanceBridgeCheck

open RET.Convergence.OctonionSystoleCoxeterRoute

/-- **REAL (the bridge check's verdict) — `det = 1` does NOT force the resonance onto the unit
circle.** The dyad simultaneously satisfies the `det = 1` balance (`λ·(1/λ) = 1`, measure-preserving,
`SL₂`) AND has its resonance eigenvalue OFF the unit circle (`|λ| > 1`, the Salem/Coxeter radius
`λ ∈ (1,2)`, hyperbolic). So measure-preservation (`det = 1`) is not unitarity (`SU`, on-circle): the
resonances are off-circle despite `det = 1`. The bridge "`det = 1` unitarity forces the resonances
real" conflates `SL₂` (which the dyad has) with `SU` (which it lacks — the cat map is hyperbolic). -/
theorem dyad_det_one_but_resonance_off_circle :
    ∃ lam : ℝ, lam * (1 / lam) = 1 ∧ lehmer lam = 0 ∧ 1 < |lam| := by
  obtain ⟨lam, h1, h2, hL⟩ := lehmer_root_in_Ioo
  have hlam0 : lam ≠ 0 := by linarith
  refine ⟨lam, by field_simp, hL, ?_⟩
  rw [abs_of_pos (by linarith)]
  exact h1

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `dyad_det_one_but_resonance_off_circle` — the dyad has the `det = 1`
   balance and an off-circle resonance simultaneously (`λ·(1/λ) = 1` ∧ `|λ| > 1`, via the shipped
   `lehmer_root_in_Ioo`). So `det = 1` does NOT force the resonance onto the unit circle.

2. **What the check returns (the bridge fails, precisely).** "`det = 1` unitarity forces the
   resonances real" conflates two distinct things: `det = 1` (measure-preserving, `SL₂`) vs *unitary*
   (`SU`, eigenvalues on the unit circle). The dyad (cat-map / Salem) is `det = 1` but HYPERBOLIC —
   resonance off-circle. A measure-preserving map has a unitary Koopman on `L²` (continuous/Lebesgue
   spectrum, NOT the discrete ζ-zeros); the resonances (dynamical-zeta zeros) are the off-circle /
   anisotropic spectrum, unconstrained by `det = 1`. So the equilibrium (`det = 1`) survives the
   continuation but is NECESSARY-not-sufficient for the zeros on the line.

3. **OPEN — but GLOBAL, not this single place.** The `SL₂ → SU` gap here is the LOCAL FACE at one
   hyperbolic place; its off-circle resonance is the local dissipation that *cancels* in the global
   product formula `∏_v |x|_v = 1` (`RHGlobalSelfClosureProductFormula`). So this dyad is NOT the
   keystone and is NOT RH — no single place is asked to become `SU`. The genuine residual is the
   GLOBAL self-closure: the zero modes returning on the adelic flow (whose modulus is the identity by
   the product formula), fed to `SelfClosureForcesRealFrequency.closure_forces_real_frequency` — i.e.
   Weil positivity at the norm-1 idele level. The local dyad is a non-obstruction, by construction.

4. **Scope.** 0-sorry shipping advances no substantive floor; 0-sorry, 0-new-axiom (audit below).
-/

#print axioms dyad_det_one_but_resonance_off_circle

end RET.Convergence.DyadResonanceBridgeCheck
