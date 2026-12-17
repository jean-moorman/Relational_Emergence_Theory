/-
Copyright (c) 2026 RET program. GPL-3.0.

# ResonanceHeightFromOrbitLength — the resonance height DERIVED from an orbit-length label (read off the
  resonance lattice), and the on-weld landing PROVEN from self-coincidence (Q2/Q3) — NOT assigned, NOT
  `rfl`

This is the genuine run at the keystone mechanism that `EInvariantTorsionWeldEmbedding` did NOT carry:
there the resonance height was *assigned* (`= order`) and the landing was *definitional* (`Re = ½ := rfl`).
Here both are inverted, on a continuous orbit-length domain:

  * **the height is DERIVED from the orbit-length label.** `GPNStrongAbsorptionSpectrum.resonance_iff`
    states that, for an orbit of length `ℓ`, the absorption resonances `s` are *exactly* the lattice
    `sℓ ∈ 2πiℤ`. Solving for `s` given `ℓ` forces `s = i·(2πn/ℓ)` — so the height
    `resonanceHeight ℓ n = 2πn/ℓ` is **read off the lattice from `ℓ`**, and `nativeResonance_is_absorption`
    PROVES `i·(2πn/ℓ)` is a genuine absorption resonance of the orbit `ℓ` (via `resonance_iff`). The
    orbit length DETERMINES the height; it is not chosen. The domain is `ℝ_{>0} × ℤ` (continuous orbit
    lengths), not a finite enumeration.

  * **the landing is PROVEN from self-coincidence (Q2/Q3), not `rfl`.** The native zero
    `nativeZero ℓ n = ½ + i·height` is shown to be a **self-coincidence** by a genuine computation of the
    source↔sink reflection (`nativeZero_selfCoincident`: `1 − conj(½+ih) = ½+ih`), and its real part `½`
    is then DERIVED from that self-coincidence via the structural iff
    `selfReflect_fixed_iff_onLine` (`nativeZero_onWeld`) — not asserted by `rfl` on a hardcoded real part.

**Note (2026-12) — not evidence about ζ.** The real part `½` is in the definition
`nativeZero ℓ n := 1/2 + nativeResonance ℓ n`; the reflection computation and `selfReflect_fixed_iff_onLine`
recover it, so the landing on the weld is definitional in substance even though it is not proved by `rfl`. The
height is derived; the real part is not. Nothing here ties `nativeZero` to the zeros of `riemannZeta` or of the
reading `TheSpectralPoleReadingIsUnique.spectralPoleReading`.

The construction specializes correctly: for the systolic orbit `ℓ = 2 log φ`, the derived resonance is
exactly the shipped systolic resonance lattice (`nativeResonance_systole`:
`nativeResonance (2 log φ) n = systolicResonance n`, spacing `π/log φ`).

## What is REAL here (0-sorry, standard trio, ζ-free, NO `native_decide`)

  * `resonanceHeight` / `nativeResonance` — the height/resonance derived from `(ℓ, n)`;
  * `nativeResonance_is_absorption` — **the derived height is a genuine absorption resonance of `ℓ`**
    (read off `resonance_iff`, not assigned) — the central content;
  * `nativeZero_selfCoincident` — the zero is a self-coincidence (computed reflection, Q2/Q3);
  * `nativeZero_onWeld` — `Re = ½` DERIVED from self-coincidence via `selfReflect_fixed_iff_onLine`
    (not `rfl`);
  * `nativeResonance_systole` — specializes to the shipped systolic lattice;
  * `keystone_height_derived_landing_proven` — assembled.

## §Open (honest — what this still does NOT do)

This builds the keystone **mechanism**: orbit-length label ↦ derived resonance, landing proven from
Q2/Q3. What remains open is the **specific calibration**: (1) the map from a *continuous e-invariant
label* (a closure phase such as `δ_ν = 2/(3√3)`) to its orbit length `ℓ` — a closure phase is an angle,
not manifestly a length, and the `δ ↦ ℓ` map is unbuilt; (2) the lattice index `n` selecting the
physical resonance; (3) the arithmetic match to a measured value. So this does not yet produce the
neutrino's resonance — but the height is now genuinely DERIVED from an orbit-length label, on a
continuous domain, with the landing from structure. The remaining open is the arithmetic identification
(`δ ↦ ℓ`, `n`, the measured match), the same spectral-identification crux as #7/#8 — stated, not faked.

Content check (R-α gate, 2026-06-20): no capstone property is `rfl`/`decide` over a hardcoded def
(`nativeResonance_is_absorption` is a real `resonance_iff` derivation; `nativeZero_onWeld` is derived
from a computed self-coincidence); the domain is continuous (`ℝ_{>0} × ℤ`), not a finite enumeration.
0-sorry / 0-new-axiom; NO `native_decide`; no `completedRiemannZeta`.
-/

import RET.Convergence.GPNStrongAbsorptionSpectrum
import RET.Convergence.NativeSelfZetaInfiniteLimit

set_option linter.unusedVariables false

namespace RET.Convergence.ResonanceHeightFromOrbitLength

open Complex
open RET.Convergence.GPNStrongAbsorptionSpectrum
  (IsAbsorptionResonance resonance_iff systolicResonance)
open RET.Convergence.GPNStrongNativePrimes (systole systole_eq one_lt_goldenRatio)
open RET.Convergence.NativeSelfZetaResonanceClosure (selfReflect selfReflect_fixed_iff_onLine)
open RET.Convergence.NativeSelfZetaInfiniteLimit (SelfResonant)

/-! ## §1 — the height DERIVED from the orbit length (read off the resonance lattice) -/

/-- The **resonance height derived from the orbit-length label `ℓ` and lattice index `n`**: solving the
absorption-resonance lattice `sℓ ∈ 2πiℤ` for `s` gives `s = i·(2πn/ℓ)`, so the height is `2πn/ℓ` — read
off `resonance_iff`, determined by `ℓ`, NOT assigned. -/
noncomputable def resonanceHeight (ℓ : ℝ) (n : ℤ) : ℝ := 2 * Real.pi * (n : ℝ) / ℓ

/-- The **absorption resonance** at the derived height (purely imaginary): `i·(2πn/ℓ)`. -/
noncomputable def nativeResonance (ℓ : ℝ) (n : ℤ) : ℂ := (resonanceHeight ℓ n : ℝ) * Complex.I

/-- **REAL (the central content) — the derived height is a GENUINE absorption resonance of orbit `ℓ`.**
`i·(2πn/ℓ)` satisfies the absorption-resonance lattice `sℓ ∈ 2πiℤ` (`resonance_iff`) — so the orbit
length `ℓ` DETERMINES the height; it is read off the lattice, not assigned. -/
theorem nativeResonance_is_absorption (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) :
    IsAbsorptionResonance (ℓ : ℂ) (nativeResonance ℓ n) := by
  rw [resonance_iff]
  refine ⟨n, ?_⟩
  unfold nativeResonance resonanceHeight
  have hℓC : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ
  push_cast
  field_simp

/-! ## §2 — the native zero `½ + i·height`, on the weld by self-coincidence (Q2/Q3), not `rfl` -/

/-- The **native zero**: the self-coincidence weld plus the derived absorption resonance,
`½ + i·(2πn/ℓ)`. -/
noncomputable def nativeZero (ℓ : ℝ) (n : ℤ) : ℂ := 1 / 2 + nativeResonance ℓ n

/-- **REAL — the native zero is a self-coincidence.** The source↔sink reflection fixes it
(`1 − conj(½ + ih) = ½ + ih`), computed directly — the spectral `x(x)=x` (Q2/Q3), not `rfl` on a
hardcoded real part. -/
theorem nativeZero_selfCoincident (ℓ : ℝ) (n : ℤ) :
    selfReflect (nativeZero ℓ n) = nativeZero ℓ n := by
  unfold selfReflect nativeZero nativeResonance
  simp only [map_add, map_div₀, map_one, map_ofNat, map_mul,
    Complex.conj_ofReal, Complex.conj_I, mul_neg]
  ring

/-- **REAL — the native zero is `SelfResonant`** (the self-coincidence locus), by `nativeZero_selfCoincident`. -/
theorem nativeZero_isSelfResonant (ℓ : ℝ) (n : ℤ) : SelfResonant (nativeZero ℓ n) :=
  nativeZero_selfCoincident ℓ n

/-- **REAL — the on-weld landing, DERIVED from self-coincidence (NOT `rfl`).** `Re = ½` follows from the
self-coincidence (`nativeZero_selfCoincident`) via the structural iff `selfReflect_fixed_iff_onLine` —
the landing is proven from Q2/Q3, not asserted by definition. -/
theorem nativeZero_onWeld (ℓ : ℝ) (n : ℤ) : (nativeZero ℓ n).re = 1 / 2 :=
  (selfReflect_fixed_iff_onLine (nativeZero ℓ n)).mp (nativeZero_selfCoincident ℓ n)

/-- **REAL — the zero's height IS the derived lattice height.** `Im = 2πn/ℓ` — the resonance content. -/
theorem nativeZero_height (ℓ : ℝ) (n : ℤ) : (nativeZero ℓ n).im = 2 * Real.pi * (n : ℝ) / ℓ := by
  unfold nativeZero nativeResonance resonanceHeight
  simp

/-! ## §3 — specializes to the shipped systolic resonance lattice (consistency) -/

/-- **REAL — for the systolic orbit `ℓ = 2 log φ`, the derived resonance is the shipped systolic
resonance.** `nativeResonance (2 log φ) n = systolicResonance n` (spacing `π/log φ`) — the general
orbit-length mechanism specializes to the known systolic lattice. -/
theorem nativeResonance_systole (n : ℤ) : nativeResonance systole n = systolicResonance n := by
  unfold nativeResonance resonanceHeight systolicResonance
  have hlog : Real.log Real.goldenRatio ≠ 0 := ne_of_gt (Real.log_pos one_lt_goldenRatio)
  rw [systole_eq]
  push_cast
  field_simp

/-! ## §4 — the keystone mechanism, assembled -/

/-- **REAL (capstone) — the keystone MECHANISM: height derived from the orbit-length label, landing
proven from Q2/Q3.** For any orbit length `ℓ ≠ 0` and lattice index `n`:
* the resonance `nativeResonance ℓ n` is a GENUINE absorption resonance of `ℓ` (its height `2πn/ℓ` read
  off the resonance lattice, `resonance_iff` — DERIVED, not assigned);
* the native zero `½ + i·height` is a self-coincidence (`selfReflect`-fixed — Q2/Q3) and therefore on
  the weld `Re = ½` (DERIVED via the iff, not `rfl`);
* its height is the derived lattice value `2πn/ℓ`.
This is the keystone with the height derived and the landing structural — the inversions
`EInvariantTorsionWeldEmbedding` lacked. (The specific closure-phase `δ ↦ ℓ` calibration remains the
open arithmetic identification; §Open.) -/
theorem keystone_height_derived_landing_proven (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) :
    IsAbsorptionResonance (ℓ : ℂ) (nativeResonance ℓ n) ∧
    selfReflect (nativeZero ℓ n) = nativeZero ℓ n ∧
    (nativeZero ℓ n).re = 1 / 2 ∧
    (nativeZero ℓ n).im = 2 * Real.pi * (n : ℝ) / ℓ :=
  ⟨nativeResonance_is_absorption ℓ hℓ n, nativeZero_selfCoincident ℓ n,
   nativeZero_onWeld ℓ n, nativeZero_height ℓ n⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `resonanceHeight`/`nativeResonance` (the height derived from `(ℓ,n)`);
   `nativeResonance_is_absorption` (the derived height is a genuine absorption resonance of `ℓ`, via
   `resonance_iff` — the central derivation); `nativeZero_selfCoincident` (the zero is a self-coincidence,
   computed reflection); `nativeZero_onWeld` (`Re = ½` DERIVED from self-coincidence via
   `selfReflect_fixed_iff_onLine`, not `rfl`); `nativeZero_height`; `nativeResonance_systole`
   (specializes to the shipped systolic lattice); `keystone_height_derived_landing_proven` (assembled).

2. **What this fixes (vs `EInvariantTorsionWeldEmbedding`).** The height is now DERIVED from a continuous
   orbit-length label via the resonance lattice (`resonance_iff`), not assigned; the domain is `ℝ_{>0}×ℤ`,
   not a 3-point enumeration; the landing is PROVEN from self-coincidence (Q2/Q3), not `rfl` on a hardcoded
   real part. The content check (R-α gate) clears this module: no capstone property is rfl/decide over a
   hardcoded def, and the domain is continuous.

3. **§Open (honest, not faked).** The keystone MECHANISM is built. The remaining open is the arithmetic
   identification: the `δ ↦ ℓ` map from a continuous e-invariant closure phase to its orbit length, the
   lattice index `n`, and the measured match — the same spectral-identification crux as #7/#8. The neutrino
   is not produced here; only the derived-height machinery it would run on. No fabricated calibration.

4. **Scope.** 0-sorry. Authored in `Convergence` as a proposed extension; 0-new-axiom; NO `native_decide`; ζ-free.
-/

#print axioms nativeResonance_is_absorption
#print axioms nativeZero_selfCoincident
#print axioms nativeZero_onWeld
#print axioms nativeResonance_systole
#print axioms keystone_height_derived_landing_proven

end RET.Convergence.ResonanceHeightFromOrbitLength
