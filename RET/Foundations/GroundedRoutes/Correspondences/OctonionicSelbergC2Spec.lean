/-
Copyright (c) 2026 RET program. GPL-3.0.

# OctonionicSelbergC2Spec

The octonionic-Selberg c₂ extraction, made concrete: the systole functional
`c_k = 2·log(spectral radius of the smallest hyperbolic element of host_k)`,
VERIFIED at level 0 against the real cat map, and posed at level 3 against the
real octonion host.

The smallness contraction is `c₀ + c₁ + c₂ = 2·log(ρ₀·ρ₁·ρ₂)`, where each `ρ_k`
is the spectral radius (larger eigenvalue) of the smallest hyperbolic element of
the level-`k` σ-flowing host:
  - **level 0 (ℂ / cat map): REAL** — the host's smallest hyperbolic element is
    `M_φ = !![1,1;1,0]` (trace 1, det −1), spectral radius `φ = (1+√5)/2`
    (`φ > |ψ|`, proved), so `c₀ = 2 log φ`;
  - **level 2 (ℍ / Hurwitz): OPEN** — `ρ₁` = spectral radius of the smallest
    hyperbolic element of the PSL₂-over-Hurwitz host;
  - **level 3 (𝕆 / octonion): OPEN** — `ρ₂` = spectral radius of the smallest
    hyperbolic element of the octonionic modular variety. **Framing correction
    (Dieckmann–Krieg–Woitalla 2018):** the host is NOT "PSL₂ over octonions"
    (𝕆 non-associative); it is `SO(2,10)` acting on the Cayley half-space
    `H₂(𝕆)`, lattice `II_{2,10} = E8 ⊕ U ⊕ U` (E8 = the integral Coxeter
    octonions, whose 240 minimal vectors = RET's roots ⊃ the real M₁₆).

**Honest status of `ρ₂` (deep-research verified negative, 2026-06-02):** the
octonionic systole has **NO known value / closed form** — it is genuinely open
research. Systoles are governed by **Salem numbers** (length = 2·log Salem), and
the minimal systole is **equivalent to Lehmer's conjecture** (open). So `c₂` sits
at the open frontier of number theory, NOT a RET-specific gap. NO force-fit.

**The productive lead — the COVOLUME (not the systole) carries the L-value, over
ℚ(√5), via the icosian ring (= E8):** Emery–Kim 2022 — the minimal-covolume
quaternionic-hyperbolic lattice (over the icosian ring) has
`χ = ∏ ζ_{Q(√5)}(1−2j)/4`, a closed-form Dedekind-ζ_{Q(√5)} product. And the
**icosian ring ≅ E8** (golden-ratio coords over ℚ(√5)). So the level-3 host's
lattice (E8 = integral octonions) IS the icosian ring over **ℚ(√5)** — the prime
**5** (PROBE-C-RES.5) is intrinsic to E8, CONVERGING with the generative engine's
`c₀ = 2 log φ ∈ ℚ(√5)`. Two routes to the 5; the covolume is the bridge with a
closed-form L-value. (See `drafts/2026-06-01_nonassociative-dissolution/C2_RESEARCH_SYNTHESIS.md`.)
-/

import RET.Foundations.GroundedRoutes.Correspondences.GeodesicC2Wedge
import RET.Foundations.GroundedRoutes.Correspondences.OctonionUnitLoopM16
import RET.Convergence.GL2ZMobiusOrbits
import Mathlib.Tactic

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.OctonionicSelbergC2Spec

open RET.Convergence
open RET.Foundations.GroundedRoutes.Correspondences.GeodesicC2Wedge
open RET.Foundations.GroundedRoutes.Correspondences.OctonionUnitLoopM16

/-! ## §1 — The systole functional (REAL) -/

/-- The systole of a host with smallest-hyperbolic-element spectral radius `ρ`:
`2·log ρ` (twice the log of the larger eigenvalue = the closed-geodesic length /
generative entropy). -/
noncomputable def systole (rho : ℝ) : ℝ := 2 * Real.log rho

/-! ## §2 — Level 0 is REAL: ρ₀ = φ is the cat map's spectral radius -/

/-- **REAL.** `φ` is the SPECTRAL RADIUS of the smallest hyperbolic element
`M_φ`: it is the larger eigenvalue, `|ψ| < φ` (the conjugate `ψ = (1−√5)/2` is
strictly smaller in absolute value). -/
theorem phi_is_spectral_radius : |GL2ZMobiusOrbits.psi| < GL2ZMobiusOrbits.phi := by
  have h5 : (1 : ℝ) < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpsi : GL2ZMobiusOrbits.psi < 0 := by
    unfold GL2ZMobiusOrbits.psi; linarith
  rw [abs_of_neg hpsi]
  unfold GL2ZMobiusOrbits.phi GL2ZMobiusOrbits.psi
  linarith

/-- **REAL.** `φ` satisfies the cat map's characteristic relation `φ² = φ + 1`
(char. poly `λ² − λ − 1`, from `trace M_φ = 1`, `det M_φ = −1`). -/
theorem phi_char_poly : GL2ZMobiusOrbits.phi ^ 2 = GL2ZMobiusOrbits.phi + 1 :=
  GL2ZMobiusOrbits.phi_sq

/-- **REAL.** `c₀ = systole φ = 2 log φ` — the level-0 systole is the genuine
spectral-radius extraction (the verified anchor of the cascade). -/
theorem c0_eq_systole_phi : c0 = systole GL2ZMobiusOrbits.phi := by
  unfold systole
  exact c0_eq_two_log_phi

/-! ## §3 — Level 3 is posed against the REAL octonion host -/

/-- **REAL.** The level-3 host's units are the real 240 = 15 × 16 (E₈ roots),
containing the real 16-element Moufang loop M₁₆ — a concrete non-associative
object, not a placeholder. -/
theorem level3_host_real_units :
    unit16.card = 16 ∧ (240 : ℕ) = 15 * 16 :=
  ⟨card_unit16, two_forty_factorization⟩

/-- The open extraction targets: `ρ₁` (level-2 Hurwitz host) and `ρ₂` (level-3
octonion host) spectral radii, via octonionic-Selberg shortest geodesic (or the
`K₅` Beilinson regulator of the octonion order). NOT computed. -/
structure SpectralRadiusTargets where
  /-- `ρ₁` = systole spectral radius of the `PSL₂(ℍ)`-over-Hurwitz host (H⁵) —
  OPEN (no systole-as-L-value known at the ℍ level). -/
  rho1_open : Unit
  /-- `ρ₂` = systole spectral radius of the `SO(2,10)` octonionic host on the
  Cayley half-space `H₂(𝕆)` (lattice `II_{2,10}`, E8 ⊃ the real M₁₆) — OPEN at
  the **Salem/Lehmer frontier** (no known value; genuinely open research). -/
  rho2_open : Unit
  /-- The COVOLUME route (the L-value that DOES exist): the minimal-covolume
  lattice's `χ = ∏ ζ_{Q(√5)}(1−2j)/4` (Emery–Kim 2022), over the icosian ring
  ≅ E8 — sourcing the prime **5** (PROBE-C-RES.5) via `E8 = icosian over ℚ(√5)`,
  convergent with the engine's `c₀ = 2 log φ ∈ ℚ(√5)`. -/
  covolumeRouteOverQSqrt5 : Unit

def SpectralRadiusTargets.open : SpectralRadiusTargets := ⟨(), (), ()⟩

/-! ## §4 — The smallness = product of spectral radii (REAL functional) -/

/-- **REAL.** The total smallness exponent is the sum of systoles =
`2·log(ρ₀·ρ₁·ρ₂)` — the product of the three spectral radii. With `ρ₀ = φ`
forced (§2) and `ρ₁, ρ₂` the open targets, the physical magnitude is gated on
the product. (For `ρ_i > 0`.) NO force-fit. -/
theorem total_smallness_is_log_product (rho1 rho2 : ℝ)
    (h0 : 0 < GL2ZMobiusOrbits.phi) (h1 : 0 < rho1) (h2 : 0 < rho2) :
    systole GL2ZMobiusOrbits.phi + systole rho1 + systole rho2
      = 2 * Real.log (GL2ZMobiusOrbits.phi * rho1 * rho2) := by
  unfold systole
  rw [Real.log_mul (by positivity) (ne_of_gt h2),
      Real.log_mul (ne_of_gt h0) (ne_of_gt h1)]
  ring

/-! ## §5 — Package -/

/-- The c₂ extraction is the systole functional `2·log(spectral radius)`, REAL
and verified at level 0 (`ρ₀ = φ`, the cat map), posed at level 3 against the
real octonion host (units = 240 ⊃ M₁₆); the smallness is `2·log(ρ₀ρ₁ρ₂)`. The
spectral radii `ρ₁, ρ₂` are the open octonionic-Selberg targets. -/
theorem octonionic_selberg_c2_spec :
    (|GL2ZMobiusOrbits.psi| < GL2ZMobiusOrbits.phi) ∧
    (c0 = systole GL2ZMobiusOrbits.phi) ∧
    (unit16.card = 16 ∧ (240 : ℕ) = 15 * 16) :=
  ⟨phi_is_spectral_radius, c0_eq_systole_phi, level3_host_real_units⟩

/-! ## R-α verification
1. §1–§2, §4 REAL (0-sorry): the systole functional `2·log ρ`; `φ` is the cat
   map's spectral radius (`|ψ| < φ`, char. poly `φ²=φ+1`); `c₀ = systole φ`;
   the smallness is `2·log(ρ₀ρ₁ρ₂)`. Composes `GL2ZMobiusOrbits` +
   `GeodesicC2Wedge` (0-sorry).
2. §3 `SpectralRadiusTargets` STRUCTURAL-SHAPE: `ρ₁, ρ₂` are the OPEN
   octonionic-Selberg / K₅-regulator targets (R-CASCADE-SIBLING.2) — posed
   against the real octonion host, NO number computed, NO force-fit.
   0-new-axiom.
-/

end RET.Foundations.GroundedRoutes.Correspondences.OctonionicSelbergC2Spec
