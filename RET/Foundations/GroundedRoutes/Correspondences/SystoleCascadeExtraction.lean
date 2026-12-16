/-
Copyright (c) 2026 RET program. GPL-3.0.

# SystoleCascadeExtraction

The c₁/c₂ extraction, now posed against REAL objects.

The smallness/numerical program reduces to extracting the cascade systoles
`c_k = 2·log λ_min(host_k)` (shortest closed geodesic = smallest hyperbolic
element) over Cayley–Dickson depth. RET's level-0 systole `c₀ = 2 log φ` is REAL
(a geodesic length, `GeodesicC2Wedge`). This module assembles the extraction
harness and shows the level-3 host is now a REAL object — not a `Unit`
placeholder:
  - the octonions exist with a nonzero associator (`OctonionGeneratedAssociator`);
  - their 16-unit Moufang loop M₁₆ sits inside the 240 = 15 × 16 units
    (`OctonionUnitLoopM16`);
so the `c₂` extraction (octonionic-Selberg shortest geodesic) is well-posed
against a concrete non-associative algebra. The NUMBERS `c₁` (level-2 Hurwitz,
associative) and `c₂` (level-3 octonion, non-associative) remain OPEN
(R-CASCADE-SIBLING.2) — the one concrete computation gating the numerical
program and the Clay spectral sides. NO force-fit.
-/

import RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
import RET.Foundations.GroundedRoutes.Correspondences.OctonionUnitLoopM16
import RET.Foundations.GroundedRoutes.Correspondences.GeodesicC2Wedge
import Mathlib.Tactic

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.SystoleCascadeExtraction

open RET.Convergence
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Foundations.GroundedRoutes.Correspondences.OctonionUnitLoopM16
open RET.Foundations.GroundedRoutes.Correspondences.GeodesicC2Wedge

/-! ## §1 — The level-3 host is REAL (not a placeholder) -/

/-- **REAL.** The level-3 host's defining algebra — RET's octonions — is
genuinely non-associative (`associator ≠ 0`): the host is a concrete
non-associative object, not a `Unit` attestation. -/
theorem level3_host_nonassociative : associator e1 e2 eL ≠ 0 :=
  associator_e1_e2_eL_ne_zero

/-- **REAL.** The level-3 host's units contain the 16-element Moufang loop M₁₆
(the 2-adic leg of 240 = 15 × 16), closed under multiplication. -/
theorem level3_host_units_M16 :
    unit16.card = 16 ∧ (∀ x ∈ unit16, ∀ y ∈ unit16, x * y ∈ unit16) ∧
    (240 : ℕ) = 15 * 16 :=
  ⟨card_unit16, unit16_closed, two_forty_factorization⟩

/-! ## §2 — The level-0 systole is REAL (a geodesic length) -/

/-- **REAL.** `c₀ = 2 log φ` is a geodesic length (the ℚ(√5) systole) and
strictly contracts — the level-0 term of the cascade, forced. -/
theorem c0_real_geodesic_length : c0 = GL2ZMobiusOrbits.geodesicLength :=
  c0_is_geodesic_length

theorem c0_positive : 0 < c0 := c0_pos

/-! ## §3 — The extraction harness: c₀ forced, c₁/c₂ the open targets -/

/-- The systole-extraction over cascade depth. `sys 0` is pinned to the REAL
`c₀`; `sys 1` (level-2 Hurwitz, associative) and `sys 2` (level-3 octonion,
the real non-associative host above) are the OPEN octonionic-Selberg targets. -/
structure SystoleExtraction where
  /-- The systole at each cascade level. -/
  sys : ℕ → ℝ
  /-- Level 0 is forced: the real geodesic length `c₀`. -/
  level0 : sys 0 = c0
  /-- Each systole is a positive length. -/
  pos : ∀ k, 0 < sys k

/-- The harness is inhabited with the forced level-0 value (levels ≥ 1 open
beyond positivity). -/
theorem systoleExtraction_inhabited :
    ∃ E : SystoleExtraction, E.sys 0 = c0 := by
  refine ⟨⟨fun k => if k = 0 then c0 else 1, by simp, ?_⟩, by simp⟩
  intro k
  by_cases hk : k = 0
  · simp [hk]; exact c0_pos
  · simp [hk]

/-- The OPEN extraction targets (`c₁`, `c₂`) + the four-faces unification:
the one octonionic-Selberg computation of `c₂` and its home field discharges
the smallness level-3 term, the prime-5 survival test, the chromatic `h₂`, and
the level-3 β-cell. NOT computed; NO force-fit. -/
structure ExtractionTargets where
  /-- `c₁` = systole of the level-2 (Hurwitz, associative) host — OPEN. -/
  c1_open : Unit
  /-- `c₂` = systole of the level-3 (real octonion) host via octonionic-Selberg
  — OPEN (R-CASCADE-SIBLING.2). -/
  c2_open : Unit
  /-- One computation, four faces (smallness / prime-5 / h₂ / β-cell). -/
  fourFaces : Unit

def ExtractionTargets.open : ExtractionTargets := ⟨(), (), ()⟩

/-! ## §4 — Package -/

/-- The c₁/c₂ extraction is now posed against REAL objects: the level-3 host is
a concrete non-associative algebra (associator ≠ 0) whose units contain the real
M₁₆; `c₀` is a real geodesic length; `c₁`, `c₂` are the open octonionic-Selberg
targets. -/
theorem extraction_against_real_objects :
    (associator e1 e2 eL ≠ 0) ∧
    (unit16.card = 16) ∧
    (c0 = GL2ZMobiusOrbits.geodesicLength) ∧
    (∃ E : SystoleExtraction, E.sys 0 = c0) :=
  ⟨level3_host_nonassociative, card_unit16, c0_real_geodesic_length,
    systoleExtraction_inhabited⟩

/-! ## R-α verification
1. §1–§2 REAL (0-sorry, composed): the level-3 host is a concrete
   non-associative algebra (associator ≠ 0) whose units contain M₁₆;
   `c₀ = 2 log φ` is a real geodesic length. So the extraction is posed
   against real objects, not placeholders.
2. §3 `ExtractionTargets` STRUCTURAL-SHAPE: `c₁`, `c₂` are the OPEN
   octonionic-Selberg targets (R-CASCADE-SIBLING.2) — no number computed,
   no force-fit. 0-new-axiom.
-/

end RET.Foundations.GroundedRoutes.Correspondences.SystoleCascadeExtraction
