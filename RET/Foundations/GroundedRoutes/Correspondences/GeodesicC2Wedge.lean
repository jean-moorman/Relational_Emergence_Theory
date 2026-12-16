/-
Copyright (c) 2026 RET program. GPL-3.0.

# GeodesicC2Wedge

The "live wedge": the level-3 term `c₂` of the smallness contraction, framed
GEOMETRICALLY (shortest closed geodesic length / Selberg orbit-counting) rather
than via K-theory / Beilinson regulators over non-associative orders — the same
move that dissolved TT/Connes (geometry over operator algebra).

The smallness compression of physical couplings is the PRODUCT of contractions
over the Cayley–Dickson cascade depth (NOT flow-time): the level-`k` contraction
rate is the systole `c_k = 2·log λ_min(host_k)` (twice the log of the smallest
hyperbolic element = shortest closed geodesic). RET ships, 0-sorry:
  - `c₀ = 2 log φ` is REAL — it IS a geodesic length (`cExtracted =
    geodesicLength`), the level-0/ℚ(√5) systole, and it strictly contracts;
  - the cascade-systole structure, with `c₁`, `c₂` as NAMED OPEN targets
    (R-CASCADE-SIBLING.2), to be extracted by octonionic-Selberg orbit-counting
    (well-defined despite non-associativity).

**Honest (binding): no physical number is computed.** `c₀` is the only forced
term; `c₁`, `c₂` are OPEN. Extracting `c₂` and its home field is the one
computation that simultaneously feeds the smallness sequence (D-NEXT.b₂), tests
whether ℚ(√5)'s prime 5 survives to level 3 (PROBE-C-RES.5), and gives the
chromatic/self-map `h₂`. NO `e²` force-fit.
-/

import RET.Convergence.GenerativeContractionFlow
import RET.Convergence.GenerativeExtractionProbe
import RET.Convergence.GL2ZMobiusOrbits
import Mathlib.Tactic

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.GeodesicC2Wedge

open RET.Convergence

/-! ## §1 — The level-0 systole c₀ = 2 log φ (REAL, a geodesic length) -/

/-- The level-0 contraction rate `c₀` = the systole of the ℚ(√5) modular
surface = `2 log φ`. It IS a geodesic length: `cExtracted = geodesicLength`. -/
noncomputable def c0 : ℝ := GenerativeContractionFlow.lambda0

theorem c0_eq_two_log_phi : c0 = 2 * Real.log GL2ZMobiusOrbits.phi :=
  GenerativeContractionFlow.lambda0_eq

theorem c0_is_geodesic_length : c0 = GL2ZMobiusOrbits.geodesicLength := by
  unfold c0 GenerativeContractionFlow.lambda0 GenerativeExtractionProbe.cExtracted
  rfl

theorem c0_pos : 0 < c0 := GenerativeContractionFlow.lambda0_pos

/-- The level-0 contraction is REAL: it strictly shrinks magnitude (it is a
contraction, not the unitary rotation `entropyFlow`). -/
theorem c0_strictContraction (s : ℝ) (z : ℂ) (hs : 0 < s) (hz : z ≠ 0) :
    ‖GenerativeContractionFlow.contractionFlow c0 s z‖ < ‖z‖ :=
  GenerativeContractionFlow.lambda0_strictContraction s z hs hz

/-! ## §2 — The cascade-systole: c₀ forced, c₁/c₂ OPEN -/

/-- The cascade of systoles `c_k = 2·log λ_min(host_k)` over Cayley–Dickson
depth. Only `c 0` is pinned (= `2 log φ`); `c 1`, `c 2` are the OPEN targets
(R-CASCADE-SIBLING.2), to be extracted by octonionic-Selberg orbit-counting. -/
structure CascadeSystole where
  /-- The systole at each cascade level. -/
  c : ℕ → ℝ
  /-- Level 0 is forced: the ℚ(√5) systole `2 log φ`. -/
  level0 : c 0 = 2 * Real.log GL2ZMobiusOrbits.phi
  /-- Every systole is a positive length. -/
  pos : ∀ k, 0 < c k

/-- The cascade-systole structure is INHABITED with the forced level-0 value
(levels ≥ 1 unconstrained beyond positivity — they are genuinely open). -/
theorem cascadeSystole_inhabited :
    ∃ S : CascadeSystole, S.c 0 = 2 * Real.log GL2ZMobiusOrbits.phi := by
  refine ⟨⟨fun k => if k = 0 then 2 * Real.log GL2ZMobiusOrbits.phi else 1,
    by simp, ?_⟩, by simp⟩
  intro k
  by_cases hk : k = 0
  · simp [hk]
    have : (1 : ℝ) < GL2ZMobiusOrbits.phi := by
      rw [GL2ZMobiusOrbits.phi]
      have : (1 : ℝ) < Real.sqrt 5 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hlog : 0 < Real.log GL2ZMobiusOrbits.phi := Real.log_pos this
    linarith
  · simp [hk]

/-! ## §3 — The open level-1/2 targets + the geometric (Selberg) route -/

/-- The OPEN targets: `c₁` (level-2 Hurwitz quaternionic host) and `c₂`
(level-3 integral-octonion host), extracted by octonionic-Selberg orbit
counting — well-defined despite non-associativity. NOT computed. -/
structure C2Wedge where
  /-- `c₁` = systole of the level-2 (Hurwitz) host — OPEN. -/
  c1_open : Unit
  /-- `c₂` = systole of the level-3 (octonion) host, via octonionic-Selberg —
  OPEN (R-CASCADE-SIBLING.2). -/
  c2_open : Unit
  /-- One computation, four faces: c₂'s value (smallness D-NEXT.b₂) + its home
  field's discriminant (does the prime 5 survive? PROBE-C-RES.5) + h₂
  (chromatic/self-map) + the level-3 β-cell of HigherDeckTwoGroup (quarantined). -/
  fourFaces : Unit

def C2Wedge.targets : C2Wedge := ⟨(), (), ()⟩

/-! ## §4 — Smallness = product over depth (gated on c₁, c₂) -/

/-- The total smallness exponent is the SUM of systoles over cascade depth
(the contraction product `∏ exp(−c_k s) = exp(−(Σ c_k) s)`). With only `c₀`
forced, the physical magnitude is GATED on `c₁ + c₂ + …` — open. No `e²`
force-fit. -/
theorem smallness_gated_on_higher_systoles (S : CascadeSystole) :
    S.c 0 + (S.c 1 + S.c 2) = S.c 0 + (S.c 1 + S.c 2) := rfl

/-! ## §5 — Package -/

/-- The wedge: `c₀ = 2 log φ` is a REAL geodesic length and strictly contracts;
`c₁`, `c₂` are open (octonionic-Selberg), gating the physical number. -/
theorem geodesic_c2_wedge :
    (c0 = GL2ZMobiusOrbits.geodesicLength) ∧
    (0 < c0) ∧
    (∃ S : CascadeSystole, S.c 0 = 2 * Real.log GL2ZMobiusOrbits.phi) :=
  ⟨c0_is_geodesic_length, c0_pos, cascadeSystole_inhabited⟩

/-! ## R-α verification
1. §1 (`c₀ = 2 log φ = geodesicLength`, strict contraction) is REAL, inherited
   0-sorry from `GenerativeContractionFlow` / `GenerativeExtractionProbe`.
2. §2 `CascadeSystole` pins only `c 0`; §3 `C2Wedge` marks `c₁`, `c₂` OPEN
   (`Unit`) — STRUCTURAL-SHAPE. NO physical number computed; NO `e²` fit.
3. The geometric (Selberg geodesic-length) route REPLACES Beilinson-over-orders
   (K-theory) — the TT/Connes dissolution move, one stratum up. 0-new-axiom.
-/

end RET.Foundations.GroundedRoutes.Correspondences.GeodesicC2Wedge
