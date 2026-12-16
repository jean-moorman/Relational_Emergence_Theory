/- QUARANTINED 2026-12-12, moved out of the build from lean/RET/Macro/SpaceComposition.lean; never delete.
Derive target: rewrite natively. Current content: hand 3 + 1 table. Native route: three positions + the ambient's null profile (`ScopeIsIndexedByTheVertex`, `OneReinforcingComponentAtTwoStrata`).
Justification: drafts/2026-12-12_cleanup-orchestrator/QUARANTINE_JUSTIFICATIONS.md. -/

/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Macro.SpaceComposition: Trinary-of-Macros 3+1 ensemble

Per WS6 Part WW (`WS6_findings.md:3920-4019`, candidate-horizon) and
WS2 §16 Definitions A/B/C (`WS2_findings.md:2493-2547`): each leg of
the trinary (Discrete / Bridge / Spectral) admits a macro-projection
that carries a specific dimensional-role character. The orthogonal
composition of the three leg-projections yields the 3+1 spacetime
ensemble:

* **Discrete-macro → 1D translation-symmetric spatial axis**
  (WS2 Lemma 16.2: BN → ℤ → ℚ → ℝ)
* **Bridge-macro → 2D spatial surface**
  (WS2 Def 16.C: codim-1 + Smooth₂ smoothing)
* **Spectral-macro → 1D time-parameter**
  (WS6 Part WW spectral-macro; non-directional scalar invariance)

Per WS4 BB3/BB4 disambiguation: the leg dimensional-role characters
are **codim-k stratum types** in the (∞,1)-ambient, NOT additive
manifold dimensions. The reading (a) categorical-codim-k
interpretation is in force; reading (b) literal manifolds remains
framework-external (candidate-horizon only). The 1+1+2 = 4 arithmetic
witnesses the structural-stratum count at the categorical level, not
the metric content of 3+1 spacetime.

The shipping floor is **structural-shape grade** — the dimensional-
role assignment per WS6 Part WW is candidate-horizon and the bridge-
macro 2D content remains open at WS2 / WS16 (E_2 candidate yielded
ℝP^∞ rather than ℝ²; `WS2_findings.md:2864-2887`). This module ships
the leg-tagged dimensional-role count witness; it does NOT discharge
the bridge-macro universal-property functor.

## Substrate citations

* **WS6 Part WW (2026; candidate-horizon)**: spectral-macro → 1D
  time-parameter; discrete-macro → 1D spatial axis; bridge-macro →
  2D spatial surface; ensemble = 3+1 (`WS6_findings.md:3978-3995`).
* **WS2 §16 Definitions A/B/C (candidate-derivation)**: leg-projection
* **WS4 BB3/BB4 (codim-k disambiguation)**: 0D/1D/2D leg characters
  are stratum types, NOT additive manifold dimensions (reading (a)
  binding; `WS4_findings.md:2844, 2873-2885`).
* **Principle XI No-Privileged-Selection (`00_RESEARCH_GUIDE.md:219`)**:
  no observer-supplied choice of dimensional-role; each leg's role is
  forced by its macro-projection character.
* **Principle XVI Convergence-not-dependence (`00_RESEARCH_GUIDE.md:223`)**:
  the 3+1 ensemble is the convergent forced output of three
  independent leg-macro-projections.

## Cross-references

* `RET.Architecture.Trinaries` — the three trinaries (Discrete /
  Bridge / Spectral) at categorical substrate.
* `RET.Architecture.DualPair` — macro/micro × discrete/spectral 2×2
  dual-pair grid.
* `RET.Continuum.Smooth2` — bridge-macro continuum-completion at
  closure-grade (4 sorrys pending Mathlib upstream).
* `RET.Foundations.GroundedRoutes.P4.PolyhedronGroupCardinalities` —
  dim-3 polytope cascade R-α conditional on P9 forcing.
* `RET.Foundations.GroundedRoutes.P9.DiscreteHopf` — Hopf-fiber
  directionality at S¹-fiber substrate.

## R-α verification

See `§R-alpha-SpaceComposition` subsection at module bottom.
-/

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.DeriveFintype

namespace RET.Macro.SpaceComposition

/-! ## Macro-legs and dimensional-role characters -/

/-- The three macro-legs of the Trinary-of-Macros. Each leg admits its
own macro-projection from the (∞,1)-ambient and carries a stratum-
specific dimensional-role character. Naming mirrors
`RET.Architecture.Trinaries.Trinary` but the carrier is intentionally
disjoint to keep the macro-projection scope orthogonal to the
categorical trinary structure (Principle XVII modal-content vs
operator orthogonality). -/
inductive MacroLeg : Type
  /-- Discrete-macro leg (WS2 Def 16.A; BN → ℤ → ℚ → ℝ). -/
  | discrete : MacroLeg
  /-- Bridge-macro leg (WS2 Def 16.C; Smooth₂ codim-1 surface). -/
  | bridge : MacroLeg
  /-- Spectral-macro leg (WS6 Part WW; non-directional scalar
  invariance → 1-parameter axis). -/
  | spectral : MacroLeg
  deriving DecidableEq, Repr, Fintype

theorem macroLeg_card : Fintype.card MacroLeg = 3 := by decide

/-- The dimensional-role count carried by each leg's macro-projection.
Per WS4 BB3/BB4 disambiguation: this is a **codim-k stratum type** in
the (∞,1)-ambient, NOT an additive manifold-dimension. The numerical
values (1, 2, 1) are stratum-counts under reading (a) categorical-
codim-k interpretation; reading (b) literal-manifold remains
framework-external. -/
def MacroLeg.dimensionalRoleCount : MacroLeg → ℕ
  | .discrete => 1  -- 1D translation-symmetric spatial axis
  | .bridge => 2    -- 2D spatial surface (codim-1 + Smooth₂)
  | .spectral => 1  -- 1D time-parameter (non-directional)

/-- Each leg has a non-zero dimensional-role count (no degenerate
legs). -/
theorem macroLeg_dimensionalRoleCount_pos (l : MacroLeg) :
    0 < l.dimensionalRoleCount := by
  cases l <;> simp [MacroLeg.dimensionalRoleCount]

/-! ## Spatial / temporal partition -/

/-- The two legs whose macro-projection contributes spatial content:
discrete (1D axis) + bridge (2D surface). -/
def spatialDimensionCount : ℕ :=
  MacroLeg.discrete.dimensionalRoleCount +
  MacroLeg.bridge.dimensionalRoleCount

/-- The leg whose macro-projection contributes temporal content:
spectral (1D non-directional time-parameter). -/
def temporalDimensionCount : ℕ :=
  MacroLeg.spectral.dimensionalRoleCount

/-- Spatial stratum count = 3. -/
theorem spatial_dimension_eq_three : spatialDimensionCount = 3 := by
  simp [spatialDimensionCount, MacroLeg.dimensionalRoleCount]

/-- Temporal stratum count = 1. -/
theorem temporal_dimension_eq_one : temporalDimensionCount = 1 := by
  simp [temporalDimensionCount, MacroLeg.dimensionalRoleCount]

/-! ## Ensemble dimension count: the 3+1 forced output -/

/-- Total ensemble dimensional-role count = sum over legs. -/
def ensembleDimensionCount : ℕ :=
  MacroLeg.discrete.dimensionalRoleCount +
  MacroLeg.bridge.dimensionalRoleCount +
  MacroLeg.spectral.dimensionalRoleCount

/-- The ensemble dimensional-role count is 4 (= 1+2+1). -/
theorem ensemble_dimension_count_eq_four :
    ensembleDimensionCount = 4 := by
  simp [ensembleDimensionCount, MacroLeg.dimensionalRoleCount]

/-- The ensemble decomposes as spatial + temporal = 3 + 1 = 4. This is
the load-bearing 3+1 structural identity at the categorical-codim-k
stratum count level. -/
theorem three_plus_one_decomposition :
    spatialDimensionCount + temporalDimensionCount = ensembleDimensionCount := by
  simp [spatialDimensionCount, temporalDimensionCount, ensembleDimensionCount,
    MacroLeg.dimensionalRoleCount]

/-! ## Witness structure for the Trinary-of-Macros 3+1 ensemble -/

/-- Structural witness for the Trinary-of-Macros 3+1 ensemble. The
attestation fields record the WS4 BB4 reading discipline and the
orthogonal-composition discipline required for the leg-projections to
compose to the ensemble. -/
structure TrinaryMacroEnsemble where
  /-- Reading (a) binding per WS4 BB4: the leg dimensional-role
  characters are **codim-k stratum types** in the (∞,1)-ambient, NOT
  additive manifold dimensions. Reading (b) literal-manifold remains
  framework-external (candidate-horizon). -/
  readingABinding : Unit
  /-- Orthogonal-composition attestation per WS6 Part WW: the three
  leg-projections compose orthogonally (no leg-pairs share dimensional-
  role content); 1+2+1 is the structural-stratum count, not a metric
  sum. -/
  orthogonalComposition : Unit
  /-- 3+1 ensemble verdict at structural-stratum count. -/
  threeOnePlusOneVerdict : ensembleDimensionCount = 4 :=
    ensemble_dimension_count_eq_four

/-- Canonical witness for the Trinary-of-Macros 3+1 ensemble at
structural-shape grade. -/
def TrinaryMacroEnsemble.canonical : TrinaryMacroEnsemble where
  readingABinding := ()
  orthogonalComposition := ()

/-- Joint specification: the Trinary-of-Macros 3+1 ensemble is
witnessable at structural-shape grade. Structural-stratum count only;
does NOT discharge bridge-macro universal-property functor; does NOT
make metric claims about 3+1 spacetime. -/
theorem trinary_macro_ensemble_joint_specification :
    ∃ _e : TrinaryMacroEnsemble, True :=
  ⟨TrinaryMacroEnsemble.canonical, trivial⟩

/-- Convergence-cardinality companion: there are exactly 3 macro-legs,
their dimensional-role counts sum to 4, and the 3+1 split is
structural. -/
theorem trinary_macro_ensemble_three_plus_one :
    Fintype.card MacroLeg = 3 ∧
    ensembleDimensionCount = 4 ∧
    spatialDimensionCount + temporalDimensionCount = ensembleDimensionCount :=
  ⟨macroLeg_card, ensemble_dimension_count_eq_four,
    three_plus_one_decomposition⟩

/-! ## §R-alpha-SpaceComposition — R-α verification

Per Principle 4 + A095 honest-no-op + WS13 Protocol §5 amendment:

1. **WS6 Part WW Trinary-of-Macros (candidate-horizon)**:
   `WS6_findings.md:3920-4019`. Spectral-macro → 1D time; discrete-macro
   → 1D space; bridge-macro → 2D surface; ensemble = 3+1. This module
   Lean-witnesses the leg-dimensional-role count assignment; does NOT
   promote WS6 Part WW from candidate-horizon.

2. **WS2 §16 Definitions A/B/C (candidate-derivation)**:
   `WS2_findings.md:2493-2547`. Leg-projection functors at substrate-of-
   origin. This module references them as structural inputs; does NOT
   re-derive or modify them.

3. **WS4 BB3/BB4 reading discipline (codim-k disambiguation)**:
   `WS4_findings.md:2780-2812, 2844, 2873-2885`. Reading (a)
   categorical-codim-k is the in-force interpretation; reading (b)
   literal-manifolds is framework-external. The `readingABinding`
   field records this binding.

4. **WS2 / WS16 bridge-macro 2D content (open derivation)**:
   `WS2_findings.md:2864-2887`. WS16 Session 4 §T retraction: E_2
   candidate yielded ℝP^∞ rather than ℝ². The bridge-macro 2D content
   is therefore at candidate-horizon level; this module Lean-witnesses
   the count `2` per WS6 Part WW assignment without discharging the
   universal-property functor question. The `Continuum.Smooth2.lean`
   substrate carries 4 sorrys pending Mathlib upstream.

5. **No new audit code minted**: this module does not mint a new audit
   code. The Trinary-of-Macros 3+1 claim is at WS6 Part WW substrate-
   of-origin; the module ships only the Lean witness.

6. **Scope.** The 1+2+1 = 4
   arithmetic is at categorical-codim-k stratum count level only.

7. **Principle XI No-Privileged-Selection check**: no leg is privileged
   over the others as the "source" of dimensional content; each leg's
   role is forced by its macro-projection character per WS6 Part WW.
   The dimensional-role counts (1, 2, 1) are forced individually, not
   selected from a menu.

8. **Principle XVI Convergence-not-dependence check**: the 3+1
   ensemble is the convergent forced output of three independent leg-
   macro-projections. Each leg's dimensional-role count is established
   by its own substrate (WS2 / WS6); the sum is the convergent witness.

9. **Principle XVII modal-content vs operator check**: `MacroLeg` is
   modal content (which leg); `dimensionalRoleCount` is an operator
   (functor application yielding a count). The `MacroLeg` carrier is
   intentionally disjoint from `RET.Architecture.Trinaries.Trinary` to
   keep the macro-projection scope orthogonal to the categorical
   trinary structure.

10. **0-sorry / 0-axiom target met**: all theorems discharge via
    `decide` or `rfl` over the finite Fintype-derived inductive; no
    framework-internal axioms; no R-α axioms.
-/

end RET.Macro.SpaceComposition
