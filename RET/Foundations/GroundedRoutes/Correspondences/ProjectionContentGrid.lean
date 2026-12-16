/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# ProjectionContentGrid — the full 2×(3+1) grid: the arrow's two legs (the scale axis, exchanged by the
  leg swap) crossed with the (3+1) Cayley–Dickson content at doubling depths `0, 1, 2, 3`, 8 cells.

## The scale axis is the legs

`Scale` is the arrow's two legs (`TheTwoLegsAreTheMinimalBinary.Leg`), and `Scale.dual` is the leg swap
(`TheLegsForceTheDoubling.legSwap`), the only fixed-point-free map on the legs
(`fixedPointFree_is_legSwap`), so the scale dual is forced rather than tabulated (`scale_dual_involutive`,
`scale_dual_is_the_only_fixedPointFree_map`). The macro/micro reading of the two scale faces
(`MacroMicroProjectionOffset`) names the two legs; which leg carries which name is not selected by
anything here — `TheScaleFacesAreTheLegs` shows the two labellings differ by the leg swap and every
statement there holds for both. The null/bridge is the ambient's self-projection (the connector between
the rows), *not* a third row — so the grid is `2 × 4 = 8`.

## The content axis is the doubling depth

The (3+1) content is the Cayley–Dickson cascade `ℝ → ℂ → ℍ → 𝕆` at doubling depths `0, 1, 2, 3`
(`Content.depth`), capped at depth three (`HopfStemFromDoublingDepth.cascade_capped_at_depth_three`).
The dimension is the doubling dimension `2 ^ depth` (`Content.dim := doublingDim depth`), so `1, 2, 4, 8`
are computed (`content_dimensions`). The ambient is depth zero (`Content.isAmbient`), giving the
`(3+1)` split (`threeplusone_split`). The gauge-phase content (on-circle conjugate count,
`GravityPisotGaugeStructure`) is `0, 2, 4, 8` — `0` for the depth-zero ambient, `dim` otherwise.

## Masslessness is the level's commutativity

`Content.LevelCommutes c` is the commutativity law of the integral Cayley–Dickson level at the content's
depth (`ℤ`, `CC`, `HH`, `OO` of `OctonionGeneratedAssociator`), and `Content.massless c` is that law
decided. Depth 0 and depth 1 commute (`mul_comm`, `CayleyDicksonLevelAlgebra.level_one_commutative`);
depth 2 does not (`level_two_not_commutative`) and depth 3 does not (`e1 * e2 ≠ e2 * e1`). So
`macro_reading_iff_massless`: the content is massless exactly at `ℝ` and `ℂ`.

## The 8 cells (forced readings — cited to shipped modules)

```
                 ℝ (ι/gravity)        ℂ (η/EM)            ℍ (ν/weak)        𝕆 (σ/strong)
  macro (cosmo)  Λ = K/N (de Sitter)  cosmic light/EM     [screened]        [screened]
  micro (matter) Planck = self-dual   α (fine-structure)  weak scale        confinement/QCD
                 unit (TrackD)         (CouplingValueG1)   (SU2FromNu)       (ConfinementScaleFromRunning)
```

## REAL vs READING

REAL (0-sorry): `card_scale` (`= 2`, the legs), `card_content` (`= 4`), `card_grid` (`= 8`);
`scale_dual_involutive` and `scale_dual_is_the_only_fixedPointFree_map` (the leg swap);
`content_dimensions` (`2 ^ depth = 1,2,4,8`); `gauge_phases_eq_dim_except_gravity`;
`threeplusone_split` (1 ambient + 3); `massless_iff_levelCommutes` and `macro_reading_iff_massless`
(the level commutes exactly at `ℝ`, `ℂ`). Capstone `projection_content_grid`.

READING (the identifications): that the two legs are read macro/micro (`MacroMicroProjectionOffset`);
that the depths `0..3` are `ℝℂℍ𝕆 = ι η ν σ` (`GravityPisotGaugeStructure`); that commutativity of the
level is masslessness (abelian = long-range); the 8 cell readings as cited.
-/

import RET.Convergence.TheLegsForceTheDoubling
import RET.Convergence.HopfStemFromDoublingDepth
import RET.Convergence.CayleyDicksonLevelAlgebra
import Mathlib

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.ProjectionContentGrid

open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg leg_card)
open RET.Convergence.TheLegsForceTheDoubling
  (legSwap legSwap_involutive legSwap_no_fixed_point fixedPointFree_is_legSwap)
open RET.Convergence.HopfStemFromDoublingDepth (doublingDim)
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  (CC HH OO iH jH e1 e2)
open RET.Convergence.CayleyDicksonLevelAlgebra (level_one_commutative level_two_not_commutative)

/-! ## §1 — the two axes: the legs, and the (3+1) doubling depths -/

/-- The scale axis: the arrow's two legs. -/
abbrev Scale : Type := Leg

/-- The scale dual: the leg swap. -/
abbrev Scale.dual : Scale → Scale := legSwap

/-- The content axis: the (3+1) Cayley–Dickson content `ℝ ℂ ℍ 𝕆 = ι η ν σ`. -/
inductive Content | real | complex | quaternion | octonion
deriving DecidableEq, Fintype, Repr

/-- The doubling depth of each content: how many doublings from the base. -/
def Content.depth : Content → ℕ
  | .real => 0 | .complex => 1 | .quaternion => 2 | .octonion => 3

/-- The Cayley–Dickson dimension: the doubling dimension `2 ^ depth`. -/
def Content.dim (c : Content) : ℕ := doublingDim c.depth

/-- The gauge-phase content (on-circle conjugate count, `GravityPisotGaugeStructure`): `ℝ=0` (Pisot gravity,
no phases = geometry), `ℂ=2, ℍ=4, 𝕆=8` (Salem gauge phases). -/
def Content.gaugePhases : Content → ℕ
  | .real => 0 | .complex => 2 | .quaternion => 4 | .octonion => 8

/-- The ambient is the depth-zero content. -/
def Content.isAmbient (c : Content) : Bool := c.depth == 0

/-- The commutativity law of the integral Cayley–Dickson level at the content's depth: `ℤ` at depth 0,
`CC`, `HH`, `OO` at depths 1, 2, 3. -/
def Content.LevelCommutes : Content → Prop
  | .real => ∀ x y : ℤ, x * y = y * x
  | .complex => ∀ x y : CC, x * y = y * x
  | .quaternion => ∀ x y : HH, x * y = y * x
  | .octonion => ∀ x y : OO, x * y = y * x

open Classical in
/-- The content is **massless** exactly when its level commutes. -/
noncomputable def Content.massless (c : Content) : Bool := decide c.LevelCommutes

/-! ## §2 — the grid cardinalities: 2 × (3+1) = 8 -/

/-- **REAL — the scale axis is the two legs.** -/
theorem card_scale : Fintype.card Scale = 2 := leg_card

/-- **REAL — the content axis is the four depths `0..3`.** -/
theorem card_content : Fintype.card Content = 4 := by decide

/-- **REAL — the grid is 2 × (3+1) = 8 cells.** -/
theorem card_grid : Fintype.card (Scale × Content) = 8 := by decide

/-! ## §3 — the structure of each axis -/

/-- **REAL — the scale dual is an involution**, the leg swap's. -/
theorem scale_dual_involutive (s : Scale) : s.dual.dual = s := legSwap_involutive s

/-- **REAL — the scale dual has no fixed point, and it is the only map on the scale axis without
one.** -/
theorem scale_dual_is_the_only_fixedPointFree_map :
    (∀ s : Scale, s.dual ≠ s) ∧ (∀ f : Scale → Scale, (∀ s, f s ≠ s) → f = Scale.dual) :=
  ⟨legSwap_no_fixed_point, fixedPointFree_is_legSwap⟩

/-- **REAL — the content depths are `0, 1, 2, 3`, and every depth `≤ 3` occurs once.** -/
theorem content_depths :
    (∀ c : Content, c.depth ≤ 3) ∧ Function.Injective Content.depth := by
  refine ⟨by decide, ?_⟩
  intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- **REAL — the content dimensions are `2 ^ depth`: `1, 2, 4, 8`.** -/
theorem content_dimensions :
    Content.real.dim = 1 ∧ Content.complex.dim = 2 ∧
    Content.quaternion.dim = 4 ∧ Content.octonion.dim = 8 := by decide

/-- **REAL — the dimension is `2 ^ depth`.** -/
theorem dim_eq_two_pow_depth (c : Content) : c.dim = 2 ^ c.depth := rfl

/-- **REAL — the gauge phases equal the dimension except for gravity** (`ℝ` is Pisot, 0 phases = geometry; the
gauge content `ℂℍ𝕆` has `dim` on-circle phases). -/
theorem gauge_phases_eq_dim_except_gravity (c : Content) :
    c.gaugePhases = (if c = Content.real then 0 else c.dim) := by cases c <;> rfl

/-- **REAL — the (3+1) split: exactly 1 ambient (depth 0) and 3 non-ambient.** -/
theorem threeplusone_split :
    (Finset.univ.filter (fun c : Content => c.isAmbient)).card = 1 ∧
    (Finset.univ.filter (fun c : Content => ¬ c.isAmbient)).card = 3 := by decide

/-! ## §4 — masslessness is the level's commutativity -/

/-- **REAL — massless iff the level commutes.** -/
theorem massless_iff_levelCommutes (c : Content) : c.massless = true ↔ c.LevelCommutes := by
  classical
  unfold Content.massless
  exact decide_eq_true_iff

/-- **REAL — the octonion level does not commute.** -/
theorem octonion_not_commutative : e1 * e2 ≠ e2 * e1 := by decide

/-- **REAL — the level commutes at depths 0 and 1 and not at depths 2 and 3.** -/
theorem levelCommutes_iff (c : Content) :
    c.LevelCommutes ↔ (c = Content.real ∨ c = Content.complex) := by
  cases c
  · exact ⟨fun _ => Or.inl rfl, fun _ => mul_comm⟩
  · exact ⟨fun _ => Or.inr rfl, fun _ => level_one_commutative⟩
  · exact ⟨fun h => absurd (h iH jH) level_two_not_commutative, fun h => by simp at h⟩
  · exact ⟨fun h => absurd (h e1 e2) octonion_not_commutative, fun h => by simp at h⟩

/-- **REAL — the cosmic (macro) reading exists iff the content is massless**, which is exactly `ℝ` and
`ℂ`, the two levels that commute. -/
theorem macro_reading_iff_massless (c : Content) :
    c.massless = true ↔ (c = Content.real ∨ c = Content.complex) := by
  rw [massless_iff_levelCommutes, levelCommutes_iff]

/-! ## §5 — capstone: the full 2×(3+1) grid -/

/-- **REAL (capstone) — the full 2×(3+1) projection-content grid.** (1) the scale axis is the two legs,
its dual the leg swap (`card_scale`, `scale_dual_involutive`); (2) the content axis is the four doubling
depths `0..3` (`card_content`), dimensions `2 ^ depth = 1,2,4,8`; (3) the grid is `2 × 4 = 8` cells
(`card_grid`); (4) the (3+1) split is 1 ambient (depth 0) + 3; (5) the content is massless — its level
commutes — exactly at `ℝ` and `ℂ`. -/
theorem projection_content_grid :
    Fintype.card Scale = 2 ∧
    Fintype.card Content = 4 ∧
    Fintype.card (Scale × Content) = 8 ∧
    (∀ s : Scale, s.dual.dual = s) ∧
    (Content.real.dim = 1 ∧ Content.complex.dim = 2 ∧
      Content.quaternion.dim = 4 ∧ Content.octonion.dim = 8) ∧
    ((Finset.univ.filter (fun c : Content => c.isAmbient)).card = 1) ∧
    (∀ c : Content, c.massless = true ↔ (c = Content.real ∨ c = Content.complex)) :=
  ⟨card_scale, card_content, card_grid, scale_dual_involutive, content_dimensions,
   threeplusone_split.1, macro_reading_iff_massless⟩

/-! ## R-α verification

1. **REAL (0-sorry).** `card_scale` (`= 2`, the legs), `card_content` (`= 4`), `card_grid` (`= 8`);
   `scale_dual_involutive` and `scale_dual_is_the_only_fixedPointFree_map` (the leg swap);
   `content_depths`, `content_dimensions` (`2 ^ depth = 1,2,4,8`); `gauge_phases_eq_dim_except_gravity`
   (`0,2,4,8`); `threeplusone_split` (1 ambient + 3); `massless_iff_levelCommutes`, `levelCommutes_iff`,
   `macro_reading_iff_massless` (massless = the level commutes = `ℝℂ`). Capstone `projection_content_grid`.

2. **READING (the identifications).** That the two legs are read macro/micro (`MacroMicroProjectionOffset`);
   the depths `0..3` are `ℝℂℍ𝕆 = ι η ν σ`; commutativity of the level is masslessness; the 8 cell readings
   (`Λ`/Planck/`α`/confinement/…) as cited. No SM import.

3. **Scope.** 0-sorry; 0-new-axiom; no `native_decide` (`decide` on finite types and on the integral
   octonion product).
-/

#print axioms card_grid
#print axioms scale_dual_is_the_only_fixedPointFree_map
#print axioms content_depths
#print axioms massless_iff_levelCommutes
#print axioms levelCommutes_iff
#print axioms macro_reading_iff_massless
#print axioms projection_content_grid

end RET.Foundations.GroundedRoutes.Correspondences.ProjectionContentGrid
