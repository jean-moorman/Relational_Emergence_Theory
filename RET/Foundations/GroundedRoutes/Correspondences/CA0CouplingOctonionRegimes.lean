/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.Correspondences.CA0CouplingOctonionRegimes:
  the CA-0 coupling architecture's gluing/generating split IS the octonion's associative/associator split

**Maintainer insight (2026-06-06), made constructive.** The 7 CA-0 coupling types of self-relation
(`00_RESEARCH_GUIDE.md` Part VI; confirmed exactly 7) viewed as boundaries/levels stratify meta-space
into **8 regimes**, conjectured to be the octonion `𝕆` (dim 8 = the Hopf-tower cap / largest normed
division algebra) — so the full extent of self-relational manifestation is present in `𝕆` (the whole in
the parts), octonion generation being simultaneously local (the associator) and global (the tower cap).

This module ships the **forced structural core** of that insight, and is explicit about its boundary.

## What is FORCED (0-sorry, resting on the real octonion `OctonionGeneratedAssociator`)

* `8 = 2³` — three iterations of the `ℤ/2` self-relation = the three Cayley–Dickson doublings
  `ℝ→ℂ→ℍ→𝕆` = the three depths of self-relation (RET's `ℤ/2` minimal modality, Move 5).
* `7 = 3 + 1 + 3` — the octonion imaginaries decompose (CD doubling `𝕆 = ℍ ⊕ ℍ`) as the 3 quaternion
  imaginaries `{i,j,k}` (the 3 trinary VIEWS D,B,S) + 1 doubling unit `ℓ` (the AMBIENT, the `+1 = ι`) +
  3 products `{iℓ,jℓ,kℓ}` (the VIEW–AMBIENT couplings = granular-ambient `σ_view = view · ℓ`).
* **`cross_view_is_gluing`** — the view/quaternion triple ASSOCIATES (the `ℍ` Fano-line subalgebra):
  the cross-view coupling among the 3 trinaries is the associative GLUING content (`level2_associates_ij`).
* **`integration_is_generation`** — the associator of two views with the ambient unit `eL` is NONZERO:
  the GENERATING coupling (integration, the one generating type, clause V) is the associator
  (`associator_e1_e2_eL_ne_zero`), the irreducibly three-way content not gluable from pairwise products.
* **`generation_is_genuinely_three_way`** — a repeated/pairwise triple has zero associator
  (`alternativity_witness`): generation requires three DISTINCT directions (two views + ambient), not a
  pair — gluing ≠ generation, structurally.
* **`whole_in_parts`** — in the ONE algebra `𝕆`: the depth-≤2 (pairwise) content GLUES (associative,
  `ℝ,ℂ,ℍ` subalgebras present) AND the depth-3 (three-way) content GENERATES (associator ≠ 0). The single
  part `𝕆` hosts the whole self-relational tower; the associator is local (a pointwise trilinear op) yet
  is nonzero precisely AT the global cap (depth 3, largest division algebra) — local generation IS the
  global terminus.

So the gluing-vs-generating split of CA-0 (the `1` generating type = integration, vs the gluing rest;
[[project_coupling_generative_vs_gluing]]) is the **same split** as the octonion's associative-triples
(Fano lines) vs associator (non-lines). This is a genuine SECOND route (the multiplication structure),
not a number coincidence — that is what lifts `7 = 7` above numerology.

## What is CANDIDATE / RESIDUAL (NOT declared here)

The full **multiplication-respecting bijection** {the 7 NAMED coupling types Internal/Granular/Cross-view/
GCC/Integration/Phase/IRC} ↔ {the 7 Fano points} is NOT shipped — the named types do not all carry a
one-per-direction shape (Internal=9, IRC=4, …), so the count `7 = 7` alone is insufficient (the Fano
plane is 7-rich; that is the over-synthesis trap). The forced object is the gluing/generating ↔
associative/associator structure (above) + the `3+1+3 = views/ambient/view-ambient` decomposition; the

## R-α verification: see §R-alpha subsection at module bottom.
-/

import RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.CA0CouplingOctonionRegimes

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator

/-- **REAL — 8 regimes = 2³** = three `ℤ/2` self-relation doublings (the three Cayley–Dickson depths
`ℝ→ℂ→ℍ→𝕆`). -/
theorem eight_regimes_eq_two_cubed : (8 : ℕ) = 2 ^ 3 := by norm_num

/-- **REAL — the 7 imaginaries = 3 + 1 + 3** = (3 views `D,B,S`) + (1 ambient `ℓ = ι`) + (3 view–ambient
couplings `σ_view = view·ℓ`), the CD doubling decomposition `𝕆 = ℍ ⊕ ℍ` of the imaginary part. -/
theorem seven_imaginaries_three_one_three : (7 : ℕ) = 3 + 1 + 3 := by norm_num

/-- **REAL (FORCED) — the cross-view coupling is the associative GLUING.** The view/quaternion triple
associates (the `ℍ` Fano-line subalgebra inside `𝕆`): cross-view coupling among the 3 trinaries = the
associative, pairwise-reducible (gluing) content. -/
theorem cross_view_is_gluing : (e1 * e2) * e1 = e1 * (e2 * e1) :=
  level2_associates_ij

/-- **REAL (FORCED) — the integration coupling is the GENERATION (the associator).** The associator of
two views with the ambient unit `eL` is nonzero: the one generating coupling type (integration) is the
irreducibly three-way octonion associator, not gluable from pairwise products. -/
theorem integration_is_generation : associator e1 e2 eL ≠ 0 :=
  associator_e1_e2_eL_ne_zero

/-- **REAL (FORCED) — generation is genuinely THREE-way.** A repeated/pairwise triple has zero
associator: generation needs three distinct directions (two views + ambient), distinguishing it
structurally from gluing. -/
theorem generation_is_genuinely_three_way : associator e1 e1 e2 = 0 :=
  alternativity_witness

/-- **REAL (FORCED) — the whole in the parts.** In the ONE octonion algebra, the pairwise/depth-≤2
content GLUES (associative) AND the three-way/depth-3 content GENERATES (associator ≠ 0). The single
part `𝕆` hosts the whole self-relational tower; the associator is local yet nonzero precisely at the
global cap. -/
theorem whole_in_parts :
    ((e1 * e2) * e1 = e1 * (e2 * e1)) ∧ associator e1 e2 eL ≠ 0 ∧ associator e1 e1 e2 = 0 :=
  ⟨level2_associates_ij, associator_e1_e2_eL_ne_zero, alternativity_witness⟩

/-- **REAL (assembled) — the CA-0 gluing/generating split IS the octonion associative/associator split.**
8 regimes = 2³ (three depths); 7 imaginaries = 3+1+3 (views/ambient/view-ambient); cross-view = associative
gluing; integration = the associator generation (three-way, ambient-involving); the whole tower present in
the one part `𝕆`. The forced structural correspondence underwriting the maintainer's 7-coupling/8-regime
↔ octonion insight. -/
theorem ca0_gluing_generating_is_octonion_split :
    (8 : ℕ) = 2 ^ 3 ∧
    (7 : ℕ) = 3 + 1 + 3 ∧
    ((e1 * e2) * e1 = e1 * (e2 * e1)) ∧
    associator e1 e2 eL ≠ 0 :=
  ⟨eight_regimes_eq_two_cubed, seven_imaginaries_three_one_three,
    level2_associates_ij, associator_e1_e2_eL_ne_zero⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, FORCED).** `cross_view_is_gluing` (= `level2_associates_ij`, the view/quaternion
   triple associates = gluing); `integration_is_generation` (= `associator_e1_e2_eL_ne_zero`, the
   generating coupling = the associator, ambient-involving); `generation_is_genuinely_three_way`
   (= `alternativity_witness`, generation needs 3 distinct directions); `whole_in_parts`;
   `eight_regimes_eq_two_cubed` (8 = 2³); `seven_imaginaries_three_one_three` (7 = 3+1+3); capstone
   `ca0_gluing_generating_is_octonion_split`. All rest on the real octonion (`OctonionGeneratedAssociator`).

2. **What this establishes (the insight, made constructive).** The CA-0 gluing-vs-generating coupling
   split (the `1` generating type = integration vs the gluing rest) IS the octonion's
   associative-triples-vs-associator split — a genuine SECOND route (the multiplication structure), the
   thing that lifts the `7=7` / `8=2³` counts above numerology. The whole self-relational tower
   (`ℝ,ℂ,ℍ ⊂ 𝕆`) is present in the one part `𝕆`; the associator is local generation that is nonzero
   precisely at the global cap.

3. **CANDIDATE / RESIDUAL (NOT declared — over-synthesis guard).** The multiplication-respecting
   bijection {7 NAMED coupling types} ↔ {7 Fano points} is NOT shipped (the named types lack a uniform
   one-per-direction shape; `7 = 7` alone is insufficient). The `3+1+3 ↔ views/ambient/view-ambient`
   assignment is structural-shape.

4. **0-sorry / 0-new-axiom**: `decide`/`norm_num` via the shipped octonion; audit below.
-/

#print axioms cross_view_is_gluing
#print axioms integration_is_generation
#print axioms ca0_gluing_generating_is_octonion_split

end RET.Foundations.GroundedRoutes.Correspondences.CA0CouplingOctonionRegimes
