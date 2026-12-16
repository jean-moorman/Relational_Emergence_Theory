/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.Correspondences.CA0CompositionMaximalAssociative:
  morphism-composition (associative) maxes out at a Fano line; generation must exit it

**The morphism-composition step (2026-06-06).** Category composition is associative; octonion
multiplication is associative EXACTLY on the Fano lines (`CA0FanoIncidence`). So the cross-view category
(objects `D,B,S`; `X_DB : D→B`, `X_BS : B→S`, composite `X_DS = X_BS∘X_DB`) — whose composition is
associative — can be modelled by octonion multiplication only on a Fano line. This module records the
consequence: the cross-view line `{e1,e2,e3} = {i,j,k}` is associative (composes), and adjoining ANY
off-line unit to `{e1,e2}` breaks associativity. So the composable (gluing) structure is **maximal at the
Fano line**, and generation (the associator) is the obstruction to extending composition past it.

**Grade.** A maximality corollary: it assembles the already-decided `CA0FanoIncidence` facts (associator
`= 0` on the line, `≠ 0` on the off-line triples through `{e1,e2}`) into a "for all four off-line units"
maximality statement. Modest — it does not construct the category-theoretic embedding itself (see RESIDUAL).

## REAL vs RESIDUAL

REAL (0-sorry): `crossview_line_associative` (the cross-view line composes); `offline_units_break_associativity`
(each of the 4 off-line units, adjoined to `{e1,e2}`, gives a nonzero associator); `crossview_maximal_associative`
(assembled maximality: the line is associative and cannot be extended by any off-line unit).

RESIDUAL (the genuine fuller derivation, not built here): the category-theoretic embedding proper — the
cross-view category as a faithful functor into the quaternion subgroup `Q₈ ⊂ O₁₆` (the octonion unit
Moufang loop), and the statement that the full coupling structure (with generation) is the NON-associative
Moufang loop `O₁₆`, which is not a category. That is the substantive next step; this module ships only the

## R-α verification: see §R-alpha subsection at module bottom.
-/

import RET.Foundations.GroundedRoutes.Correspondences.CA0FanoIncidence
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.CA0CompositionMaximalAssociative

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Foundations.GroundedRoutes.Correspondences.CA0FanoIncidence

/-- **REAL — the cross-view line composes (is associative).** `associator e1 e2 e3 = 0`: the cross-view
triple `{i,j,k}` is an associative `ℍ`-subalgebra, so the cross-view category composition
`X_DS = X_BS ∘ X_DB` is well-defined there. -/
theorem crossview_line_associative : associator e1 e2 e3 = 0 :=
  fano_lines_associate.1

/-- **REAL — adjoining any off-line unit to `{e1,e2}` breaks associativity.** For each of the four units
off the cross-view line — `eL (=ℓ), e5 (=iℓ), e6 (=jℓ), e7 (=kℓ)` — the triple `{e1, e2, ·}` has a
nonzero associator. So none can be added to the cross-view pair while preserving associativity. -/
theorem offline_units_break_associativity :
    associator e1 e2 eL ≠ 0 ∧ associator e1 e2 e5 ≠ 0 ∧
    associator e1 e2 e6 ≠ 0 ∧ associator e1 e2 e7 ≠ 0 :=
  ⟨non_lines_generate.1, non_lines_generate.2.1,
    non_lines_generate.2.2.1, non_lines_generate.2.2.2.1⟩

/-- **REAL (assembled) — the cross-view line is a MAXIMAL associative (composable) structure.** It
associates (`crossview_line_associative`), and adjoining any of the four off-line units to `{e1,e2}`
breaks associativity (`offline_units_break_associativity`). So the composable/gluing structure cannot be
extended past the Fano line; generation (the associator on every off-line triple) is exactly the
obstruction to enlarging the composition. -/
theorem crossview_maximal_associative :
    associator e1 e2 e3 = 0 ∧
    (associator e1 e2 eL ≠ 0 ∧ associator e1 e2 e5 ≠ 0 ∧
     associator e1 e2 e6 ≠ 0 ∧ associator e1 e2 e7 ≠ 0) :=
  ⟨crossview_line_associative, offline_units_break_associativity⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, corollary of `CA0FanoIncidence`).** `crossview_line_associative` (the cross-view line
   composes, `= fano_lines_associate.1`); `offline_units_break_associativity` (each off-line unit adjoined
   to `{e1,e2}` gives a nonzero associator, from `non_lines_generate`); `crossview_maximal_associative`
   (the maximality assembly).

2. **What this establishes (modest).** Composition (associative) maxes out at the Fano line: the cross-view
   category composes on `{i,j,k}`, and no off-line unit can be adjoined to `{e1,e2}` keeping associativity.
   Generation (the associator on off-line triples) is the obstruction to extending composition. This is the
   morphism-composition insight as a maximality corollary — it assembles decided facts, it does NOT build
   the category-theoretic embedding.

3. **RESIDUAL (the substantive next step, not built).** The faithful functor from the cross-view category
   into the quaternion subgroup `Q₈ ⊂ O₁₆`, and the full coupling structure as the non-associative Moufang

4. **0-sorry / 0-new-axiom**: reuses `CA0FanoIncidence`; audit below.
-/

#print axioms crossview_line_associative
#print axioms crossview_maximal_associative

end RET.Foundations.GroundedRoutes.Correspondences.CA0CompositionMaximalAssociative
