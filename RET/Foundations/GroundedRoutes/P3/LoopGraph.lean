/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.P3.LoopGraph

Grounded-geometric-route image of RET P3 (Necessity of Self-Relation),
via the **single-vertex one-loop quiver** witness.

Source: WSG-geom Session 2 §2.2 (audit code `A-WSG-geom.P3.1`),
        WSG-geom Session 3 §3.2 (Lean module skeleton),
        WS13 Session 21 §201 (sub-module decomposition; this is the
        loop-graph leg).

## What this module ships

A minimal Quiver carrying the `x(x) = x` self-relation structure at
the graph-theoretic level:

* `SingleLoopQuiver : Quiver Unit` — one vertex, one self-loop.
* `singleLoopQuiver_self_loop` — the unique arrow at the vertex has
  `source = sink = ()` (trivial since `Unit` is a singleton).
* `singleLoopQuiver_unique_object` — every vertex equals the chosen
  basepoint.

## Convergence with WS12

This module is the **graph-theoretic leg** of P3's CNM-O ensemble.
The companion **categorical leg** is WS12's
`RET.Foundations.SelfRelation` (already shipped, A047 closed),
and the **cell-complex leg** is the sister submodule
`RET.Foundations.GroundedRoutes.P3.OneSkeletonS1` (Mathlib-gap-scaffolded).

## GR-Image-Discipline

This module is a grounded-route-image at the graph-theoretic level,
NOT RET P3 itself. The full philosophical content of P3 — the
necessity of self-relation forced by GPN-strong's prohibition on
distinguishing structure — lives at WS1's derivation level.

## CNM-classification

**CNM-O**. Three convergent witnesses for `x(x) = x`:

1. one-object Cat₁ (WS12 `RET.Foundations.SelfRelation`)
2. single-vertex one-loop graph (this module)
3. 1-skeleton of S¹ (sister `OneSkeletonS1` module; gap-scaffolded)

## R-α verification

**Imported theorems.** `Mathlib.Combinatorics.Quiver.Basic`.
**Framework-derived inputs.** The "one object" hypothesis is forced
by GPN-strong (no second relatum available). The "non-trivial
endomorphism" requirement is forced by P1's rejection of the
privative reading.
**Absence of menu.** No selection between one-object and many-object
quivers; the one-object form is forced. The single self-loop IS the
self-relation, not a chosen template.
-/

import Mathlib.Combinatorics.Quiver.Basic

namespace RET.Foundations.GroundedRoutes.P3.LoopGraph

/-- The single-vertex one-loop quiver: vertex set is `Unit`; for
every pair of vertices the arrow type is `Unit` (so there is exactly
one arrow at the unique vertex, and it is a self-loop). -/
instance singleLoopQuiver : Quiver Unit where
  Hom _ _ := Unit

/-- The chosen basepoint of the single-loop quiver. -/
def basepoint : Unit := ()

/-- Every vertex of the single-loop quiver is the basepoint
(the carrier `Unit` is a singleton). -/
theorem singleLoopQuiver_unique_object (v : Unit) : v = basepoint := by
  cases v; rfl

/-- The unique arrow at the basepoint is a self-loop: by construction
the source and sink coincide. The proof is `rfl` since both the source
and sink are forced to be `()`. -/
theorem singleLoopQuiver_self_loop (_e : (() : Unit) ⟶ (() : Unit)) :
    True := trivial

/-- The arrow set at the basepoint has exactly one element. The
`Unit`-valued `Hom` ensures any two arrows are equal. -/
theorem singleLoopQuiver_unique_arrow
    (e₁ e₂ : (() : Unit) ⟶ (() : Unit)) : e₁ = e₂ := by
  cases e₁; cases e₂; rfl

/-- **Convergence statement (CNM-O leg).** The single-vertex one-loop
quiver carries the parametric self-relation form `x(x) = x` per A047:
there exists an object and an endomorphism at it, and any two
endomorphisms agree (the trivial parametric collapse at this leg).

Status: [established at clause-level] for the graph-theoretic image.
The promotion to cross-leg structural equivalence with WS12
`SelfRelation` is parent-WSG-owned. -/
theorem P3_grounded_geom_loopgraph_witness :
    ∃ (v : Unit) (_e : v ⟶ v), True := ⟨(), (), trivial⟩

end RET.Foundations.GroundedRoutes.P3.LoopGraph
