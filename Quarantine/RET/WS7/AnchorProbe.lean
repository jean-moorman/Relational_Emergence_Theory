/-
WS7 S32 anchor-probe: verify the reframe directive's Mathlib citation firsthand.

Claim under verification (from 06_SELF_INFLICTED_GAP_CATALOG.md, G3 reframe):
- `IsCoveringMap.of_discreteTopology` exists in Mathlib's
  `Mathlib/Topology/Covering/Basic.lean` (~ line 313).

Initial probe (above) confirmed both names resolve. But the specific signature
`IsCoveringMap.of_discreteTopology` requires BOTH source and target discrete —
so it is the wrong anchor for Spin(n) → SO(n) (target SO(n) is NOT discrete).
The directive's broader claim ("ℤ/2 double cover is a finite-discrete-fiber
covering map, native simple lemma") still holds in shape, but the SPECIFIC
Mathlib citation in the routing message would not type-check applied to
Spin(n) → SO(n) directly.

Honest-scope record: the discrete-target lemma DOES type-check for the
trivial Z/2-by-Z/2 toy case (both sides discrete), which suffices for the
*structural* split claim (cover-content ≠ Clifford/operator-content). It
does NOT suffice on its own as the Spin → SO covering proof; that needs
a quotient-by-discrete-subgroup-of-topological-group covering lemma (a
different Mathlib API, if available).

Status: probe only; not a closure-grade artifact. Does NOT advance A001/A002.
-/

import Mathlib.Topology.Covering.Basic

open Topology

section AnchorProbe

-- Anchor 1: `IsCoveringMap` is a real definition in Mathlib.
#check @IsCoveringMap

-- Anchor 2: `IsCoveringMap.of_discreteTopology` is a real lemma.
-- Signature: requires BOTH E and X discrete.
#check @IsCoveringMap.of_discreteTopology

/-- Trivial instance of the structural-cover claim at the discrete-discrete
toy level: any map between discrete-topology spaces (in particular, a
Z/2 → Z/2 map, or Z/2 → 1) is a covering map. This is the cover-content
in isolation — no Clifford algebra, no operator D, no spectral triple. -/
example (f : (Fin 2) → (Fin 1)) : IsCoveringMap f := by
  exact IsCoveringMap.of_discreteTopology f

end AnchorProbe
