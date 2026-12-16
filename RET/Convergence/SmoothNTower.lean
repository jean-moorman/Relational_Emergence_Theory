/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.SmoothNTower: the lattice-quotient covering ℝⁿ → ℝⁿ/L
in one stroke, for every finite n

**WS13 leg-(i) `IsCoveringMap` closure + the Smooth_n tower in one stroke**
(WS13_findings.md §668–§669; routed by maintainer per drafts/2026-05-29_reframe-
first-pivot/05_COVERING_VIA_DISCRETE_QUOTIENT.md).

## §669 SetLike↔Set-subtype coercion-bridge attempts

S183 build-err at line 83. S184 attempt-1 with `set L := ...` + term-mode
`have hd : IsDiscrete ((L : Set E)) := DiscreteTopology.isDiscrete`: shifted
the failure from line 83 to line 105 (`DiscreteTopology ↑↑L`) — same defeq
mismatch but moved to the `have` step.

S184 attempt-2 (this commit): supply the `IsDiscrete` hypothesis by routing
through `Set.Subsingleton.isDiscrete` is wrong (the lattice isn't a subsingleton).
The correct bridge: use `inferInstanceAs (DiscreteTopology ↥(↑L : Set E))`
on a typing of the SetLike-as-Set coercion to force unification, then call
`DiscreteTopology.isDiscrete` against that named instance.

## Native target choice

Native target `ℝⁿ ⧸ L` (`E ⧸ L.toAddSubgroup` for any `[Finite ι]`-indexed
basis `b : Basis ι ℝ E`). Product presentation `(ℝ/ℤ)ⁿ` is a derived
presentation (separate transport via presentation isomorphism).

## Honest scope

* **Shipped on build-clean**: `lattice_isCoveringMap` for any `[Finite ι]`
  basis. Endpoints: n=2 (Smooth_2), n=4 (3+1 spacetime).
* **NOT shipped**: smooth-manifold-with-corners typeclass, metric tensor,
  orientation bundle, Wick-rotation forcing — WS6/WS16 substantive content.

## R-α verification: see §R-alpha at module bottom
-/

import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Algebra.Group.Quotient

namespace RET.Convergence.SmoothNTower

open Submodule Module

/-! ## The general lattice-quotient covering for any [Finite ι] basis -/

/-- **The lattice-quotient covering map ℝⁿ → ℝⁿ/L is a covering map**,
for any `[Finite ι]`-indexed basis `b : Basis ι ℝ E` on a normed real space.

Discharges via `AddSubgroup.isAddQuotientCoveringMap_of_comm` +
`IsAddQuotientCoveringMap.isCoveringMap` (Mathlib `Topology/Covering/
Quotient.lean`); the lattice discreteness `DiscreteTopology L` is the FREE
ZLattice instance (Mathlib `Algebra/Module/ZLattice/Basic.lean`). -/
theorem lattice_isCoveringMap
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    (b : Basis ι ℝ E) :
    IsCoveringMap
      (QuotientAddGroup.mk (s := (span ℤ (Set.range b)).toAddSubgroup)) := by
  set L : AddSubgroup E := (span ℤ (Set.range b)).toAddSubgroup with hL
  -- Force the SetLike-CoeSort and Set-subtype coercions to unify by giving
  -- the `DiscreteTopology` instance an explicit Set-subtype-form type
  -- ascription. The FREE ZLattice instance gives us `DiscreteTopology ↥L`;
  -- via SetLike defeq, `↥(↑L : Set E) = ↥L`, so `inferInstanceAs` succeeds.
  haveI : DiscreteTopology ((L : Set E) : Type _) :=
    inferInstanceAs (DiscreteTopology L)
  have hd : IsDiscrete ((L : Set E)) := DiscreteTopology.isDiscrete
  exact (AddSubgroup.isAddQuotientCoveringMap_of_comm L hd).isCoveringMap

/-! ## n = 2: the Smooth_2 native endpoint -/

theorem latticeT2_isCoveringMap :
    IsCoveringMap
      (QuotientAddGroup.mk
        (s := (span ℤ
          (Set.range (Pi.basisFun ℝ (Fin 2)))).toAddSubgroup)) :=
  lattice_isCoveringMap (Pi.basisFun ℝ (Fin 2))

/-! ## n = 4: the 3+1 spacetime manifold -/

theorem latticeT4_isCoveringMap :
    IsCoveringMap
      (QuotientAddGroup.mk
        (s := (span ℤ
          (Set.range (Pi.basisFun ℝ (Fin 4)))).toAddSubgroup)) :=
  lattice_isCoveringMap (Pi.basisFun ℝ (Fin 4))

/-! ## §R-alpha — R-α verification subsection

1. **One-stroke Smooth_n leg discharge** via
   `AddSubgroup.isAddQuotientCoveringMap_of_comm` +
   `IsAddQuotientCoveringMap.isCoveringMap` with `DiscreteTopology.isDiscrete`
   bridging `DiscreteTopology L → IsDiscrete (L : Set E)`. FREE ZLattice
   instance for `[Finite ι]`.


2. **Smooth_n dissolution**: SAME `lattice_isCoveringMap` for every n;
   `[Finite (Fin n)]` automatic.

3. **Convergence-not-dependence** (Principle XVI/XXIII): WS16's
   ∞-categorical Smooth_2 specification is cited, not imported.

4. **No-menu (Principle XI)**: `Pi.basisFun ℝ (Fin n)` is the standard
   basis distinguished by the Pi structure; not a menu choice.

5. **0-sorry / 0-axiom** on build-clean.
-/

end RET.Convergence.SmoothNTower
