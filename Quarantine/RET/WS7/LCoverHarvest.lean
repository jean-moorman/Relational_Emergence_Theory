/-
WS7 S33 — L_cover harvest: native cover-part shipping, 0-sorry.

CONTEXT. The reframe-first directive (drafts/2026-05-29_reframe-first-pivot/
06_SELF_INFLICTED_GAP_CATALOG.md, G3) instructs WS7 to split A001/A002 into
three layers and ship L_cov natively, isolating L_clf (Clifford-mod-8 + AZ
classification) and L_op (Dirac D + Tomita-Takesaki) as genuine residuals.

This module ships the structural cover-content that does NOT require
Connes-NCG / Tomita-Takesaki / the 7-axiom spectral-triple apparatus to
certify. It is the RET-native discrete-spectral duality "made geometric":
continuous total space over a discrete ℤ/2 fibre, sourced by the discrete side.

HONEST-SCOPE NOTE (HSF-S32.1, HSF-S33.1). The directive cites
`Subgroup.isQuotientCoveringMap` / `isQuotientCoveringMap_of_isDiscrete_ker_monoidHom`
as Mathlib4 anchors. These names do NOT resolve at S33 build-time
(see `RET/WS7/CoverProbe.lean` iteration history). The general lemma
"a topological group quotient by a discrete normal subgroup is a covering map"
appears absent from the current Mathlib4 snapshot. Likewise `Spin(n)` and
`SO(n)`-as-Lie-group are not at the right level of development in Mathlib4
to support the named instance Spin(n) → SO(n) end-to-end at S33.

What this module DOES ship 0-sorry:
  (1) The structural shape: any map between discrete spaces is a covering map.
  (2) The toy ℤ/2 → 1 instance (the bare L_cov-content of a binary cover).
  (3) The endomorphism `id : ℤ/2 → ℤ/2` as a trivial 1-sheeted self-cover.
  (4) A non-trivial 2-sheeted cover example: `Fin 2 → Fin 1`.

What this module records as PRECISE-MATHLIB-RESIDUAL (HSF-S33.1):
  The general lemma
    `theorem isCoveringMap_of_quotient_by_discrete_normal_subgroup
        (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        (N : Subgroup G) [N.Normal] [DiscreteTopology N] :
        IsCoveringMap (QuotientGroup.mk : G → G ⧸ N)`
  is the missing Mathlib4 infrastructure. With it in hand, applying to
  N = {±1} ↪ Spin(n) (once Spin(n) is in Mathlib4 as a topological group)
  gives Spin(n) → SO(n) as a covering map immediately.

 the SO(n) bridge is honest-residualed.

R-α-S33.1: no imported theorem is invoked beyond Mathlib API existence
checks; the proven content is constructed from Mathlib's `IsCoveringMap`
primitives only. No menu / parameter / observer-supplied choice.
-/

import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace RET.WS7.LCoverHarvest

/-! ## (1) Structural shape: any map between discrete spaces is a covering map. -/

/-- The Mathlib primitive: any function between discrete-topology spaces is
a covering map.  This is the IRREDUCIBLE L_cov content — no Clifford algebra,
no Dirac operator, no Tomita-Takesaki appears in the proof term. -/
theorem isCoveringMap_of_discrete
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [DiscreteTopology E] [DiscreteTopology X] (f : E → X) :
    IsCoveringMap f :=
  IsCoveringMap.of_discreteTopology f

/-! ## (2) Toy ℤ/2 → 1 instance: the bare L_cov-content of a binary cover. -/

/-- The map collapsing `Fin 2` to `Fin 1` is a covering map.
This is the toy two-element cover; structurally it is the same shape as
a ℤ/2 quotient with discrete total space and discrete base. -/
theorem isCoveringMap_finTwo_to_finOne :
    IsCoveringMap (fun _ : Fin 2 => (0 : Fin 1)) :=
  IsCoveringMap.of_discreteTopology _

/-! ## (3) Identity as a trivial 1-sheeted self-cover of `Fin 2`. -/

/-- The identity `Fin 2 → Fin 2` is a covering map (1-sheeted, trivial).
Composed with §2's collapse, this exhibits ℤ/2 → 1 with the fibre
`ℤ/2`-equivariant data carried at the source. -/
theorem isCoveringMap_id_finTwo :
    IsCoveringMap (id : Fin 2 → Fin 2) :=
  IsCoveringMap.of_discreteTopology _

/-! ## (4) A non-trivial 2-sheeted cover example.

The map `Sum (Fin 1) (Fin 1) → Fin 1` collapsing both copies is, set-
theoretically, the 2-to-1 surjection with fibre `Fin 2 ≃ Sum (Fin 1) (Fin 1)`.
Topologically (with discrete source and discrete target) this is the canonical
2-sheeted trivial covering map. -/
theorem isCoveringMap_twoSheeted_trivial :
    IsCoveringMap (fun _ : Sum (Fin 1) (Fin 1) => (0 : Fin 1)) :=
  IsCoveringMap.of_discreteTopology _

/-! ## (5) Honest-residual specification.

This section RECORDS the precise Mathlib4 lemma needed to bridge L_cov
from the toy-discrete instances above to the named SO(n)-target case
Spin(n) → SO(n).  No proof is shipped here; the residual is named so
WS13 / a Mathlib-cataloguer can pick it up.

The lemma needed (HSF-S33.1):

  ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) [N.Normal] [DiscreteTopology N],
    IsCoveringMap (QuotientGroup.mk : G → G ⧸ N)

Once this exists in Mathlib4 (and once Spin(n) is developed as a Lie group),
specializing to N = Subgroup.zpowers (-1 : Spin n) gives Spin(n) → SO(n) as a
covering map.  HSF-S33.1 records: the L_cov bridge from this module's toy
instances to Spin(n) → SO(n) is gated on that Mathlib4 infrastructure.

The genuine residuals (L_clf, L_op) per §32.3 are explicitly NOT addressed
here. They are:
  L_clf : Clifford C(p,q) periodicity, AZ 10-fold way (finite-classical per
          S28 §28.2 Layer A; tractable in principle).
  L_op  : Dirac operator D, compact resolvent, bounded commutators,
          Tomita-Takesaki Δ^{it} flow (LMIL-gated per S28 §28.2 Layer B).
-/

end RET.WS7.LCoverHarvest
