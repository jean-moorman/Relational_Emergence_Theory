/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheSharedFixedLocusIsTheBridgeScope — both septets' reversals lift the one shipped `dualScope`;
  each has exactly one **pointwise** fixed point and it sits at the bridge scope; and the operation
  septet's two extra fixed points are exactly the operations symmetric in the discrete–spectral pair
  — so the `1` against `3` is not a discrepancy but the difference between an element and a set

## What this closes

`TheTwoSeptetsHaveDifferentInvolutions` separates the septets by fixed-point count: the passage
reversal `rev` fixes one coupling, the septet exchange `opDual` fixes three operations, and an
equivariant bijection would have to match them. True, and it leaves the *shape* of the mismatch
unexplained — three against one could be arbitrary.

It is not arbitrary. Both reversals lift the same map, their **pointwise** fixed loci agree at one
element each, and the excess two are a phenomenon only a septet of *sets* can have.

## §1 — one map, two lifts

The shipped `dualScope` is the involution the mirror register induces on the three precision scopes
(`dualScope_is_induced_by_the_mirror`): it swaps `lossy` and `limitOnly` and fixes `finiteExact`.
Both septet reversals lift it:

  > `rev_lifts_dualScope` — `scopeAtPosition (site (rev c)) = dualScope (scopeAtPosition (site c))`;
  > `tDual_lifts_dualScope` — `scopeAt (tDual v) = dualScope (scopeAt v)`.

So the two reversals are not merely analogous. They are two lifts of one map, along two different
projections — a coupling to its position's scope, a trinary vertex to its own.

## §2 — the shared pointwise fixed locus is the bridge scope

`dualScope` fixes exactly one scope, `finiteExact` (`dualScope_fixes_only_the_bridge`). Downstairs:

* the coupling `rev` fixes exactly the phase coupling, and **its scope is `finiteExact`**
  (`the_rev_fixed_coupling_sits_at_the_bridge_scope`);
* the operation `opDual` fixes exactly one operation *pointwise* — the bridge singleton — and **its
  vertex's scope is `finiteExact`** (`the_pointwise_fixed_operation_sits_at_the_bridge_scope`).

One pointwise fixed point on each side, at the same scope, both lying over `dualScope`'s own unique
fixed point. That is the shared locus, and `the_shared_pointwise_locus` assembles it.

## §3 — the excess is setwise, and it is governed by the D–S pair

An operation is a *set* of vertices, so it can be fixed while its members move. Separating the two
notions accounts for the mismatch exactly:

  > `pointwise_fixed_is_the_bridge_singleton` — exactly **one** operation has every member fixed;
  > `opDual_fixed_iff_DS_symmetric` — an operation is fixed **iff it contains the discrete vertex
  > exactly when it contains the spectral one**.

The second is the whole story. The exchange swaps `D` and `S` and fixes `B`, so a set survives it
precisely when its `D`/`S` membership is symmetric: `{B}` vacuously, `{D,S}` and the whole trinary by
containing both. Three fixed operations, one of them pointwise, and the other two **exactly the ones
symmetric in the pair the coupling skeleton leaves unmediated** (`gen_DS_missing`).

So `3 = 1 + 2` splits as *one shared pointwise fixed point* plus *two D–S-symmetric sets*, and the
coupling septet has no counterpart to the second term for a structural reason: a coupling is not a set
of vertices, so "fixed while its members are swapped" is not a state it can be in.

## What is deliberately NOT claimed

**That the phase coupling *is* the `phi` edge.** It is tempting — `rev` fixes `Coupling.phase`, and
`phi_unique_DS` makes `phi` the unique `D → S` edge — and it would identify the two fixed loci
directly. But the tree carries **four** unrelated declarations spelled *phase*
(`CanonicalCouplingOrder.Coupling.phase`, `CA0Geom.MultiGraph.EdgeLabel.phi`,
`CA0.TheoremProper.CouplingClass.phase`, `WS5.SevenCouplings.CouplingType.Phase`), and
`CA0SkeletonIsTetrahedron.the_phase_and_collapse_fibres` shows the naive reading is wrong at the
taxonomy: the **phase class is empty** (`fiber_phase = 0`) and the bridge sends the `phi` edge to the
**GCC** cell. So "phase = the D–S edge" would be a name collision of exactly the kind
`MinimalBinaryIsTheOrientationCharacter` exists to refuse.

Nothing below uses it. The connection to the D–S pair is made on the operation side only, where `D`
and `S` are literal members of the carrier, and on the coupling side only through the scope — which
is shipped, and which is what both reversals actually lift.

## Honest scope

F (0-sorry, no `native_decide`, this module): the two lifts and their assembly; that `dualScope`'s
unique fixed scope is `finiteExact`; that the `rev`-fixed coupling and the pointwise-`opDual`-fixed
operation both sit there; the pointwise/setwise separation with its counts; the D–S symmetry
characterisation of the fixed set; and the arithmetic `3 = 1 + 2` split.

**NOT claimed:** any identification of the phase coupling with an edge or a taxonomy cell (see
above); nor that the shared pointwise locus constitutes a bridge between the septets — the two
obstructions of the previous module stand, and this one explains their shape rather than removing
them.

No classical import enters any statement.
-/

import RET.Convergence.TheTwoSeptetsHaveDifferentInvolutions
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheSharedFixedLocusIsTheBridgeScope

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Neuro.ScopeIsIndexedByTheVertex (Scope scopeAt scope_at_each_vertex)
open RET.Neuro.DualScopeIsTheRegisterExchange (dualScope dualScope_fixes_only_the_bridge)
open RET.Convergence.CanonicalCouplingOrder (Coupling site scopeAtPosition)
open RET.Convergence.ElementaryOperationsAreTheTrinarySubsets
  (TrinaryVertex ElemOp arity tDual opDual bridgeOnly discreteSpectralPair wholeTrinary)
open RET.Convergence.TheTwoSeptetsHaveDifferentInvolutions (rev rev_lifts_dualScope)

/-! ## §0 — the three trinary vertices, named -/

/-- The discrete vertex. -/
def vD : TrinaryVertex := ⟨Vertex.D, by decide⟩
/-- The bridge vertex. -/
def vB : TrinaryVertex := ⟨Vertex.B, by decide⟩
/-- The spectral vertex. -/
def vS : TrinaryVertex := ⟨Vertex.S, by decide⟩

/-- **F — the exchange swaps the two poles and fixes the bridge**, on the vertices themselves. -/
theorem tDual_on_the_three : tDual vD = vS ∧ tDual vS = vD ∧ tDual vB = vB := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ## §1 — one map, two lifts -/

/-- **F (re-exported) — the coupling reversal lifts `dualScope`.** -/
theorem coupling_lift (c : Coupling) :
    scopeAtPosition (site (rev c)) = dualScope (scopeAtPosition (site c)) :=
  rev_lifts_dualScope c

/-- **F — and so does the vertex exchange.** The scope at the exchanged vertex is the shipped dual of
the scope at the vertex. -/
theorem tDual_lifts_dualScope (v : TrinaryVertex) :
    scopeAt (tDual v).val = dualScope (scopeAt v.val) := by
  revert v; decide

/-- **F (assembled) — ONE MAP, TWO LIFTS.** The two septet reversals are two lifts of the single
shipped `dualScope`, along two different projections: a coupling to its position's scope, a trinary
vertex to its own. They are not analogous constructions; they lie over one map. -/
theorem one_map_two_lifts :
    (∀ c : Coupling, scopeAtPosition (site (rev c)) = dualScope (scopeAtPosition (site c))) ∧
    (∀ v : TrinaryVertex, scopeAt (tDual v).val = dualScope (scopeAt v.val)) :=
  ⟨coupling_lift, tDual_lifts_dualScope⟩

/-! ## §2 — the shared pointwise fixed locus -/

/-- **F (re-exported) — `dualScope` fixes exactly one scope.** -/
theorem the_dual_fixes_one_scope (s : Scope) : dualScope s = s ↔ s = Scope.finiteExact :=
  dualScope_fixes_only_the_bridge s

/-- **F — the coupling the passage reversal fixes sits at the bridge scope.** -/
theorem the_rev_fixed_coupling_sits_at_the_bridge_scope :
    scopeAtPosition (site Coupling.phase) = Scope.finiteExact := by decide

/-- **F (re-exported) — and the bridge vertex carries that same scope.** -/
theorem the_bridge_vertex_scope : scopeAt Vertex.B = Scope.finiteExact :=
  scope_at_each_vertex.2.1

/-- **F — so does the vertex of the pointwise-fixed operation.** -/
theorem the_pointwise_fixed_operation_sits_at_the_bridge_scope :
    scopeAt vB.val = Scope.finiteExact := the_bridge_vertex_scope

/-- **F (assembled) — THE SHARED LOCUS.** `dualScope` fixes exactly the bridge scope; the coupling
reversal's unique fixed coupling sits there; and the vertex of the operation septet's
pointwise-fixed operation sits there too. One pointwise fixed point on each side, over one fixed
scope. -/
theorem the_shared_pointwise_locus :
    (∀ s : Scope, dualScope s = s ↔ s = Scope.finiteExact) ∧
    scopeAtPosition (site Coupling.phase) = Scope.finiteExact ∧
    scopeAt vB.val = Scope.finiteExact :=
  ⟨the_dual_fixes_one_scope, the_rev_fixed_coupling_sits_at_the_bridge_scope,
   the_pointwise_fixed_operation_sits_at_the_bridge_scope⟩

/-! ## §3 — pointwise against setwise -/

/-- An operation is **pointwise fixed** when the exchange fixes every vertex it relates — a strictly
stronger condition than the operation being fixed as a set. -/
def PointwiseFixed (o : ElemOp) : Prop := ∀ v ∈ o.val, tDual v = v

instance (o : ElemOp) : Decidable (PointwiseFixed o) := by
  unfold PointwiseFixed; infer_instance

/-- **F — pointwise fixed implies fixed.** The two notions are ordered, so the counts below compare. -/
theorem pointwise_implies_fixed (o : ElemOp) (h : PointwiseFixed o) : opDual o = o := by
  refine Subtype.ext ?_
  show o.val.image tDual = o.val
  refine Finset.image_congr h |>.trans ?_
  exact Finset.image_id

/-- **F — EXACTLY ONE OPERATION IS POINTWISE FIXED**, and it is the bridge singleton. -/
theorem pointwise_fixed_is_the_bridge_singleton (o : ElemOp) :
    PointwiseFixed o ↔ o = bridgeOnly := by
  revert o; decide

/-- **F — so the pointwise count is one**, matching the coupling reversal's fixed count exactly. -/
theorem pointwise_fixed_card : Fintype.card {o : ElemOp // PointwiseFixed o} = 1 := by decide

/-- **F — and the other two fixed operations are NOT pointwise fixed.** They survive the exchange as
sets while their members move. -/
theorem the_other_two_are_setwise_only :
    (opDual discreteSpectralPair = discreteSpectralPair ∧ ¬ PointwiseFixed discreteSpectralPair) ∧
    (opDual wholeTrinary = wholeTrinary ∧ ¬ PointwiseFixed wholeTrinary) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> decide

/-! ## §4 — the fixed set is exactly the D–S-symmetric operations -/

/-- **F — AN OPERATION IS FIXED IFF IT TREATS THE TWO POLES ALIKE.** The exchange swaps the discrete
and spectral vertices and fixes the bridge, so a set survives it precisely when its membership of the
two poles agrees. This is the whole fixed set, characterised by the pair alone. -/
theorem opDual_fixed_iff_DS_symmetric (o : ElemOp) :
    opDual o = o ↔ (vD ∈ o.val ↔ vS ∈ o.val) := by
  revert o; decide

/-- **F — the two setwise-only fixed operations are exactly the ones containing both poles.** -/
theorem setwise_only_contain_both_poles :
    (vD ∈ discreteSpectralPair.val ∧ vS ∈ discreteSpectralPair.val) ∧
    (vD ∈ wholeTrinary.val ∧ vS ∈ wholeTrinary.val) ∧
    (vD ∉ bridgeOnly.val ∧ vS ∉ bridgeOnly.val) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> decide

/-- **F — THE SPLIT: `3 = 1 + 2`.** Three fixed operations: one pointwise fixed — the bridge
singleton, matching the coupling reversal's single fixed point — and two fixed only as sets, exactly
the operations containing both poles. -/
theorem the_three_split_as_one_plus_two :
    Fintype.card {o : ElemOp // opDual o = o} = 3 ∧
    Fintype.card {o : ElemOp // PointwiseFixed o} = 1 ∧
    Fintype.card {c : Coupling // rev c = c} = 1 ∧
    (∀ o : ElemOp, opDual o = o ↔ (vD ∈ o.val ↔ vS ∈ o.val)) := by
  refine ⟨?_, pointwise_fixed_card, ?_, opDual_fixed_iff_DS_symmetric⟩
  · exact RET.Convergence.TheTwoSeptetsHaveDifferentInvolutions.opDual_fixed_card
  · exact RET.Convergence.TheTwoSeptetsHaveDifferentInvolutions.rev_fixed_card

/-! ## §5 — the D–S pair is the architecture's unmediated pair -/

/-- **F (re-exported) — and that pair is the one the coupling skeleton leaves without a generating
edge.** So the operations the exchange fixes beyond the shared pointwise locus are exactly those
symmetric in the architecture's own gap. -/
theorem the_pair_is_unmediated :
    ¬ RET.Convergence.CA0SkeletonIsTetrahedron.GenAdj Vertex.D Vertex.S :=
  RET.Convergence.CA0SkeletonIsTetrahedron.gen_DS_missing

/-- **F (assembled) — the excess, placed.** The fixed set is characterised by D–S symmetry; the two
non-pointwise members are the operations containing both poles; and the pair they are symmetric in is
the one with no generating edge, reached only through the bridge. -/
theorem the_excess_is_the_unmediated_pair :
    (∀ o : ElemOp, opDual o = o ↔ (vD ∈ o.val ↔ vS ∈ o.val)) ∧
    (vD ∈ discreteSpectralPair.val ∧ vS ∈ discreteSpectralPair.val) ∧
    ¬ RET.Convergence.CA0SkeletonIsTetrahedron.GenAdj Vertex.D Vertex.S ∧
    (RET.Convergence.CA0SkeletonIsTetrahedron.GenAdj Vertex.D Vertex.B ∧
      RET.Convergence.CA0SkeletonIsTetrahedron.GenAdj Vertex.B Vertex.S) :=
  ⟨opDual_fixed_iff_DS_symmetric, ⟨setwise_only_contain_both_poles.1.1,
    setwise_only_contain_both_poles.1.2⟩, the_pair_is_unmediated,
   RET.Convergence.CA0SkeletonIsTetrahedron.gen_bridge_path⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — the shared fixed locus is the bridge scope, and the excess is setwise.**

(i) Both septet reversals lift the one shipped `dualScope`, along two different projections — a
coupling to its position's scope, a trinary vertex to its own. They lie over one map.
(ii) `dualScope` fixes exactly the bridge scope. The coupling reversal's unique fixed coupling sits
there, and so does the vertex of the operation septet's unique **pointwise** fixed operation: one
pointwise fixed point on each side, over one fixed scope.
(iii) Pointwise and setwise fixity are genuinely different for a septet of sets: exactly one
operation is pointwise fixed, and the other two survive as sets while their members move.
(iv) The fixed set is characterised by the poles alone — an operation is fixed **iff** it contains the
discrete vertex exactly when it contains the spectral one — so the two extra fixed points are exactly
the operations symmetric in the discrete–spectral pair.
(v) That pair is the one the coupling skeleton leaves with no generating edge.

So `3` against `1` is `1 + 2` against `1`: the shared pointwise locus, plus a term only a septet of
sets can carry. The coupling septet has no counterpart because a coupling is not a set of vertices. -/
theorem the_shared_fixed_locus_is_the_bridge_scope :
    ((∀ c : Coupling, scopeAtPosition (site (rev c)) = dualScope (scopeAtPosition (site c))) ∧
      (∀ v : TrinaryVertex, scopeAt (tDual v).val = dualScope (scopeAt v.val))) ∧
    (∀ s : Scope, dualScope s = s ↔ s = Scope.finiteExact) ∧
    (scopeAtPosition (site Coupling.phase) = Scope.finiteExact ∧
      scopeAt vB.val = Scope.finiteExact) ∧
    (∀ o : ElemOp, PointwiseFixed o ↔ o = bridgeOnly) ∧
    (Fintype.card {o : ElemOp // PointwiseFixed o} = 1 ∧
      Fintype.card {c : Coupling // rev c = c} = 1 ∧
      Fintype.card {o : ElemOp // opDual o = o} = 3) ∧
    (∀ o : ElemOp, opDual o = o ↔ (vD ∈ o.val ↔ vS ∈ o.val)) ∧
    (¬ RET.Convergence.CA0SkeletonIsTetrahedron.GenAdj Vertex.D Vertex.S) :=
  ⟨one_map_two_lifts, the_dual_fixes_one_scope,
   ⟨the_rev_fixed_coupling_sits_at_the_bridge_scope,
    the_pointwise_fixed_operation_sits_at_the_bridge_scope⟩,
   pointwise_fixed_is_the_bridge_singleton,
   ⟨pointwise_fixed_card, the_three_split_as_one_plus_two.2.2.1,
    the_three_split_as_one_plus_two.1⟩,
   opDual_fixed_iff_DS_symmetric, the_pair_is_unmediated⟩

/-! ## Axiom footprint -/

#print axioms tDual_on_the_three
#print axioms coupling_lift
#print axioms tDual_lifts_dualScope
#print axioms one_map_two_lifts
#print axioms the_dual_fixes_one_scope
#print axioms the_rev_fixed_coupling_sits_at_the_bridge_scope
#print axioms the_bridge_vertex_scope
#print axioms the_shared_pointwise_locus
#print axioms pointwise_implies_fixed
#print axioms pointwise_fixed_is_the_bridge_singleton
#print axioms pointwise_fixed_card
#print axioms the_other_two_are_setwise_only
#print axioms opDual_fixed_iff_DS_symmetric
#print axioms setwise_only_contain_both_poles
#print axioms the_three_split_as_one_plus_two
#print axioms the_pair_is_unmediated
#print axioms the_excess_is_the_unmediated_pair
#print axioms the_shared_fixed_locus_is_the_bridge_scope

end RET.Convergence.TheSharedFixedLocusIsTheBridgeScope
