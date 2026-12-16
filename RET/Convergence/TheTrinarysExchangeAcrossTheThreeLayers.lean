/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheTrinarysExchangeAcrossTheThreeLayers — adjacency is preserved by every relabelling of the
  vertices, the generator step relation by the identity alone and by no reversal, and the relatings by
  the identity and the exchange `D ↔ S`

## Three layers, three answers

* **adjacency** is preserved by every relabelling
  (`TheClosingFigureIsTheArenasOwn.adjacency_alone_does_not_pin_it`, re-exported as
  `adjacency_is_preserved_by_every_relabelling`);
* **the generator step relation** is preserved only by the identity
  (`TheClosingFigureIsTheArenasOwn.arena_is_rigid`, re-exported as `the_step_relation_is_rigid`), and no
  relabelling reverses it (`TheTrinarysOnlyExchangeIsTheReversal.the_step_relation_admits_no_reversal`);
* **the relatings** admit exactly the identity and the exchange
  (`TheTrinarysOnlyExchangeIsTheReversal.respects_iff`).

These declarations were §5 of `TheTrinarysOnlyExchangeIsTheReversal`; they are stated here because they
need `TheClosingFigureIsTheArenasOwn`, which that module no longer imports.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheTrinarysOnlyExchangeIsTheReversal
import RET.Convergence.TheClosingFigureIsTheArenasOwn
import Mathlib

namespace RET.Convergence.TheTrinarysExchangeAcrossTheThreeLayers

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Neuro.DirectedSkeletonAndTheBridgeCut (GenStep)
open RET.Convergence.TheTrinarysOnlyExchangeIsTheReversal
  (RespectsRelatings trinaryExchange respects_iff the_step_relation_admits_no_reversal)

/-- **F (re-exported) — adjacency is preserved by every relabelling.** -/
theorem adjacency_is_preserved_by_every_relabelling (σ : Equiv.Perm Vertex) (u v : Vertex) :
    RET.Convergence.CA0SkeletonIsTetrahedron.Adj (σ u) (σ v) ↔
      RET.Convergence.CA0SkeletonIsTetrahedron.Adj u v :=
  RET.Convergence.TheClosingFigureIsTheArenasOwn.adjacency_alone_does_not_pin_it σ u v

/-- **F (re-exported) — the generator step relation is preserved only by the identity.** -/
theorem the_step_relation_is_rigid (σ : Equiv.Perm Vertex)
    (h : RET.Convergence.TheClosingFigureIsTheArenasOwn.PreservesStep σ) : ∀ v, σ v = v :=
  RET.Convergence.TheClosingFigureIsTheArenasOwn.arena_is_rigid σ h

/-- **F (capstone) — the trinary's exchange across the three layers.**
(i) Every relabelling preserves adjacency.
(ii) A relabelling preserving the generator step relation is the identity, and no relabelling reverses
the step relation.
(iii) A relabelling respecting the relatings is the identity or the exchange `D ↔ S`. -/
theorem the_trinarys_exchange_across_the_three_layers :
    (∀ (σ : Equiv.Perm Vertex) (u v : Vertex),
      RET.Convergence.CA0SkeletonIsTetrahedron.Adj (σ u) (σ v) ↔
        RET.Convergence.CA0SkeletonIsTetrahedron.Adj u v) ∧
    (∀ σ : Equiv.Perm Vertex,
      RET.Convergence.TheClosingFigureIsTheArenasOwn.PreservesStep σ → ∀ v, σ v = v) ∧
    (¬ ∃ σ : Equiv.Perm Vertex, ∀ u v : Vertex, GenStep (σ u) (σ v) ↔ GenStep v u) ∧
    (∀ σ : Equiv.Perm Vertex, RespectsRelatings σ ↔ σ = 1 ∨ σ = trinaryExchange) :=
  ⟨adjacency_is_preserved_by_every_relabelling, the_step_relation_is_rigid,
   the_step_relation_admits_no_reversal, respects_iff⟩

/-! ## Axiom footprint -/

#print axioms adjacency_is_preserved_by_every_relabelling
#print axioms the_step_relation_is_rigid
#print axioms the_trinarys_exchange_across_the_three_layers

end RET.Convergence.TheTrinarysExchangeAcrossTheThreeLayers
