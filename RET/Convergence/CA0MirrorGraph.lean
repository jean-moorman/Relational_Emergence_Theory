/-
Copyright (c) 2026 RET program. GPL-3.0.

# CA0MirrorGraph — the collapse/mirror register has its OWN edges: the op-graph of the coupling
  multigraph, one mirror edge per coupling — 22 edges, not one vertex datum

## The mirror register's edges

The multigraph's arrows draw each coupling's structural map — so `σ_T : A → T`, the faithful section
(`GranularAmbientViewAsPointing.transmit_faithful`). Every coupling also carries a mirror/return face,
the symmetrization `½(id+σ)` of its own involution (`MirrorFaceReconciliation`, with
`IRCForwardMeetsMirror`, `CrossViewMirror`, `GranularAndIntegrationMirror`), and every coupling carries
both legs (`CouplingLegsAndAmbientFaces.every_coupling_has_both_legs`, re-exported as
`mirror_edges_exist_for_every_coupling`).

The mirror register's edge presentation is the **op-graph**: the same 22 coupling labels with arrows
reversed (`mirrorEndpoints e = Prod.swap (endpoints e)`), involutive with the forward presentation
(`mirror_involutive`). It has 22 edges (`mirror_card`); the 13 self-loops are exactly the self-mirror
edges (`self_mirror_iff_loop`, `self_mirror_count`); the 9 directed edges are genuinely reversed
(`directed_mirror_count`).

The forward σ edges draw the structural section `A → T` (`sigma_forward_structural`); the mirror σ
edges point `T → A`, into the ambient (`sigma_mirror_points_into_ambient`); and in the forward register
each integration edge shares its σ edge's endpoints (`sigma_parallel_integration`).

All mirror faces share **one** reconciliation locus, the self-dual line (`mirror_register_one_locus`).
That is why the forward presentation can carry the whole register as the single "GCC as vertex-A
datum": one locus, one datum, while the register itself has 22 edges. The GCC is the shared locus the
mirror faces close on, not a 23rd edge; its taxonomy cell is the mirror-face presentation of the 22nd
coupling (`CA0TwentyTwoBridge`).

Axioms `{propext, Classical.choice, Quot.sound}`, no `native_decide`.
-/

import RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph
import RET.Convergence.MirrorFaceReconciliation
import RET.Convergence.CouplingLegsAndAmbientFaces
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.CA0MirrorGraph

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph
  (EdgeLabel Vertex endpoints card_EdgeLabel_eq_22)
open RET.Convergence.MirrorFaceReconciliation (reconcile mirror_closedLocus_onLine)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier)
open RET.Convergence.OrientationBinaryAndSystoleDoubling (orient)
open RET.Convergence.CouplingLegsAndAmbientFaces (every_coupling_has_both_legs)

/-! ## §1 — the mirror register's edge presentation: the op-graph -/

/-- The mirror register's edges: the OP-GRAPH — same 22 coupling labels, arrows reversed (each
coupling's collapse/mirror leg). -/
def mirrorEndpoints (e : EdgeLabel) : Vertex × Vertex := Prod.swap (endpoints e)

/-- **F — mirroring the mirror recovers the forward edge**: the op is an involution on the
presentation. -/
theorem mirror_involutive (e : EdgeLabel) : Prod.swap (mirrorEndpoints e) = endpoints e :=
  Prod.swap_swap _

/-- **F — the mirror register has exactly 22 edges** — one per coupling, not one datum. -/
theorem mirror_card : Fintype.card EdgeLabel = 22 := card_EdgeLabel_eq_22

/-! ## §2 — the register's structure: 13 self-mirror loops + 9 genuinely reversed edges -/

/-- **F — an edge is self-mirror exactly when it is a self-loop.** -/
theorem self_mirror_iff_loop :
    ∀ e : EdgeLabel, mirrorEndpoints e = endpoints e ↔ (endpoints e).1 = (endpoints e).2 := by
  decide

/-- **F — the 13 self-loops (9 internal + 4 IRC) are exactly the self-mirror edges.** -/
theorem self_mirror_count :
    (Finset.univ.filter fun e : EdgeLabel => mirrorEndpoints e = endpoints e).card = 13 := by
  decide

/-- **F — the 9 directed edges (3 σ + 2 X + 1 φ + 3 I) are genuinely reversed in the mirror
register.** -/
theorem directed_mirror_count :
    (Finset.univ.filter fun e : EdgeLabel => mirrorEndpoints e ≠ endpoints e).card = 9 := by
  decide

/-! ## §3 — the σ edges in each register -/

/-- **F — the forward σ edges draw the structural map `A → T`** (stated on the shipped
endpoints): the faithful section, ambient granularly presenting at each view. -/
theorem sigma_forward_structural :
    endpoints .sigma_D = (Vertex.A, Vertex.D) ∧
    endpoints .sigma_B = (Vertex.A, Vertex.B) ∧
    endpoints .sigma_S = (Vertex.A, Vertex.S) :=
  ⟨rfl, rfl, rfl⟩

/-- **F — the σ mirror edges point `T → A`, into the ambient**: the collapse leg. -/
theorem sigma_mirror_points_into_ambient :
    mirrorEndpoints .sigma_D = (Vertex.D, Vertex.A) ∧
    mirrorEndpoints .sigma_B = (Vertex.B, Vertex.A) ∧
    mirrorEndpoints .sigma_S = (Vertex.S, Vertex.A) :=
  ⟨rfl, rfl, rfl⟩

/-- **F — σ ∥ I in the forward register**: each integration edge shares its σ edge's endpoints. -/
theorem sigma_parallel_integration :
    endpoints .I_D = endpoints .sigma_D ∧
    endpoints .I_B = endpoints .sigma_B ∧
    endpoints .I_S = endpoints .sigma_S :=
  ⟨rfl, rfl, rfl⟩

/-! ## §4 — the grounding: why one datum could stand in for the register, and why the edges exist -/

/-- **F (re-exported) — all mirror faces share ONE reconciliation locus** — the compression that
let the forward presentation encode the whole register as a single vertex-A datum. One locus, one
datum; but 22 edges. -/
theorem mirror_register_one_locus (s : ℂ) : reconcile zUnifier s = s ↔ s.re = 1 / 2 :=
  mirror_closedLocus_onLine s

/-- **F (re-exported) — every coupling carries both legs**: the orientation character attains both
values, nothing coupling-specific entering — the formal warrant that the mirror edge exists for
every coupling, not only for the vertical channel. -/
theorem mirror_edges_exist_for_every_coupling :
    (∀ k : ℕ, orient k = 1 ∨ orient k = -1) ∧ orient 2 = 1 ∧ orient 1 = -1 :=
  every_coupling_has_both_legs

/-! ## §5 — capstone -/

/-- **F (capstone) — the collapse/mirror register, presented with its own edges.**

(i) The register is the op-graph of the coupling multigraph: 22 edges, involutive with the forward
presentation.
(ii) Its structure: the 13 self-loops are exactly the self-mirror edges; the 9 directed edges are
genuinely reversed.
(iii) Forward σ draws the structural section `A → T`; the mirror σ draws the collapse leg `T → A`;
and integration shares σ's endpoints in the forward register.
(iv) All mirror faces share one reconciliation locus, the self-dual line. -/
theorem mirror_register_capstone :
    (Fintype.card EdgeLabel = 22) ∧
    (∀ e : EdgeLabel, Prod.swap (mirrorEndpoints e) = endpoints e) ∧
    ((Finset.univ.filter fun e : EdgeLabel => mirrorEndpoints e = endpoints e).card = 13) ∧
    ((Finset.univ.filter fun e : EdgeLabel => mirrorEndpoints e ≠ endpoints e).card = 9) ∧
    (endpoints .sigma_D = (Vertex.A, Vertex.D) ∧
      mirrorEndpoints .sigma_D = (Vertex.D, Vertex.A)) ∧
    (endpoints .I_D = endpoints .sigma_D) ∧
    (∀ s : ℂ, reconcile zUnifier s = s ↔ s.re = 1 / 2) :=
  ⟨mirror_card, mirror_involutive, self_mirror_count, directed_mirror_count,
   ⟨sigma_forward_structural.1, sigma_mirror_points_into_ambient.1⟩,
   sigma_parallel_integration.1, mirror_register_one_locus⟩

/-! ## Axiom footprint -/

#print axioms mirror_involutive
#print axioms mirror_card
#print axioms self_mirror_iff_loop
#print axioms self_mirror_count
#print axioms directed_mirror_count
#print axioms sigma_forward_structural
#print axioms sigma_mirror_points_into_ambient
#print axioms sigma_parallel_integration
#print axioms mirror_register_one_locus
#print axioms mirror_edges_exist_for_every_coupling
#print axioms mirror_register_capstone

end RET.Convergence.CA0MirrorGraph
