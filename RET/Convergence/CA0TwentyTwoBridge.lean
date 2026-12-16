/-
Copyright (c) 2026 RET program. GPL-3.0.

# CA0TwentyTwoBridge — the two shipped 22-coupling enumerations are one object: the forced bijection
  `EdgeLabel ≃ Coupling`, with the pair {φ, GCC} the two FACES of the one 22nd coupling

## The two enumerations

Two enumerations of the CA-0 coupling content ship side by side, both of cardinality 22:

  · `RET.Architecture.CA0.Coupling` (the taxonomy) contains `GCC` and no phase constructor — the phase
    kind (`modeReconciliation`) has an empty fiber (`mode_reconciliation_fiber_zero`);
  · `RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.EdgeLabel` (the multigraph) contains `phi` and
    no GCC constructor — the GCC sits as vertex-A datum.

The other 21 constructors agree name-for-name (`sharedMatch`, `shared_card_21`).

## The bridge is forced

`bridgeEquiv : EdgeLabel ≃ Coupling` extends the shared matching (`bridge_extends_shared`), and **any**
injective map extending it equals the bridge (`bridge_unique`): once the 21 name-identical cells are
matched, pigeonhole leaves `GCC` as the only value for `phi`.

## The contested pair is one coupling's two faces

Every coupling carries a forward face and a mirror/return face (`MirrorFaceReconciliation`). The phase
kind's mirror, the symmetrization `½(id+σ)` of its own involution, **is** the GCC collapse
(`reconcile_FE_eq_gccCollapse`, an identity of functions on `ℂ`), with closed locus the self-dual line
(`contested_pair_is_one_coupling`). The multigraph presents the phase's forward face as the unique
`D → S` edge, parallel to the composite `X_BS ∘ X_DB` (`phi_unique_DS`, `phi_parallel_to_composite`);
the taxonomy presents the mirror face as the unique `globalCollapse` cell, which the bridge reaches
exactly through `phi` (`collapse_only_via_phi`). So the two enumerations differ in exactly the one
coupling whose two faces they present in different registers.

Axioms `{propext, Classical.choice, Quot.sound}`, no `native_decide`.
-/

import RET.Architecture.CA0
import RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph
import RET.Foundations.GroundedRoutes.CA0.CouplingsAsRelationKinds
import RET.Convergence.MirrorFaceReconciliation
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.CA0TwentyTwoBridge

open RET.Architecture.CA0 (Coupling)
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (EdgeLabel Vertex endpoints)
open RET.Foundations.GroundedRoutes.CA0.CouplingsAsRelationKinds
  (RelationKindCA0 couplingToRelationKind)
open RET.Convergence.MirrorFaceReconciliation
  (reconcile reconcile_FE_eq_gccCollapse mirror_closedLocus_onLine forward_meets_mirror)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier)

/-! ## §1 — the bridge: 21 name-identical constructors + the face trade `phi ↦ GCC` -/

/-- The bridge from the multigraph enumeration to the taxonomy enumeration: the 21 shared
constructors map name-for-name; the phase edge maps to the GCC — the one coupling's edge-face to
its collapse-face. -/
def bridge : EdgeLabel → Coupling
  | .C1_D => .C1_D | .C2_D => .C2_D | .C3_D => .C3_D
  | .C1_B => .C1_B | .C2_B => .C2_B | .C3_B => .C3_B
  | .C1_S => .C1_S | .C2_S => .C2_S | .C3_S => .C3_S
  | .sigma_D => .σ_D | .sigma_B => .σ_B | .sigma_S => .σ_S
  | .X_DB => .X_DB | .X_BS => .X_BS
  | .phi => .GCC
  | .I_D => .I_D | .I_B => .I_B | .I_S => .I_S
  | .IRC_D => .IRC_D | .IRC_B => .IRC_B | .IRC_S => .IRC_S | .IRC_A => .IRC_A

/-- The inverse: `GCC` back to the phase edge, everything else name-for-name. -/
def bridgeInv : Coupling → EdgeLabel
  | .C1_D => .C1_D | .C2_D => .C2_D | .C3_D => .C3_D
  | .C1_B => .C1_B | .C2_B => .C2_B | .C3_B => .C3_B
  | .C1_S => .C1_S | .C2_S => .C2_S | .C3_S => .C3_S
  | .σ_D => .sigma_D | .σ_B => .sigma_B | .σ_S => .sigma_S
  | .X_DB => .X_DB | .X_BS => .X_BS
  | .GCC => .phi
  | .I_D => .I_D | .I_B => .I_B | .I_S => .I_S
  | .IRC_D => .IRC_D | .IRC_B => .IRC_B | .IRC_S => .IRC_S | .IRC_A => .IRC_A

/-- **F — the bridge is a bijection**: the two shipped 22s are in canonical one-to-one
correspondence. -/
def bridgeEquiv : EdgeLabel ≃ Coupling where
  toFun := bridge
  invFun := bridgeInv
  left_inv := by intro e; cases e <;> rfl
  right_inv := by intro c; cases c <;> rfl

/-- **F — the two cardinalities agree through the bridge** (both 22, now as one fact rather than
two coincident counts). -/
theorem cards_agree : Fintype.card EdgeLabel = Fintype.card Coupling :=
  Fintype.card_congr bridgeEquiv

/-! ## §2 — the shared 21, and the forcing: `phi ↦ GCC` is the unique completion -/

/-- The canonical matching on the 21 shared constructors (name-for-name); `none` at the contested
slot. This is the part of the identification carried by the clause labels alone. -/
def sharedMatch : EdgeLabel → Option Coupling
  | .phi => none
  | e => some (bridge e)

/-- **F — the bridge extends the shared matching.** -/
theorem bridge_extends_shared : ∀ e c, sharedMatch e = some c → bridge e = c := by
  intro e c h
  cases e <;> simp_all [sharedMatch]

/-- **F — the shared matching covers exactly 21 of the 22 cells.** -/
theorem shared_card_21 :
    (Finset.univ.filter fun e : EdgeLabel => (sharedMatch e).isSome).card = 21 := by
  decide

/-- **F — FORCED: any injective map extending the shared matching IS the bridge.** Once the 21
name-identical cells are matched, the pigeonhole leaves `GCC` as the only value for `phi` — the
face trade is the unique completion, not a choice. -/
theorem bridge_unique (f : EdgeLabel → Coupling) (hinj : Function.Injective f)
    (h : ∀ e c, sharedMatch e = some c → f e = c) : f = bridge := by
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by decide⟩
  have key : f EdgeLabel.phi = Coupling.GCC := by
    obtain ⟨e₀, he₀⟩ := hbij.2 Coupling.GCC
    have : e₀ = EdgeLabel.phi := by
      by_contra hne
      have hsome : ∃ c, sharedMatch e₀ = some c ∧ c ≠ Coupling.GCC := by
        cases e₀ <;> first
          | exact absurd rfl hne
          | exact ⟨_, rfl, by decide⟩
      obtain ⟨c, hc, hcne⟩ := hsome
      exact hcne ((h e₀ c hc).symm.trans he₀)
    rwa [this] at he₀
  funext e
  cases e <;> first
    | exact h _ _ rfl
    | exact key

/-! ## §3 — the grounding: the contested pair is one coupling's two faces -/

/-- **F — the phase edge is parallel to the cross-view composite**: its endpoints are exactly the
composite's endpoints `D → S` through `D → B → S`. The multigraph presents the phase's FORWARD
face as the composite's witness 1-cell. -/
theorem phi_parallel_to_composite :
    endpoints .X_DB = (Vertex.D, Vertex.B) ∧
    endpoints .X_BS = (Vertex.B, Vertex.S) ∧
    endpoints .phi = (Vertex.D, Vertex.S) :=
  ⟨rfl, rfl, rfl⟩

/-- **F — `phi` is the UNIQUE `D → S` edge**: the contested slot is the only cell of the
multigraph with the composite's endpoints. -/
theorem phi_unique_DS : ∀ e : EdgeLabel, endpoints e = (Vertex.D, Vertex.S) ↔ e = .phi := by
  decide

/-- **F — the collapse kind enters the taxonomy exactly through the bridge image of `phi`**: the
bridge carries the contested edge onto the unique `globalCollapse` cell, and no shared cell lands
there. Crossing the bridge is crossing from the coupling's forward (phase) face to its mirror
(collapse) face. -/
theorem collapse_only_via_phi :
    ∀ e : EdgeLabel, couplingToRelationKind (bridge e) = .globalCollapse ↔ e = .phi := by
  decide

/-- **F — the modeReconciliation fiber is EMPTY.** With this, all eight relation-kind fibers are
decide-proved: 9+3+2+1+3+3+1+0 = 22. -/
theorem mode_reconciliation_fiber_zero :
    (Finset.univ.filter fun c : Coupling =>
      couplingToRelationKind c = .modeReconciliation).card = 0 := by
  decide

/-- **F (re-exported) — the two contested items are one coupling's two faces**: the phase kind's
mirror — the symmetrization of its own involution — IS the GCC collapse, as an identity of
functions, and its closed locus is the self-dual line. -/
theorem contested_pair_is_one_coupling :
    (∀ s : ℂ, reconcile zUnifier s = gccCollapse s) ∧
    (∀ s : ℂ, reconcile zUnifier s = s ↔ s.re = 1 / 2) :=
  ⟨reconcile_FE_eq_gccCollapse, mirror_closedLocus_onLine⟩

/-! ## §4 — capstone -/

/-- **F (capstone) — two enumerations, one object.**

(i) The two shipped 22s are canonically bijective (`bridgeEquiv`), extending the name-for-name
matching of their 21 shared cells.
(ii) The extension is FORCED: any injective map extending the shared matching equals the bridge —
`phi ↦ GCC` is the unique completion, not a choice.
(iii) The contested slot is structurally singled out on both sides: `phi` is the unique `D → S`
edge (the cross-view composite's parallel witness), and its bridge image is the unique
`globalCollapse` cell.
(iv) The phase kind's constructed mirror IS the GCC collapse (identity of functions; closed locus the
self-dual line). -/
theorem two_enumerations_one_object :
    (Fintype.card EdgeLabel = 22 ∧ Fintype.card Coupling = 22) ∧
    (∀ e c, sharedMatch e = some c → bridgeEquiv e = c) ∧
    (bridgeEquiv .phi = Coupling.GCC) ∧
    (∀ f : EdgeLabel → Coupling, Function.Injective f →
      (∀ e c, sharedMatch e = some c → f e = c) → f = bridge) ∧
    (∀ e : EdgeLabel, endpoints e = (Vertex.D, Vertex.S) ↔ e = .phi) ∧
    (∀ e : EdgeLabel, couplingToRelationKind (bridge e) = .globalCollapse ↔ e = .phi) ∧
    (∀ s : ℂ, reconcile zUnifier s = gccCollapse s) :=
  ⟨⟨by decide, by decide⟩, bridge_extends_shared, rfl, bridge_unique,
   phi_unique_DS, collapse_only_via_phi, reconcile_FE_eq_gccCollapse⟩

/-! ## Axiom footprint -/

#print axioms bridgeEquiv
#print axioms cards_agree
#print axioms bridge_extends_shared
#print axioms shared_card_21
#print axioms bridge_unique
#print axioms phi_parallel_to_composite
#print axioms phi_unique_DS
#print axioms collapse_only_via_phi
#print axioms mode_reconciliation_fiber_zero
#print axioms contested_pair_is_one_coupling
#print axioms two_enumerations_one_object

end RET.Convergence.CA0TwentyTwoBridge
