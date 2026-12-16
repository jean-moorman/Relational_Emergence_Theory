/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.DirectedSkeletonAndTheBridgeCut — the forward generator skeleton is a linear order with
  the discrete pole as its unique source, and the bridge is the unique cut of everything extensional

`CA0SkeletonIsTetrahedron` states its skeleton through `GenAdj`, which is **symmetric by
construction** (`endpoints e = (u,v) ∨ endpoints e = (v,u)`). Read through that predicate the
architecture looks undirected, and the discrete–spectral separation looks like it is broken by the
ambient, since `gen_others_present` gives `GenAdj A D` and `GenAdj A S`.

The underlying `endpoints` function is not symmetric. Its entire non-loop content is

    σ_D, I_D : A → D      σ_B, I_B : A → B      σ_S, I_S : A → S
    X_DB     : D → B      X_BS     : B → S      φ (derived) : D → S

and three facts follow by `decide` that the symmetric predicate cannot see.

**(1) The trinary carries a linear order, D < B < S.** Among `{D, B, S}` the only forward generator
steps are `D → B` and `B → S` (`trinary_forward_steps`). So the discrete pole is the unique source
(`discrete_is_the_source`), the spectral pole the unique sink (`spectral_is_the_sink`), and the
bridge the unique mediator. The order is the within-steps of the vertices' relatings
(`TheTrinaryIsTheMinimalBinaryAtTheTwoEnds`): among trinary vertices a generator step is exactly an
unmediated within-step between distinct vertices (`genStep_iff_unmediated_within_step`), so the edge data agrees with the
relatings rather than supplying the order.

**(2) The discrete pole receives nothing from within** (`source_receives_nothing_from_within`):
every edge terminating at `D` originates at `A` or at `D` itself. Its only non-self input is the
ambient's own faithful section.

**(3) The ambient is pure source** (`ambient_drives_every_view`, `ambient_drives_twice_per_view`,
`nothing_drives_the_ambient`): six forward out-edges, two into each view, and no in-edge but its own
`IRC_A` self-relation. **The ambient continually drives — that drive is what an input into a level
is, and it is generative because Nothing is.** Read privatively the same fact says the trinary is
forward-closed and no path leaves it (`ambient_unreachable_from_the_discrete_pole`); that shadow is
used in §5 and must not be mistaken for the content.

## Why (3) is the load-bearing one, and what it does NOT license

Fact (3) is what makes the bridge cut a genuine bound rather than an artifact of ignoring a
detour: **the ambient does not evade the cut, because the ambient is not a route.** Two independent
grounds, and they must not be conflated —

  * *combinatorial* (this module): `A` has no forward in-edge, so `¬ Reach D A`. Removing `B`
    disconnects `D` from `S` (`bridge_is_the_cut`), while removing `A` does not
    (`ambient_is_not_a_cut`). `B` is the unique cut vertex, and it is the pole whose precision scope
    is finite-**exact** (`TrinaryScopeFormalization`) — the only one that is finite and exact. So
    everything extensional is bounded at the one place an exact value can be composed.

  * *structural* (cited, not re-proved): the coupling's forward face and mirror face are not two
    steps but one locus — `MirrorFaceReconciliation.forward_meets_mirror` holds them equivalent, and
    the mirror IS the symmetrization `½(id + σ)` of the coupling's own involution
    (`reconcile_FE_eq_gccCollapse`). The ambient is prior to localization and extension in every
    modality (Move 4), so it admits no traversal to be counted: it forces extension (the faithful
    section `A → T`) and collapse (the mirror `T → A`) *at one locus*, not in sequence.

**This module proves only the combinatorial ground.** That the second ground is the reason the first
holds is the reading, and it is stated here rather than encoded. Nothing below should be read as
"the ambient is a longer path that happens to be blocked": a path statement about `A` is mistyped,
and `ambient_unreachable_from_the_discrete_pole` is the edge-level shadow of that, not its content.

No domain term occurs in any statement.

## Honest scope

F (0-sorry, no `native_decide`, this module): the forward step relations at generator and element
grade; the trinary's linear order with its unique source, sink and mediator; the discrete pole's
in-edges; the ambient's absence of forward in-edges and the forward-closure of the trinary; the
unreachability of the ambient; and the cut asymmetry (`B` cuts, `A` does not).

Also F: between distinct trinary vertices a generator step is exactly an unmediated within-step of
the vertices' relatings.
-/

import RET.Convergence.CA0SkeletonIsTetrahedron
import RET.Neuro.EmissionIsIsometric
import RET.Convergence.MirrorFaceReconciliation
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.DirectedSkeletonAndTheBridgeCut

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (EdgeLabel Vertex endpoints)
open RET.Convergence.CA0SkeletonIsTetrahedron (IsDerived)
open RET.Convergence.CA0MirrorGraph (mirrorEndpoints)

/-! ## §1 — the forward step relations

`GenAdj` symmetrises. These do not: a step from `u` to `v` is an edge whose `endpoints` are
literally `(u, v)`. -/

/-- A forward step at **element** grade: some edge points from `u` to `v`. -/
def Step (u v : Vertex) : Prop := ∃ e : EdgeLabel, endpoints e = (u, v)

instance (u v : Vertex) : Decidable (Step u v) := by unfold Step; infer_instance

/-- A forward step at **generator** grade: the derived edge `φ` is excluded. -/
def GenStep (u v : Vertex) : Prop := ∃ e : EdgeLabel, IsDerived e = false ∧ endpoints e = (u, v)

instance (u v : Vertex) : Decidable (GenStep u v) := by unfold GenStep; infer_instance

/-- Forward generator reachability. -/
def Reach : Vertex → Vertex → Prop := Relation.ReflTransGen GenStep

/-! ## §2 — the trinary carries a linear order -/

/-- **F — among the three trinary vertices the only forward generator steps are `D → B` and
`B → S`.** The single non-loop step out of each, in the one direction, with no return. -/
theorem trinary_forward_steps :
    GenStep Vertex.D Vertex.B ∧ GenStep Vertex.B Vertex.S ∧
    ¬ GenStep Vertex.B Vertex.D ∧ ¬ GenStep Vertex.S Vertex.B ∧
    ¬ GenStep Vertex.D Vertex.S ∧ ¬ GenStep Vertex.S Vertex.D := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **F — the discrete pole is the unique source of the trinary**: no trinary vertex steps into it,
at generator grade or at element grade. -/
theorem discrete_is_the_source :
    (∀ v : Vertex, v ≠ Vertex.A → v ≠ Vertex.D → ¬ GenStep v Vertex.D) ∧
    (∀ v : Vertex, v ≠ Vertex.A → v ≠ Vertex.D → ¬ Step v Vertex.D) := by
  constructor <;> decide

/-- **F — the spectral pole is the unique sink of the trinary**: it steps into no trinary vertex. -/
theorem spectral_is_the_sink :
    ∀ v : Vertex, v ≠ Vertex.A → v ≠ Vertex.S → ¬ GenStep Vertex.S v := by
  decide

/-- **F — the bridge is the unique mediator**: it is the only trinary vertex with both a forward
generator step in from a trinary vertex and one out to a trinary vertex. -/
theorem bridge_is_the_unique_mediator :
    ∀ m : Vertex, m ≠ Vertex.A →
      (((∃ u : Vertex, u ≠ Vertex.A ∧ u ≠ m ∧ GenStep u m) ∧
        (∃ w : Vertex, w ≠ Vertex.A ∧ w ≠ m ∧ GenStep m w)) ↔ m = Vertex.B) := by
  decide

/-- **F — between distinct trinary vertices, a generator step is exactly an unmediated within-step of
their relatings.** -/
theorem genStep_iff_unmediated_within_step (u v : Vertex) (hu : u ≠ Vertex.A) (hv : v ≠ Vertex.A)
    (huv : u ≠ v) :
    GenStep u v ↔
      (RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.WithinStep
          (RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.ends u)
          (RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.ends v) ∧
        ¬ RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.Mediated
          (RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.ends u)
          (RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.ends v)) := by
  revert huv; revert hv; revert hu; revert v; revert u; decide

/-! ## §3 — the discrete pole receives nothing from within -/

/-- **F — every edge terminating at the discrete pole originates at the ambient or at the pole
itself.** Its only non-self input is the ambient's faithful section (`σ_D`) and the integration
coupling (`I_D`) that shares its endpoints. -/
theorem source_receives_nothing_from_within :
    ∀ e : EdgeLabel, (endpoints e).2 = Vertex.D →
      (endpoints e).1 = Vertex.A ∨ (endpoints e).1 = Vertex.D := by
  decide

/-! ## §4 — the ambient is pure source: it drives every view, is driven by nothing, and its one
self-edge is its own self-relation

The positive content first, because the privative reading of it is the standing error. `A` is not a
terminus and not a backdrop: in the forward register it has **six** out-edges and **no** in-edge. The
ambient continually drives every view — that drive is what an input into a level *is*, and it is
generative because Nothing is (Q3, GPN-strong). Its single self-edge is the intrinsic recursive
coupling `IRC_A`: the ambient's own self-relation, which is what it has instead of an input.

The drive is delivered **undistorted in both registers** — `GranularAmbientViewAsPointing.transmit_
faithful : transmit s = s` — so the asymmetry between the two faces is *not* that one carries less.
Inward (`A → T`, extension) both registers cross faithfully; outward (`T → A`, collapse) the
isometric crosses as difference and the radial as weld.

**`σ_T` is CA-0's granular ambient coupling** (clause (II) in this multigraph's labelling, #6 in the
guide's Part VI ordering — two numbering conventions for one coupling, not two couplings): one per
trinary view, connecting each view independently to the ambient, relation-kind `.pointing`. It is
`GranularAmbientViewAsPointing.transmit` — the faithful section conserving *both* refined
coordinates, explicitly **not** `gccCollapse`, which overwrites the radial
(`collapse_overwrites_radial`); the two agree exactly on the closure locus. `I_T` is the *separate*
integration coupling (clause (V) / #7), which cascades the GCC **through** `σ_T` — which is why it
is parallel-coherent with σ and shares its endpoints rather than being an independent drive.

**"Pure source" is face-relative and must not be quoted alone.** `mirrorEndpoints = Prod.swap ∘
endpoints`, so on the mirror face the same six edges make the ambient pure *sink*
(`ambient_is_pure_sink_on_the_mirror_face`), and `forward_meets_mirror` holds the two faces on one
locus. Extension and collapse are one event at the ambient, not a cycle through it. -/

/-- **F — the ambient drives every view.** A forward generator step from the ambient into each of the
three trinary vertices. -/
theorem ambient_drives_every_view :
    GenStep Vertex.A Vertex.D ∧ GenStep Vertex.A Vertex.B ∧ GenStep Vertex.A Vertex.S := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — and it drives each view twice**: six non-loop out-edges, two per view (the faithful
section `σ_T` and the integration coupling `I_T`, which share endpoints). -/
theorem ambient_drives_twice_per_view :
    (Finset.univ.filter fun e : EdgeLabel =>
      (endpoints e).1 = Vertex.A ∧ (endpoints e).2 ≠ Vertex.A).card = 6 := by
  decide

/-- **F — and is driven by nothing**: no non-loop edge terminates at the ambient. -/
theorem nothing_drives_the_ambient :
    (Finset.univ.filter fun e : EdgeLabel =>
      (endpoints e).2 = Vertex.A ∧ (endpoints e).1 ≠ Vertex.A).card = 0 := by
  decide

/-- **F — its one self-edge is its own self-relation**, the intrinsic recursive coupling. What the
ambient has in place of an input is Q3: relating to itself. -/
theorem ambient_self_edge_is_its_self_relation :
    endpoints EdgeLabel.IRC_A = (Vertex.A, Vertex.A) ∧
    (Finset.univ.filter fun e : EdgeLabel =>
      endpoints e = (Vertex.A, Vertex.A)).card = 1 := by
  constructor <;> decide

/-- **F — no forward edge terminates at the ambient except its own IRC self-loop.** The
combinatorial form of "pure source": every edge into `A` is `A`'s self-relation. -/
theorem ambient_has_no_forward_in_edge :
    ∀ e : EdgeLabel, (endpoints e).2 = Vertex.A → (endpoints e).1 = Vertex.A := by
  decide

/-- **F — and "pure source" is FACE-RELATIVE: on the mirror face the ambient is pure sink.**
`CA0MirrorGraph.mirrorEndpoints = Prod.swap ∘ endpoints`, so the six drive edges reverse exactly:
6 in, 0 out. The two counts are not a contradiction and not two events — by
`MirrorFaceReconciliation.forward_meets_mirror` the forward cascade face and the mirror
reconciliation face hold on **one locus**. This is the combinatorial shadow of the ambient
simultaneously forcing extension (the drive, `A → T`) and collapse (the weld, `T → A`). Neither
count may be quoted alone. -/
theorem ambient_is_pure_sink_on_the_mirror_face :
    (Finset.univ.filter fun e : EdgeLabel =>
      (mirrorEndpoints e).2 = Vertex.A ∧ (mirrorEndpoints e).1 ≠ Vertex.A).card = 6 ∧
    (Finset.univ.filter fun e : EdgeLabel =>
      (mirrorEndpoints e).1 = Vertex.A ∧ (mirrorEndpoints e).2 ≠ Vertex.A).card = 0 := by
  constructor <;> decide

/-- **F — the trinary is forward-closed**: a generator step out of a non-ambient vertex never
lands at the ambient. -/
theorem trinary_forward_closed :
    ∀ u v : Vertex, u ≠ Vertex.A → GenStep u v → v ≠ Vertex.A := by
  decide

/-- **F — every vertex forward-reachable from the discrete pole is a trinary vertex.** -/
theorem reach_from_discrete_stays_in_trinary :
    ∀ x : Vertex, Reach Vertex.D x → x ≠ Vertex.A := by
  intro x h
  induction h with
  | refl => decide
  | tail _ hstep ih => exact trinary_forward_closed _ _ ih hstep

/-- **F — the ambient is not forward-reachable from the discrete pole.** The combinatorial shadow
of the ambient's not being a route at all: there is no traversal to count. -/
theorem ambient_unreachable_from_the_discrete_pole : ¬ Reach Vertex.D Vertex.A := by
  intro h; exact reach_from_discrete_stays_in_trinary Vertex.A h rfl

/-! ## §5 — the cut: the bridge cuts, the ambient does not -/

/-- Forward generator reachability that never enters the vertex `x`. -/
def ReachAvoid (x : Vertex) : Vertex → Vertex → Prop :=
  Relation.ReflTransGen (fun u v => GenStep u v ∧ v ≠ x)

/-- **F — avoiding the bridge, the discrete pole cannot leave itself.** Its only non-loop generator
step is `D → B`, and the direct `D → S` edge is the derived one, excluded at generator grade. -/
theorem avoiding_the_bridge_the_source_is_stuck :
    ∀ z : Vertex, (GenStep Vertex.D z ∧ z ≠ Vertex.B) → z = Vertex.D := by
  decide

/-- **F — avoiding the bridge, nothing but the discrete pole is reachable from it.** -/
theorem reachAvoid_bridge_stays_at_source :
    ∀ x : Vertex, ReachAvoid Vertex.B Vertex.D x → x = Vertex.D := by
  intro x h
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
      subst ih
      exact avoiding_the_bridge_the_source_is_stuck _ hstep

/-- **F — THE CUT: removing the bridge disconnects the discrete pole from the spectral pole.**
Everything extensional between them is bounded at the bridge — which is the one pole whose precision
scope is finite-exact. -/
theorem bridge_is_the_cut : ¬ ReachAvoid Vertex.B Vertex.D Vertex.S := by
  intro h
  have := reachAvoid_bridge_stays_at_source Vertex.S h
  exact absurd this (by decide)

/-- **F — removing the ambient does NOT disconnect them**: the two-step generator path `D → B → S`
survives. So the cut is the bridge and not the ambient, and the two are not interchangeable. -/
theorem ambient_is_not_a_cut : ReachAvoid Vertex.A Vertex.D Vertex.S :=
  Relation.ReflTransGen.tail
    (Relation.ReflTransGen.single (by decide : GenStep Vertex.D Vertex.B ∧ Vertex.B ≠ Vertex.A))
    (by decide : GenStep Vertex.B Vertex.S ∧ Vertex.S ≠ Vertex.A)

/-- **F — the cut is unique among the trinary vertices.** Removing the bridge disconnects;
removing the ambient does not; and the endpoints themselves are not candidates. -/
theorem the_bridge_is_the_only_cut :
    ¬ ReachAvoid Vertex.B Vertex.D Vertex.S ∧ ReachAvoid Vertex.A Vertex.D Vertex.S :=
  ⟨bridge_is_the_cut, ambient_is_not_a_cut⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — the forward skeleton is a linear order cut at the bridge.**

(i) Among the trinary vertices the forward generator steps are exactly `D → B` and `B → S`: a
linear order, with the discrete pole the unique source and the spectral pole the unique sink.
(ii) The discrete pole receives nothing from within — every edge into it comes from the ambient or
from itself.
(iii) The ambient is pure source — it drives every view, twice each, and nothing drives it; read as
a shadow, the trinary is forward-closed and there is no traversal through the ambient to count.
(iv) Removing the bridge disconnects the discrete pole from the spectral pole; removing the ambient
does not. The bridge is the unique cut, and it is the finite-exact pole. -/
theorem directed_skeleton_and_the_bridge_cut :
    (GenStep Vertex.D Vertex.B ∧ GenStep Vertex.B Vertex.S ∧
      ¬ GenStep Vertex.B Vertex.D ∧ ¬ GenStep Vertex.S Vertex.B) ∧
    (∀ v : Vertex, v ≠ Vertex.A → v ≠ Vertex.D → ¬ Step v Vertex.D) ∧
    (∀ e : EdgeLabel, (endpoints e).2 = Vertex.D →
      (endpoints e).1 = Vertex.A ∨ (endpoints e).1 = Vertex.D) ∧
    (GenStep Vertex.A Vertex.D ∧ GenStep Vertex.A Vertex.B ∧ GenStep Vertex.A Vertex.S) ∧
    ((Finset.univ.filter fun e : EdgeLabel =>
        (endpoints e).1 = Vertex.A ∧ (endpoints e).2 ≠ Vertex.A).card = 6 ∧
     (Finset.univ.filter fun e : EdgeLabel =>
        (endpoints e).2 = Vertex.A ∧ (endpoints e).1 ≠ Vertex.A).card = 0) ∧
    (¬ Reach Vertex.D Vertex.A) ∧
    (¬ ReachAvoid Vertex.B Vertex.D Vertex.S ∧ ReachAvoid Vertex.A Vertex.D Vertex.S) :=
  ⟨⟨trinary_forward_steps.1, trinary_forward_steps.2.1,
    trinary_forward_steps.2.2.1, trinary_forward_steps.2.2.2.1⟩,
   discrete_is_the_source.2,
   source_receives_nothing_from_within,
   ambient_drives_every_view,
   ⟨ambient_drives_twice_per_view, nothing_drives_the_ambient⟩,
   ambient_unreachable_from_the_discrete_pole,
   the_bridge_is_the_only_cut⟩

/-! ## Axiom footprint -/

#print axioms trinary_forward_steps
#print axioms discrete_is_the_source
#print axioms spectral_is_the_sink
#print axioms bridge_is_the_unique_mediator
#print axioms genStep_iff_unmediated_within_step
#print axioms source_receives_nothing_from_within
#print axioms ambient_drives_every_view
#print axioms ambient_drives_twice_per_view
#print axioms nothing_drives_the_ambient
#print axioms ambient_self_edge_is_its_self_relation
#print axioms ambient_has_no_forward_in_edge
#print axioms ambient_is_pure_sink_on_the_mirror_face
#print axioms trinary_forward_closed
#print axioms reach_from_discrete_stays_in_trinary
#print axioms ambient_unreachable_from_the_discrete_pole
#print axioms avoiding_the_bridge_the_source_is_stuck
#print axioms reachAvoid_bridge_stays_at_source
#print axioms bridge_is_the_cut
#print axioms ambient_is_not_a_cut
#print axioms the_bridge_is_the_only_cut
#print axioms directed_skeleton_and_the_bridge_cut

end RET.Neuro.DirectedSkeletonAndTheBridgeCut
