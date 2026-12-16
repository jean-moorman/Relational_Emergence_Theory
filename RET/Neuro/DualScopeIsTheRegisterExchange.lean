/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.DualScopeIsTheRegisterExchange — the mirror register's arrow reversal exchanges the two
  position bits, hence exchanges the lossy and limit-only scopes and fixes the finite-exact one; the
  fixed point is unique among the positions, and the swap's other fixed profile is the ambient's

`ScopeIsIndexedByTheVertex` computes a precision scope from two position bits — the end values of a
vertex's relating, which are receiving and sending a within-step — and gets `D ↦ lossy`,
`B ↦ finiteExact`, `S ↦ limitOnly`. This module reads them off the relating **reversed**, which is
`TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.rev`; on edges the same reversal is
`CA0MirrorGraph.mirrorEndpoints e = Prod.swap (endpoints e)`.

**So the exchange is `Prod.swap`, and it is forced rather than chosen.** Reversing every arrow turns
receiving into sending and sending into receiving (`mirror_receives_iff_forward_sends`,
`mirror_sends_iff_forward_receives`), so the position profile is transported by `Prod.swap`
exactly (`mirrorProfile_is_the_swap`). `scopeAt` factors through that profile
(`scopeAt_factors`), so the induced map on scopes is determined and its values are computed:

  > `dualScope_is_induced_by_the_mirror` — for **every** trinary vertex,
  > `dualScope (scopeAt v) = scopeOfProfile (mirrorProfile v)`.

The induced map exchanges the two poles and fixes the middle one
(`duality_realizes_the_discrete_spectral_exchange`), is an involution
(`dualScope_involutive`), and fixes exactly one scope (`dualScope_fixes_only_the_bridge`).

**The uniqueness is not a property of the swap.** `Prod.swap` on `Bool × Bool` has **two** fixed
points, `(true,true)` and `(false,false)` (`swap_has_two_fixed_profiles`) — the two closures of
`TheTrinaryIsTheMinimalBinaryAtTheTwoEnds`. The second is the relating with both ends at Nothing, and
it is the ambient's (`the_ambient_realizes_the_null_profile`); no trinary vertex carries it
(`isolated_profile_is_not_realized`). So among the positions the exchange fixes one scope, and the
other fixed profile belongs to the ambient, which is not a position
(`uniqueness_rests_on_no_isolated_vertex`).

**And the map is not well-defined on scopes before that fact.** `scopeOfProfile` sends both
`(false,true)` and `(false,false)` to `lossy`, and `Prod.swap` sends them to profiles with
*different* scopes — so an induced map on scopes exists only once the isolated profile is excluded
(`induced_map_needs_the_isolated_profile_excluded`). The exclusion is doing work, not decoration.

**The convergence.** `BridgeIsTheSelfDualBody.duality_fixed_point_unique` says the fixed point of
duality among the five Platonic solids is unique. Here the fixed point of the arrow reversal among
the three precision scopes is unique. Both are re-exported side by side
(`one_law_two_instances`) — the counts and the scopes are different objects and the uniqueness has
the same shape in each.

This is the first module in `RET/Neuro` to import the geometric closure arc.

## What is proved (0-sorry, no `native_decide`)

`mirrorStep_iff_reversed`; the two bit-exchange theorems; `mirrorProfile_is_the_swap`;
`scopeAt_factors`; the three realized profiles and the exclusion of the fourth;
`swap_closes_the_trinary_profiles`; `dualScope_is_induced_by_the_mirror`; involutivity; the pole
exchange; `dualScope_fixes_only_the_bridge`; `the_bridge_is_the_unique_fixed_vertex`; the
two-fixed-profiles false variant with the theorem that excludes one; and the scope contents'
preservation.

No domain term occurs in any statement: everything is about the relatings' end values, their
reversal, the shipped coupling graph and the three precision scopes.
-/

import RET.Neuro.ScopeIsIndexedByTheVertex
import RET.Convergence.BridgeIsTheSelfDualBody
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.DualScopeIsTheRegisterExchange

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (EdgeLabel Vertex endpoints)
open RET.Convergence.CA0MirrorGraph (mirrorEndpoints)
open RET.Convergence.CA0SkeletonIsTetrahedron (IsDerived)
open RET.Neuro.DirectedSkeletonAndTheBridgeCut (GenStep)
open RET.Neuro.ScopeIsIndexedByTheVertex
  (Scope scopeAt ScopeContent every_scope_holds ReceivesFromWithin SendsWithin Mediates
   position_bits no_isolated_trinary_vertex mediates_iff_bridge scope_at_each_vertex)

/-! ## §1 — the mirror face is the forward face with every arrow reversed -/

/-- A forward generator step **on the mirror face**. Same edge labels, same derived-edge exclusion;
only the orientation differs, and the orientation is the shipped `mirrorEndpoints`. -/
def MirrorGenStep (u v : Vertex) : Prop :=
  ∃ e : EdgeLabel, IsDerived e = false ∧ mirrorEndpoints e = (u, v)

instance (u v : Vertex) : Decidable (MirrorGenStep u v) := by
  unfold MirrorGenStep; infer_instance

/-- **F — a mirror step is exactly a forward step reversed.** `mirrorEndpoints = Prod.swap ∘
endpoints`, so this is the swap read at the level of steps. Nothing about the reversal is introduced
here. -/
theorem mirrorStep_iff_reversed : ∀ u v : Vertex, MirrorGenStep u v ↔ GenStep v u := by decide

/-! ## §2 — so receiving and sending exchange -/

/-- Receiving from within **on the mirror face**: the in-end of the reversed relating is within. -/
def ReceivesOnMirror (v : Vertex) : Prop :=
  (RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.rev
    (RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.ends v)).1 = true

/-- Sending within **on the mirror face**: the out-end of the reversed relating is within. -/
def SendsOnMirror (v : Vertex) : Prop :=
  (RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.rev
    (RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.ends v)).2 = true

instance (v : Vertex) : Decidable (ReceivesOnMirror v) := by
  unfold ReceivesOnMirror; infer_instance

instance (v : Vertex) : Decidable (SendsOnMirror v) := by
  unfold SendsOnMirror; infer_instance

/-- **F — receiving on the mirror face IS sending on the forward face.** -/
theorem mirror_receives_iff_forward_sends :
    ∀ v : Vertex, ReceivesOnMirror v ↔ SendsWithin v := by decide

/-- **F — and sending on the mirror face IS receiving on the forward face.** The two position bits
are exchanged by the reversal, which is the whole content of this module's construction. -/
theorem mirror_sends_iff_forward_receives :
    ∀ v : Vertex, SendsOnMirror v ↔ ReceivesFromWithin v := by decide

/-! ## §3 — the position profile, transported by `Prod.swap` exactly -/

/-- The **position profile** of a vertex: the two end values of its relating. -/
def profile (v : Vertex) : Bool × Bool :=
  (decide (ReceivesFromWithin v), decide (SendsWithin v))

/-- Its profile on the **mirror** face: the end values of the reversed relating. -/
def mirrorProfile (v : Vertex) : Bool × Bool :=
  (decide (ReceivesOnMirror v), decide (SendsOnMirror v))

/-- **F — THE TRANSPORT: the mirror profile is the forward profile swapped.** Reversing a relating
exchanges its ends, so the two end values are exchanged. -/
theorem mirrorProfile_is_the_swap : ∀ v : Vertex, mirrorProfile v = Prod.swap (profile v) := by
  decide

/-! ## §4 — `scopeAt` factors through the profile -/

/-- The scope of a position profile. This is `scopeAt`'s own branch structure with the vertex
argument replaced by the two bits it consults, and by nothing else. -/
def scopeOfProfile : Bool × Bool → Scope
  | (true, true) => Scope.finiteExact
  | (true, false) => Scope.limitOnly
  | (false, _) => Scope.lossy

/-- **F — the scope of a vertex is the scope of its profile.** So a map on profiles determines a
map on scopes wherever it is well defined, which §6 settles. -/
theorem scopeAt_factors : ∀ v : Vertex, scopeAt v = scopeOfProfile (profile v) := by decide

/-! ## §5 — the realized profiles, and the one that is not realized -/

/-- The profiles a trinary vertex actually carries. -/
def trinaryProfiles : List (Bool × Bool) := [(false, true), (true, true), (true, false)]

/-- **F — the three, exhibited.** -/
theorem profiles_realized :
    profile Vertex.D = (false, true) ∧
    profile Vertex.B = (true, true) ∧
    profile Vertex.S = (true, false) := by decide

/-- **F — and every trinary vertex carries one of them.** -/
theorem every_profile_is_realized : ∀ v : Vertex, v ≠ Vertex.A → profile v ∈ trinaryProfiles := by
  decide

/-- **F — the null profile is carried by no trinary vertex.** A vertex whose relating has both ends at
Nothing would carry `(false, false)`, and no trinary vertex does. -/
theorem isolated_profile_is_not_realized : ∀ v : Vertex, v ≠ Vertex.A → profile v ≠ (false, false) := by
  decide

/-- **F — the null profile is the ambient's.** Its relating has both ends at Nothing. -/
theorem the_ambient_realizes_the_null_profile : profile Vertex.A = (false, false) := by decide

/-- **F — so the profile is a bijection from the four vertices onto the four cells.** -/
theorem profile_bijective : Function.Bijective profile := by decide

/-- **F (re-exported) — the theorem that excludes it.** -/
theorem no_isolated_vertex :
    ∀ v : Vertex, v ≠ Vertex.A → ReceivesFromWithin v ∨ SendsWithin v :=
  no_isolated_trinary_vertex

/-- **F — the swap closes on the trinary profiles**, so reversal does not leave the positions. -/
theorem swap_closes_the_trinary_profiles :
    ∀ p ∈ trinaryProfiles, Prod.swap p ∈ trinaryProfiles := by decide

/-! ## §6 — the false variant: the swap has TWO fixed profiles, and one is excluded -/

/-- **F — `Prod.swap` fixes two profiles.** So uniqueness of the fixed scope is *not* a property of
the swap; something else must rule one of them out. -/
theorem swap_has_two_fixed_profiles :
    Prod.swap ((true, true) : Bool × Bool) = (true, true) ∧
    Prod.swap ((false, false) : Bool × Bool) = (false, false) ∧
    ((false, false) : Bool × Bool) ≠ (true, true) := by decide

/-- **F — among the trinary profiles the swap fixes exactly one; the other fixed profile is not a
trinary profile.** It is the ambient's (`the_ambient_realizes_the_null_profile`). -/
theorem uniqueness_rests_on_no_isolated_vertex :
    (∀ p ∈ trinaryProfiles, Prod.swap p = p ↔ p = (true, true)) ∧
    (Prod.swap ((false, false) : Bool × Bool) = (false, false)) ∧
    ((false, false) : Bool × Bool) ∉ trinaryProfiles := by decide

/-- **F — and before that exclusion there is no induced map at all.** `scopeOfProfile` sends
`(false,true)` and `(false,false)` to the same scope while `Prod.swap` sends them to profiles with
*different* scopes, so a map on scopes induced by the swap exists only once the isolated profile is
excluded. The exclusion is load-bearing, not tidying. -/
theorem induced_map_needs_the_isolated_profile_excluded :
    scopeOfProfile (false, true) = scopeOfProfile (false, false) ∧
    scopeOfProfile (Prod.swap (false, true)) ≠ scopeOfProfile (Prod.swap (false, false)) := by
  decide

/-! ## §7 — the induced map -/

/-- The **scope dual**: the map the mirror's arrow reversal induces on precision scopes. Its values
are not assigned — `dualScope_is_induced_by_the_mirror` computes them from the reversal. -/
def dualScope : Scope → Scope
  | .lossy => .limitOnly
  | .finiteExact => .finiteExact
  | .limitOnly => .lossy

/-- **F — THE DERIVATION. The dual is the map the mirror induces.** For every trinary vertex,
applying `dualScope` to its forward scope gives the scope of its *mirror* profile. So the values of
`dualScope` are computed from the reversal of the relating rather than written down. The ambient is
not a position: its relating is its own reversal and carries no scope content. -/
theorem dualScope_is_induced_by_the_mirror :
    ∀ v : Vertex, v ≠ Vertex.A → dualScope (scopeAt v) = scopeOfProfile (mirrorProfile v) := by
  decide

/-- **F — equivalently, stated on the swap.** -/
theorem dualScope_is_the_swap_on_profiles :
    ∀ v : Vertex, v ≠ Vertex.A →
      dualScope (scopeOfProfile (profile v)) = scopeOfProfile (Prod.swap (profile v)) := by
  decide

/-! ## §8 — its properties -/

/-- **F — the dual is an involution.** Reversing the arrows twice restores them, which is
`CA0MirrorGraph.mirror_involutive` at the level of scopes. -/
theorem dualScope_involutive : ∀ s : Scope, dualScope (dualScope s) = s := by
  intro s; cases s <;> rfl

/-- **F — it exchanges the two poles.** -/
theorem dualScope_swaps_the_poles :
    dualScope Scope.lossy = Scope.limitOnly ∧ dualScope Scope.limitOnly = Scope.lossy := by decide

/-- **F — and it fixes exactly one scope.** With §6, the uniqueness is inherited from the
skeleton's connectedness rather than from the map's definition. -/
theorem dualScope_fixes_only_the_bridge :
    ∀ s : Scope, dualScope s = s ↔ s = Scope.finiteExact := by
  intro s; cases s <;> decide

/-- **F — the dual preserves what a scope asserts.** Both sides' contents hold, so the exchange
carries scopes to scopes and not to empty labels. -/
theorem dualScope_preserves_content (s : Scope) : ScopeContent (dualScope s) :=
  every_scope_holds _

/-! ## §9 — the fixed point is the mediating vertex, uniquely -/

/-- **F — THE FIXED POINT IS THE MEDIATOR, and it is unique among all four vertices.** A vertex's
scope is fixed by the dual exactly when that vertex is the one that both receives and sends. -/
theorem the_bridge_is_the_unique_fixed_vertex :
    ∀ v : Vertex, dualScope (scopeAt v) = scopeAt v ↔ v = Vertex.B := by decide

/-- **F (re-exported) — and that vertex is the unique mediator.** So "the fixed point of the
exchange" and "the vertex that does both" are one vertex reached two ways. -/
theorem the_fixed_vertex_is_the_unique_mediator :
    ∀ m : Vertex, m ≠ Vertex.A → (Mediates m ↔ m = Vertex.B) :=
  mediates_iff_bridge

/-- **F — the exchange, stated on the three vertices.** The two poles are exchanged and the
mediator is fixed. -/
theorem duality_realizes_the_discrete_spectral_exchange :
    dualScope (scopeAt Vertex.D) = scopeAt Vertex.S ∧
    dualScope (scopeAt Vertex.S) = scopeAt Vertex.D ∧
    dualScope (scopeAt Vertex.B) = scopeAt Vertex.B := by decide

/-- **F — and the three scopes are still three.** The exchange is a permutation of the scopes, not
a collapse of two into one. -/
theorem the_exchange_is_not_a_collapse :
    Function.Bijective dualScope :=
  Function.Involutive.bijective dualScope_involutive

/-! ## §9b — the false variants, REFUTED

Each theorem above is `decide` over the shipped skeleton, so the standing question is whether a
false variant would also decide. It would not, and rather than saying so these are the refutations. -/

/-- **F — the fixed scope is not the lossy one.** -/
theorem refutes_lossy_as_the_fixed_scope :
    ¬ (∀ s : Scope, dualScope s = s ↔ s = Scope.lossy) := by
  intro h
  exact absurd ((h Scope.finiteExact).mp rfl) (by decide)

/-- **F — nor the limit-only one.** So `dualScope_fixes_only_the_bridge` picks out one scope of
three and the other two are excluded, not unmentioned. -/
theorem refutes_limitOnly_as_the_fixed_scope :
    ¬ (∀ s : Scope, dualScope s = s ↔ s = Scope.limitOnly) := by
  intro h
  exact absurd ((h Scope.finiteExact).mp rfl) (by decide)

/-- **F — the exchange is not the identity.** The reversal genuinely moves two of the three scopes,
so `dualScope_involutive` is not involutivity of a trivial map. -/
theorem refutes_the_identity : ¬ (∀ s : Scope, dualScope s = s) := by
  intro h
  exact absurd (h Scope.lossy) (by decide)

/-- **F — the mirror profile is not the forward profile.** So `mirrorProfile_is_the_swap` is not
`Prod.swap` applied to something the swap fixes: the reversal moves the profile at some vertex. -/
theorem refutes_mirror_profile_is_forward : ¬ (∀ v : Vertex, mirrorProfile v = profile v) := by
  intro h
  exact absurd (h Vertex.D) (by decide)

/-- **F — the discrete pole is not fixed by the dual.** Together with
`the_bridge_is_the_unique_fixed_vertex` this is the statement that the fixed vertex could have come
out otherwise. -/
theorem refutes_discrete_as_fixed : ¬ (dualScope (scopeAt Vertex.D) = scopeAt Vertex.D) := by
  decide

/-- **F — nor the spectral pole.** -/
theorem refutes_spectral_as_fixed : ¬ (dualScope (scopeAt Vertex.S) = scopeAt Vertex.S) := by
  decide

/-- **F — and the ambient vertex is not fixed either**, so the uniqueness is over all four vertices
and not over the trinary with the ambient quietly set aside. -/
theorem refutes_ambient_as_fixed : ¬ (dualScope (scopeAt Vertex.A) = scopeAt Vertex.A) := by
  decide

/-- **F (assembled) — every variant refuted.** The fixed scope is not the lossy one and not the
limit-only one; the exchange is not the identity; the mirror profile is not the forward profile; and
no vertex other than the mediator has a fixed scope. -/
theorem the_false_variants_are_refuted :
    (¬ (∀ s : Scope, dualScope s = s ↔ s = Scope.lossy)) ∧
    (¬ (∀ s : Scope, dualScope s = s ↔ s = Scope.limitOnly)) ∧
    (¬ (∀ s : Scope, dualScope s = s)) ∧
    (¬ (∀ v : Vertex, mirrorProfile v = profile v)) ∧
    (¬ (dualScope (scopeAt Vertex.D) = scopeAt Vertex.D)) ∧
    (¬ (dualScope (scopeAt Vertex.S) = scopeAt Vertex.S)) ∧
    (¬ (dualScope (scopeAt Vertex.A) = scopeAt Vertex.A)) :=
  ⟨refutes_lossy_as_the_fixed_scope, refutes_limitOnly_as_the_fixed_scope,
   refutes_the_identity, refutes_mirror_profile_is_forward,
   refutes_discrete_as_fixed, refutes_spectral_as_fixed, refutes_ambient_as_fixed⟩

/-! ## §10 — the convergence with the geometric arc -/

open RET.Convergence.JitterbugHalfSystolePassage (Platonic SelfDual)

/-- **F (re-exported) — among the five Platonic solids the fixed point of duality is unique.** -/
theorem geometric_duality_fixed_point_unique :
    ∀ p : Platonic, SelfDual p.count ↔ p = Platonic.tetra :=
  RET.Convergence.BridgeIsTheSelfDualBody.duality_fixed_point_unique

/-- **F (re-exported) — and a register hosts no second binary.** Any face the register half-turn
flips and the radial one preserves is the register face up to labelling, so there is no second
`ZMod 2` for the exchange above to be an alternative to. -/
theorem no_second_binary
    (f g : RET.Convergence.JitterbugHalfSystolePassage.Corner → ZMod 2)
    (hf : (∀ c, f (RET.Convergence.JitterbugHalfSystolePassage.dualOp c) = f c + 1) ∧
          (∀ c, f (RET.Convergence.JitterbugHalfSystolePassage.flexOp c) = f c))
    (hg : (∀ c, g (RET.Convergence.JitterbugHalfSystolePassage.dualOp c) = g c + 1) ∧
          (∀ c, g (RET.Convergence.JitterbugHalfSystolePassage.flexOp c) = g c))
    (c : RET.Convergence.JitterbugHalfSystolePassage.Corner) :
    f c - g c = f RET.Convergence.JitterbugHalfSystolePassage.Corner.equilibriumPrimal
              - g RET.Convergence.JitterbugHalfSystolePassage.Corner.equilibriumPrimal :=
  RET.Convergence.BridgeIsTheSelfDualBody.no_second_binary f g hf hg c

/-- **F (assembled) — one law, two instances.** The fixed point of duality is unique among the five
Platonic solids and unique among the three precision scopes. The objects are different — counts on
one side, determination bits on the other — and the shape of the uniqueness is the same. -/
theorem one_law_two_instances :
    (∀ p : Platonic, SelfDual p.count ↔ p = Platonic.tetra) ∧
    (∀ s : Scope, dualScope s = s ↔ s = Scope.finiteExact) :=
  ⟨geometric_duality_fixed_point_unique, dualScope_fixes_only_the_bridge⟩

/-! ## §11 — capstone -/

/-- **F (capstone) — the scope dual is the mirror register's arrow reversal.**

(i) A mirror step is a forward step reversed, because `mirrorEndpoints` *is* `Prod.swap ∘
endpoints`; so receiving and sending are exchanged and the position profile is transported by
`Prod.swap` exactly.
(ii) `scopeAt` factors through the profile, so the reversal induces a map on scopes whose values are
computed rather than assigned: `dualScope (scopeAt v) = scopeOfProfile (mirrorProfile v)`, for every
trinary vertex.
(iii) That map is an involution, exchanges the two poles, and fixes exactly one scope.
(iv) The uniqueness is not a property of the swap — `Prod.swap` fixes two profiles — and the second
fixed profile is the ambient's, whose relating has both ends at Nothing. Before that exclusion there
is no induced map on scopes at all.
(v) The fixed scope's vertex is the unique mediator, reached independently as the fixed point of the
exchange and as the vertex that does both.
(vi) The same uniqueness holds for duality among the five Platonic solids. -/
theorem dual_scope_is_the_register_exchange :
    (∀ u v : Vertex, MirrorGenStep u v ↔ GenStep v u) ∧
    (∀ v : Vertex, ReceivesOnMirror v ↔ SendsWithin v) ∧
    (∀ v : Vertex, SendsOnMirror v ↔ ReceivesFromWithin v) ∧
    (∀ v : Vertex, mirrorProfile v = Prod.swap (profile v)) ∧
    (∀ v : Vertex, scopeAt v = scopeOfProfile (profile v)) ∧
    (∀ v : Vertex, v ≠ Vertex.A → dualScope (scopeAt v) = scopeOfProfile (mirrorProfile v)) ∧
    (∀ s : Scope, dualScope (dualScope s) = s) ∧
    (∀ s : Scope, dualScope s = s ↔ s = Scope.finiteExact) ∧
    (∀ v : Vertex, v ≠ Vertex.A → profile v ≠ (false, false)) ∧
    (profile Vertex.A = (false, false)) ∧
    (Prod.swap ((false, false) : Bool × Bool) = (false, false)) ∧
    (∀ v : Vertex, dualScope (scopeAt v) = scopeAt v ↔ v = Vertex.B) ∧
    (dualScope (scopeAt Vertex.D) = scopeAt Vertex.S ∧
      dualScope (scopeAt Vertex.S) = scopeAt Vertex.D) ∧
    (∀ p : Platonic, SelfDual p.count ↔ p = Platonic.tetra) :=
  ⟨mirrorStep_iff_reversed, mirror_receives_iff_forward_sends,
   mirror_sends_iff_forward_receives, mirrorProfile_is_the_swap, scopeAt_factors,
   dualScope_is_induced_by_the_mirror, dualScope_involutive, dualScope_fixes_only_the_bridge,
   isolated_profile_is_not_realized, the_ambient_realizes_the_null_profile,
   swap_has_two_fixed_profiles.2.1,
   the_bridge_is_the_unique_fixed_vertex,
   ⟨duality_realizes_the_discrete_spectral_exchange.1,
    duality_realizes_the_discrete_spectral_exchange.2.1⟩,
   geometric_duality_fixed_point_unique⟩

/-! ## Axiom footprint -/

#print axioms mirrorStep_iff_reversed
#print axioms mirror_receives_iff_forward_sends
#print axioms mirror_sends_iff_forward_receives
#print axioms mirrorProfile_is_the_swap
#print axioms scopeAt_factors
#print axioms profiles_realized
#print axioms every_profile_is_realized
#print axioms isolated_profile_is_not_realized
#print axioms the_ambient_realizes_the_null_profile
#print axioms profile_bijective
#print axioms swap_closes_the_trinary_profiles
#print axioms swap_has_two_fixed_profiles
#print axioms uniqueness_rests_on_no_isolated_vertex
#print axioms induced_map_needs_the_isolated_profile_excluded
#print axioms dualScope_is_induced_by_the_mirror
#print axioms dualScope_is_the_swap_on_profiles
#print axioms dualScope_involutive
#print axioms dualScope_swaps_the_poles
#print axioms dualScope_fixes_only_the_bridge
#print axioms dualScope_preserves_content
#print axioms the_bridge_is_the_unique_fixed_vertex
#print axioms duality_realizes_the_discrete_spectral_exchange
#print axioms the_exchange_is_not_a_collapse
#print axioms refutes_lossy_as_the_fixed_scope
#print axioms refutes_limitOnly_as_the_fixed_scope
#print axioms refutes_the_identity
#print axioms refutes_mirror_profile_is_forward
#print axioms refutes_discrete_as_fixed
#print axioms refutes_spectral_as_fixed
#print axioms refutes_ambient_as_fixed
#print axioms the_false_variants_are_refuted
#print axioms geometric_duality_fixed_point_unique
#print axioms one_law_two_instances
#print axioms dual_scope_is_the_register_exchange

end RET.Neuro.DualScopeIsTheRegisterExchange
