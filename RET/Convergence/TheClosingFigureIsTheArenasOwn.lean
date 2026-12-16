/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheClosingFigureIsTheArenasOwn — the arena admits no non-trivial relabelling, so a
  structure-preserving identification of it is unique where it exists; and the two-place reading that
  made "CA-0's vertex set IS the bridge's vertex set" look like an open identification is malformed
  twice over — the bridge is a MEMBER of the set, and it is not a pole at all

## The identification this closes, and why it was malformed

`BridgeBodyIsAPolytope` names one identification in its honest scope, and calls it the only one left
on the geometric leg:

  > *"that CA-0's vertex set `{D,B,S,A}` **is** the bridge's vertex set — i.e. that the bridge's
  > figure is the architecture's own skeleton rather than some other 4-element set."*

**As it stood the phrase was malformed in two independent ways, and both are already theorems.** It
read *"the bridge pole's vertex set"*, in a module then named `BridgePoleIsAPolytope`; the wording and
the module were corrected on 2026-09-05 and the second defect below is what remains of it.

*First, the bridge is not a pole.* `IRCVertexSelfRelations.the_bridge_is_neither_pole` and
`TheIonicFourAreSeparated.bridge_is_neither_pole`: each pole fixes a point the bridge does not,
strictly in both directions. `bridge_is_both_poles` gives the positive form — the bridge is fixed
exactly where **both** poles are, so it is their intersection and not an end. A pole is an end of a
binary, and the exchange **swaps the two ends and fixes the bridge**
(`dualScope_swaps_the_poles`, `dualScope_fixes_only_the_bridge`,
`DeckLegsCarryTheTwoScopes.the_fixed_scope_is_neither_leg`); `MutualForcingNoSelfMediation` says the
same thing from the other side — the mediator is precisely what neither register hosts. So "the
bridge pole" named nothing: the bridge is the mediator, the fixed point, the weld. A name is not
kernel-checked, which is why that one stood while the theorems refuting it were shipped.

*Second, the bridge owns no set.* `CompleteFigureIsTheBridgePrinciple.bridge_is_a_vertex` — the
bridge is a **member** of `{D,B,S,A}`, and a member does not own the set it belongs to. That module
drew the consequence for the *carrier* — what is aspect-relative is the **figure**, not the set it is
drawn on — and the residual identification is what was left of speaking as though the carrier were
aspect-relative after all.

So the well-formed question is not *"are these two 4-element sets the same?"* but *"is the figure the
bridge carries the complete one on the arena?"* — and that is `adj_is_the_complete_figure`, already a
theorem.

This module supplies what makes the dissolution safe rather than verbal.

## §1 — the arena is RIGID, so there is no menu even if one insisted on a second carrier

The obvious worry about any identification of two four-element carriers is
`TheSeptetIsForcedTheLabellingIsNot`'s: all `24` bijections qualify, so a pick carries nothing. That
objection applies to a **structureless** carrier. The arena is not structureless, and the outcome is
the opposite of the septet's: rather than every bijection qualifying, **at most one does**.

  > **`arena_is_rigid`** — the only permutation of `{D,B,S,A}` preserving the forward generator step
  > relation is the identity.

and it is derived rather than decided over the twenty-four permutations:

* the ambient is the **unique** vertex nothing steps into (`ambient_is_the_unique_pure_source`), so
  any step-preserving permutation fixes it (`relabelling_fixes_the_ambient`);
* fixing the ambient, the permutation preserves both position bits, hence the whole profile
  (`relabelling_preserves_profile`) — the `≠ ambient` clauses in `ReceivesFromWithin` / `SendsWithin`
  are exactly what needed the ambient fixed first;
* and the profile is **injective on the trinary** (`OneReinforcingComponentAtTwoStrata.trinaryProfile_injective`
  — the same faithfulness that makes the trinary's cardinality `2² − 1`), so each trinary vertex is
  fixed too.

Then `unique_of_rigid`, over arbitrary carriers: a rigid target admits **at most one**
structure-preserving bijection from anywhere. So the identification is forced in the only sense a
map can be — not selected from several, but unique where it exists.

## §2 — the dichotomy one arity up

`BridgeBodyIsAPolytope.simplexCount n = ⟨C(n,1), C(n,2), C(n,3)⟩` reads *every vertex, every pair an
edge, every triple a 2-cell*. The pair clause is carried by the relatings: any two distinct ones are
related (`CompleteFigureIsTheBridgePrinciple.relating_figure_is_complete`).

The empty-or-complete law for figures invariant under every relabelling holds one arity up
(`unprivileged3_is_empty_or_complete`, from `perm_three_transitive`): such a ternary figure relates
all distinct triples or none.

## What the sections do together

The bridge's figure is the complete figure on the arena, carried by the relatings; the closing
cardinality is unique (`closes_only_at_four`); and the arena admits no relabelling, so nothing about
the identification is free. There is one carrier, one figure on it, and one map.

## Honest scope

F (0-sorry, no `native_decide`, this module): that the ambient is the unique vertex nothing steps
into; that a step-preserving permutation fixes it and then preserves both position bits and the
profile; the profile's injectivity on the trinary, routed through the shipped
`trinaryProfile_injective`; the arena's rigidity; the general at-most-one lemma over arbitrary
carriers; 3-transitivity of the arena's permutations and the arity-3 empty-or-complete law for
invariant ternary figures; a second computation of the skeleton's completeness from the edge
structure's invariance; and the re-exports of `bridge_is_a_vertex` and `adj_is_the_complete_figure`.

**What is already closed upstream, and must not be re-imported as a residual.** That the bridge has a
geometric realization at all is **derived**, not read: `BridgeBodyIsAPolytope` strips "polytope" to
what it certifies — a finite figure that **closes**, `χ = 2` — and derives closure arithmetically,
stating outright that *"it is derived here, and nothing geometric is assumed"*. And the body is the
**tetrahedron** by three shipped routes: mediation (`BridgeIsTheSelfDualBody`, via
`duality_fixed_point_unique`), closure-and-complementarity (`simplex_four_is_tetra` +
`simplex_four_selfDual`, assembled at `two_routes_one_body`), and the architecture's own skeleton
(`CA0SkeletonIsTetrahedron.skeleton_is_tetrahedron`).

`BridgeIsTheSelfDualBody`'s scope note says polytope-hood is a reading "**not proved here**" — scoped
to that module, and closed by `BridgeBodyIsAPolytope`, which imports it. Quoting that line forward as
a live open manufactures a residual out of a stale self-description: trap 1 via trap 6, and the
failure `MinimalBinaryIsTheOrientationCharacter`'s correction block exists to prevent.

**The uniqueness lemma says at most one, not at least one — and that is its content, not a gap.**
What rules out a second carrier is the membership fact: the bridge is in the set, so "the bridge's
vertex set" denotes the arena its figure is drawn on or it denotes nothing. `unique_of_rigid` then
says that once there is a carrier there is one map.

**The structure `PreservesStep` preserves is the generator-grade step relation.** The element-grade
one gives the same rigidity by the same argument — the ambient still has no in-step and the discrete
pole still receives nothing from within at element grade
(`DirectedSkeletonAndTheBridgeCut.discrete_is_the_source`) — so the choice of grading is not
load-bearing.

No classical import enters any statement.
-/

import RET.Convergence.OneReinforcingComponentAtTwoStrata
import RET.Convergence.CompleteFigureIsTheBridgePrinciple
import RET.Neuro.DirectedSkeletonAndTheBridgeCut
import Mathlib

set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace RET.Convergence.TheClosingFigureIsTheArenasOwn

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Neuro.DirectedSkeletonAndTheBridgeCut (GenStep)
open RET.Neuro.ScopeIsIndexedByTheVertex (ReceivesFromWithin SendsWithin)
open RET.Neuro.DualScopeIsTheRegisterExchange (profile)
open RET.Convergence.CompleteFigureIsTheBridgePrinciple
  (Figure Unprivileged completeFigure bridge_is_a_vertex perm_two_transitive
   unprivileged_is_empty_or_complete adj_is_the_complete_figure)

/-! ## §1 — the arena is rigid -/

/-- A **relabelling of the arena**: a permutation of the vertices preserving the forward generator
step relation. Nothing else is required of it — this is the weakest structure the arena carries that
is not already symmetric by construction. -/
def PreservesStep (σ : Equiv.Perm Vertex) : Prop :=
  ∀ u v : Vertex, GenStep (σ u) (σ v) ↔ GenStep u v

/-- **F — the ambient is the UNIQUE vertex nothing steps into.** Every other vertex has the ambient's
own drive arriving at it; the ambient has no forward in-step from anything distinct from itself. This
is what pins it under any relabelling. -/
theorem ambient_is_the_unique_pure_source (v : Vertex) :
    (∀ u : Vertex, u ≠ v → ¬ GenStep u v) ↔ v = Vertex.A := by
  revert v; decide

/-- **F — so a relabelling fixes the ambient.** Its image would have to be a vertex nothing steps
into, and there is only one. -/
theorem relabelling_fixes_the_ambient (σ : Equiv.Perm Vertex) (h : PreservesStep σ) :
    σ Vertex.A = Vertex.A := by
  refine (ambient_is_the_unique_pure_source (σ Vertex.A)).mp ?_
  intro u hu hstep
  have hne : σ.symm u ≠ Vertex.A := by
    intro hc
    apply hu
    rw [← Equiv.apply_symm_apply σ u, hc]
  refine (ambient_is_the_unique_pure_source Vertex.A).mpr rfl (σ.symm u) hne ?_
  have hb := h (σ.symm u) Vertex.A
  rw [Equiv.apply_symm_apply] at hb
  exact hb.mp hstep

/-- **F — receiving from within is being stepped into by another trinary vertex.** The position bit
is the in-end of the vertex's relating; on the skeleton it is this. -/
theorem receives_iff_stepped_into (v : Vertex) :
    ReceivesFromWithin v ↔ ∃ u : Vertex, u ≠ Vertex.A ∧ u ≠ v ∧ GenStep u v := by
  revert v; decide

/-- **F — at a trinary vertex, sending within is stepping into another trinary vertex.** At the ambient
the two differ: its relating has both ends at Nothing, so it sends nothing within, while the skeleton
draws its drive into the views. -/
theorem sends_iff_steps_into (v : Vertex) (hv : v ≠ Vertex.A) :
    SendsWithin v ↔ ∃ w : Vertex, w ≠ Vertex.A ∧ w ≠ v ∧ GenStep v w := by
  revert hv; revert v; decide

/-- **F — and then it preserves the first position bit.** The `≠ ambient` clause in
`ReceivesFromWithin` is why the ambient had to be fixed first. -/
theorem relabelling_preserves_receives (σ : Equiv.Perm Vertex) (h : PreservesStep σ) (v : Vertex) :
    ReceivesFromWithin (σ v) ↔ ReceivesFromWithin v := by
  rw [receives_iff_stepped_into, receives_iff_stepped_into]
  have hA := relabelling_fixes_the_ambient σ h
  constructor
  · rintro ⟨u, huA, huv, hstep⟩
    refine ⟨σ.symm u, ?_, ?_, ?_⟩
    · intro hc; apply huA; rw [← Equiv.apply_symm_apply σ u, hc, hA]
    · intro hc; apply huv; rw [← Equiv.apply_symm_apply σ u, hc]
    · have hb := h (σ.symm u) v
      rw [Equiv.apply_symm_apply] at hb
      exact hb.mp hstep
  · rintro ⟨u, huA, huv, hstep⟩
    refine ⟨σ u, ?_, ?_, (h u v).mpr hstep⟩
    · intro hc; apply huA; rw [← hA] at hc; exact σ.injective hc
    · intro hc; exact huv (σ.injective hc)

/-- **F — and the second.** -/
theorem relabelling_preserves_sends (σ : Equiv.Perm Vertex) (h : PreservesStep σ) (v : Vertex) :
    SendsWithin (σ v) ↔ SendsWithin v := by
  have hA := relabelling_fixes_the_ambient σ h
  by_cases hv : v = Vertex.A
  · rw [hv, hA]
  have hσv : σ v ≠ Vertex.A := fun hc => hv (σ.injective (hc.trans hA.symm))
  rw [sends_iff_steps_into _ hσv, sends_iff_steps_into _ hv]
  constructor
  · rintro ⟨w, hwA, hwv, hstep⟩
    refine ⟨σ.symm w, ?_, ?_, ?_⟩
    · intro hc; apply hwA; rw [← Equiv.apply_symm_apply σ w, hc, hA]
    · intro hc; apply hwv; rw [← Equiv.apply_symm_apply σ w, hc]
    · have hb := h v (σ.symm w)
      rw [Equiv.apply_symm_apply] at hb
      exact hb.mp hstep
  · rintro ⟨w, hwA, hwv, hstep⟩
    refine ⟨σ w, ?_, ?_, (h v w).mpr hstep⟩
    · intro hc; apply hwA; rw [← hA] at hc; exact σ.injective hc
    · intro hc; exact hwv (σ.injective hc)

/-- **F — hence it preserves the whole position profile.** -/
theorem relabelling_preserves_profile (σ : Equiv.Perm Vertex) (h : PreservesStep σ) (v : Vertex) :
    profile (σ v) = profile v := by
  have h1 := relabelling_preserves_receives σ h v
  have h2 := relabelling_preserves_sends σ h v
  show (decide (ReceivesFromWithin (σ v)), decide (SendsWithin (σ v)))
      = (decide (ReceivesFromWithin v), decide (SendsWithin v))
  rw [decide_eq_decide.mpr h1, decide_eq_decide.mpr h2]

/-- **F — the profile is injective on the trinary**, routed through the shipped
`trinaryProfile_injective`: the same faithfulness that makes the trinary's cardinality `2² − 1` is
what makes the relabelling argument close. -/
theorem profile_injective_on_the_trinary {u v : Vertex}
    (hu : u ≠ Vertex.A) (hv : v ≠ Vertex.A) (h : profile u = profile v) : u = v := by
  have hsub :
      RET.Convergence.OneReinforcingComponentAtTwoStrata.trinaryProfile ⟨u, hu⟩
        = RET.Convergence.OneReinforcingComponentAtTwoStrata.trinaryProfile ⟨v, hv⟩ :=
    Subtype.ext h
  exact congrArg Subtype.val
    (RET.Convergence.OneReinforcingComponentAtTwoStrata.trinaryProfile_injective hsub)

/-- **F — THE ARENA IS RIGID.** The only relabelling of `{D,B,S,A}` preserving the forward generator
step relation is the identity. Derived rather than decided: the ambient is pinned by having no
in-step, and the trinary is pinned by the position profile being faithful on it. -/
theorem arena_is_rigid (σ : Equiv.Perm Vertex) (h : PreservesStep σ) : ∀ v : Vertex, σ v = v := by
  intro v
  by_cases hv : v = Vertex.A
  · subst hv; exact relabelling_fixes_the_ambient σ h
  · have hA := relabelling_fixes_the_ambient σ h
    have hσv : σ v ≠ Vertex.A := by
      intro hc
      apply hv
      rw [← hA] at hc
      exact σ.injective hc
    exact profile_injective_on_the_trinary hσv hv (relabelling_preserves_profile σ h v)

/-- **F — and the identity is a relabelling**, so rigidity is not vacuous. -/
theorem identity_preserves_step : PreservesStep (Equiv.refl Vertex) := fun u v => Iff.rfl

/-! ## §2 — a rigid target admits at most one identification -/

/-- **F — NO MENU: a rigid target admits at most ONE structure-preserving bijection, from
anywhere.** If the only structure-preserving permutation of `Y` is the identity, any two
structure-preserving bijections `X ≃ Y` agree. So an identification of a rigid carrier is never
selected from several — it is unique where it exists.

This is the opposite outcome to `TheSeptetIsForcedTheLabellingIsNot`, and for the opposite reason:
there the carrier was structureless and *every* bijection qualified, carrying nothing; here the
carrier is rigid and *at most one* does. -/
theorem unique_of_rigid {X Y : Type} (R : Y → Y → Prop) (S : X → X → Prop)
    (hrigid : ∀ σ : Equiv.Perm Y, (∀ a b, R (σ a) (σ b) ↔ R a b) → ∀ y, σ y = y)
    (f g : X ≃ Y) (hf : ∀ a b, R (f a) (f b) ↔ S a b) (hg : ∀ a b, R (g a) (g b) ↔ S a b) :
    ∀ x, f x = g x := by
  have hσ : ∀ a b : Y, R ((g.symm.trans f) a) ((g.symm.trans f) b) ↔ R a b := by
    intro a b
    calc R (f (g.symm a)) (f (g.symm b))
        ↔ S (g.symm a) (g.symm b) := hf _ _
      _ ↔ R (g (g.symm a)) (g (g.symm b)) := (hg _ _).symm
      _ ↔ R a b := by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  intro x
  have := hrigid (g.symm.trans f) hσ (g x)
  simpa using this

/-- **F — applied to the arena: at most one identification of anything with it.** Any two bijections
from a carrier onto the arena that carry the same relation to the forward step relation are the same
bijection. There is nothing to choose. -/
theorem at_most_one_identification_of_the_arena {X : Type} (S : X → X → Prop)
    (f g : X ≃ Vertex)
    (hf : ∀ a b, GenStep (f a) (f b) ↔ S a b) (hg : ∀ a b, GenStep (g a) (g b) ↔ S a b) :
    ∀ x, f x = g x :=
  unique_of_rigid GenStep S arena_is_rigid f g hf hg

/-! ## §3 — the empty-or-complete law for invariant figures, one arity up -/

/-- A **ternary figure** on the arena: which triples stand in it. -/
abbrev Figure3 := Vertex → Vertex → Vertex → Prop

/-- A ternary figure is **unprivileged** when it is invariant under every relabelling of the vertices,
with the figure held fixed — the arity-3 counterpart of `CompleteFigureIsTheBridgePrinciple.Unprivileged`. -/
def Unprivileged3 (R : Figure3) : Prop :=
  ∀ (σ : Equiv.Perm Vertex) (u v w : Vertex), R (σ u) (σ v) (σ w) ↔ R u v w

/-- **F — the vertex permutations are 3-transitive**: any distinct triple can be carried to any
other. The arity-3 counterpart of `perm_two_transitive`. -/
theorem perm_three_transitive :
    ∀ u v w u' v' w' : Vertex, u ≠ v → v ≠ w → u ≠ w → u' ≠ v' → v' ≠ w' → u' ≠ w' →
      ∃ σ : Equiv.Perm Vertex, σ u = u' ∧ σ v = v' ∧ σ w = w' := by decide

/-- **F — THE DICHOTOMY, ONE ARITY UP.** A ternary figure invariant under every relabelling relates
every distinct triple, or none. -/
theorem unprivileged3_is_empty_or_complete (R : Figure3) (hU : Unprivileged3 R) :
    (∀ u v w : Vertex, u ≠ v → v ≠ w → u ≠ w → R u v w) ∨
    (∀ u v w : Vertex, u ≠ v → v ≠ w → u ≠ w → ¬ R u v w) := by
  by_cases h : ∃ a b c : Vertex, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ R a b c
  · left
    obtain ⟨a, b, c, hab, hbc, hac, hR⟩ := h
    intro u v w huv hvw huw
    obtain ⟨σ, hσu, hσv, hσw⟩ := perm_three_transitive a b c u v w hab hbc hac huv hvw huw
    have hinv := hU σ a b c
    rw [hσu, hσv, hσw] at hinv
    exact hinv.mpr hR
  · right
    intro u v w huv hvw huw hR
    exact h ⟨u, v, w, huv, hvw, huw, hR⟩

/-- **F — the complete ternary figure is unprivileged**, so it is one of the dichotomy's two
branches. -/
theorem complete3_is_unprivileged :
    Unprivileged3 (fun u v w : Vertex => u ≠ v ∧ v ≠ w ∧ u ≠ w) := by
  intro σ u v w
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun hc => h1 (congrArg σ hc), fun hc => h2 (congrArg σ hc),
      fun hc => h3 (congrArg σ hc)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun hc => h1 (σ.injective hc), fun hc => h2 (σ.injective hc),
      fun hc => h3 (σ.injective hc)⟩

/-- **F — the arena's three-element subsets number `C(4,3)`.** -/
theorem three_element_subsets_card :
    (Finset.univ.filter (fun s : Finset Vertex => s.card = 3)).card = Nat.choose 4 3 := by decide

/-- **F — which is the shipped closing figure's face count.** -/
theorem the_face_count_is_the_closing_figures :
    (Finset.univ.filter (fun s : Finset Vertex => s.card = 3)).card
      = (RET.Convergence.BridgeBodyIsAPolytope.simplexCount 4).F := by decide

/-! ## §3b — a second computation of the skeleton's completeness, from the edge structure

The skeleton's completeness is carried by the relatings:
`CompleteFigureIsTheBridgePrinciple.relating_figure_is_complete` from any two distinct relatings being
related, and `CA0SkeletonIsTetrahedron.skeleton_complete` through the derived edges
(`TheCouplingEdgesAreForcedByTheRelatings.derived_skeleton_complete`,
`shipped_edge_iff_derived_edge`). Neither route consults `Unprivileged`.

This section computes the same fact a second way. `adj_is_unprivileged_directly` decides the
invariance of `Adj` under every relabelling from the `endpoints` function, without appeal to
completeness; the empty-or-complete dichotomy together with one adjacent pair then returns
completeness (`skeleton_complete_via_invariance`). `symmetry_alone_does_not_give_completeness` shows
the invariance does not suffice alone: the empty figure is invariant too. -/

open RET.Convergence.CA0SkeletonIsTetrahedron (Adj)

/-- **F — the architecture's figure is permutation-invariant, decided on the EDGE STRUCTURE.** No
appeal to completeness: this asks only whether relabelling moves the adjacency relation, which is a
question about the `endpoints` function. -/
theorem adj_is_unprivileged_directly : Unprivileged Adj := by
  show ∀ (σ : Equiv.Perm Vertex) (u v : Vertex), Adj (σ u) (σ v) ↔ Adj u v
  decide

/-- **F — and one pair is adjacent**, decided on its own rather than read off the complete
skeleton. -/
theorem one_pair_is_adjacent : Adj Vertex.D Vertex.B := by decide

/-- **F — completeness, computed from the edge structure's invariance.** `Adj` is invariant under
every relabelling, decided on the edge structure, and contains one edge; the dichotomy returns every
edge. -/
theorem skeleton_complete_via_invariance : ∀ u v : Vertex, u ≠ v → Adj u v := by
  rcases unprivileged_is_empty_or_complete Adj adj_is_unprivileged_directly with h | h
  · exact h
  · exact absurd one_pair_is_adjacent (h Vertex.D Vertex.B (by decide))

/-- **F — invariance alone does not give completeness.** The empty figure is invariant too, so the
adjacent pair is what selects between the dichotomy's two branches. -/
theorem symmetry_alone_does_not_give_completeness :
    Unprivileged (fun _ _ : Vertex => False) ∧
    ¬ (∀ u v : Vertex, u ≠ v → (fun _ _ : Vertex => False) u v) := by
  refine ⟨fun _ _ _ => Iff.rfl, ?_⟩
  intro h
  exact h Vertex.D Vertex.B (by decide)

/-! ## §4 — the dissolution: the bridge is a MEMBER, so it owns no set -/

/-- **F (re-exported) — the bridge is a vertex of the arena.** A pole that belongs to a set does not
own it, so "the bridge's vertex set" cannot denote a set the bridge has of its own. -/
theorem the_bridge_is_a_member : Vertex.B ∈ (Finset.univ : Finset Vertex) := bridge_is_a_vertex

/-- **F (re-exported) — what is aspect-relative is the FIGURE, and the arena's figure is the complete
one.** So the well-formed statement — *the bridge's figure is the complete figure on the arena* — is
already a theorem, and the two-place identification was the residue of treating the carrier as
aspect-relative after it had been shown not to be. -/
theorem the_arenas_figure_is_the_complete_one (u v : Vertex) :
    RET.Convergence.CA0SkeletonIsTetrahedron.Adj u v ↔ completeFigure u v :=
  adj_is_the_complete_figure u v

/-- **F (assembled) — THE MAPPING IS FORCED, in the only sense a map can be.**

(i) The bridge is a **member** of the arena, so the arena is not a set the pole owns and needs
matching to; what is aspect-relative is the figure, and the arena's figure is the complete one.
(ii) Should one nevertheless posit a second carrier, the arena is **rigid** — so at most one
structure-preserving bijection onto it exists. The identification is never selected from several.
(iii) A figure invariant under every relabelling is empty or complete, at pairs and at triples. -/
theorem the_mapping_is_forced :
    (Vertex.B ∈ (Finset.univ : Finset Vertex)) ∧
    (∀ u v : Vertex, RET.Convergence.CA0SkeletonIsTetrahedron.Adj u v ↔ completeFigure u v) ∧
    (∀ σ : Equiv.Perm Vertex, PreservesStep σ → ∀ v : Vertex, σ v = v) ∧
    (∀ {X : Type} (S : X → X → Prop) (f g : X ≃ Vertex),
      (∀ a b, GenStep (f a) (f b) ↔ S a b) → (∀ a b, GenStep (g a) (g b) ↔ S a b) →
      ∀ x, f x = g x) ∧
    (∀ R : Figure, Unprivileged R →
      (∀ u v : Vertex, u ≠ v → R u v) ∨ (∀ u v : Vertex, u ≠ v → ¬ R u v)) ∧
    (∀ R : Figure3, Unprivileged3 R →
      (∀ u v w : Vertex, u ≠ v → v ≠ w → u ≠ w → R u v w) ∨
      (∀ u v w : Vertex, u ≠ v → v ≠ w → u ≠ w → ¬ R u v w)) :=
  ⟨the_bridge_is_a_member, the_arenas_figure_is_the_complete_one, arena_is_rigid,
   fun S f g hf hg => at_most_one_identification_of_the_arena S f g hf hg,
   unprivileged_is_empty_or_complete, unprivileged3_is_empty_or_complete⟩

/-! ## §5 — the false variants, refuted -/

/-- **F — the arena is NOT structureless.** The forward step relation is not preserved by every
permutation: the transposition exchanging the discrete pole and the ambient breaks it. So the
septet's *"every bijection qualifies and carries nothing"* verdict does not apply here, and the
rigidity above is not a statement about an object with nothing to preserve. -/
theorem the_arena_is_not_structureless :
    ∃ σ : Equiv.Perm Vertex, ¬ PreservesStep σ := by
  refine ⟨Equiv.swap Vertex.D Vertex.A, ?_⟩
  intro h
  have := arena_is_rigid _ h Vertex.D
  rw [Equiv.swap_apply_left] at this
  exact absurd this (by decide)

/-- **F — and adjacency alone would NOT have pinned it.** The arena's underlying simple graph is
complete, and a complete graph is preserved by every permutation — so the rigidity comes from the
*directed* step relation and not from the skeleton. Reading the arena through `Adj` makes it look
symmetric, which is exactly the error `DirectedSkeletonAndTheBridgeCut` was written to prevent. -/
theorem adjacency_alone_does_not_pin_it (σ : Equiv.Perm Vertex) (u v : Vertex) :
    RET.Convergence.CA0SkeletonIsTetrahedron.Adj (σ u) (σ v) ↔
      RET.Convergence.CA0SkeletonIsTetrahedron.Adj u v := by
  rw [the_arenas_figure_is_the_complete_one, the_arenas_figure_is_the_complete_one]
  exact RET.Convergence.CompleteFigureIsTheBridgePrinciple.complete_is_unprivileged σ u v

/-! ## §6 — capstone -/

/-- **F (capstone) — the closing figure is the arena's own.**

(i) The bridge is a member of `{D,B,S,A}`, so the set is not the bridge's to own; what is aspect-relative
is the figure, and the arena's figure is the complete one — already a theorem.
(ii) The arena is **rigid**: the ambient is the unique vertex nothing steps into, hence fixed by any
step-preserving relabelling; with it fixed the position bits are preserved; and the profile is
faithful on the trinary. So the only relabelling is the identity.
(iii) Rigidity gives **at most one** structure-preserving identification of the arena from any
carrier — the opposite outcome to the structureless septet, where all bijections qualified and none
carried content.
(iv) The arena is genuinely not structureless — the discrete↔ambient transposition breaks the step
relation — and the rigidity comes from the *directed* relation, since adjacency alone is preserved by
everything.
(v) And a figure invariant under every relabelling is empty or complete at arity two and at arity
three. -/
theorem the_closing_figure_is_the_arenas_own :
    (∀ v : Vertex, (∀ u : Vertex, u ≠ v → ¬ GenStep u v) ↔ v = Vertex.A) ∧
    (∀ σ : Equiv.Perm Vertex, PreservesStep σ → σ Vertex.A = Vertex.A) ∧
    (∀ (σ : Equiv.Perm Vertex), PreservesStep σ → ∀ v : Vertex, profile (σ v) = profile v) ∧
    (∀ σ : Equiv.Perm Vertex, PreservesStep σ → ∀ v : Vertex, σ v = v) ∧
    (∃ σ : Equiv.Perm Vertex, ¬ PreservesStep σ) ∧
    (∀ {X : Type} (S : X → X → Prop) (f g : X ≃ Vertex),
      (∀ a b, GenStep (f a) (f b) ↔ S a b) → (∀ a b, GenStep (g a) (g b) ↔ S a b) →
      ∀ x, f x = g x) ∧
    (∀ R : Figure3, Unprivileged3 R →
      (∀ u v w : Vertex, u ≠ v → v ≠ w → u ≠ w → R u v w) ∨
      (∀ u v w : Vertex, u ≠ v → v ≠ w → u ≠ w → ¬ R u v w)) ∧
    (Vertex.B ∈ (Finset.univ : Finset Vertex)) :=
  ⟨ambient_is_the_unique_pure_source, relabelling_fixes_the_ambient,
   relabelling_preserves_profile, arena_is_rigid, the_arena_is_not_structureless,
   fun S f g hf hg => at_most_one_identification_of_the_arena S f g hf hg,
   unprivileged3_is_empty_or_complete, the_bridge_is_a_member⟩

/-! ## Axiom footprint -/

#print axioms ambient_is_the_unique_pure_source
#print axioms relabelling_fixes_the_ambient
#print axioms relabelling_preserves_receives
#print axioms relabelling_preserves_sends
#print axioms relabelling_preserves_profile
#print axioms profile_injective_on_the_trinary
#print axioms arena_is_rigid
#print axioms identity_preserves_step
#print axioms unique_of_rigid
#print axioms at_most_one_identification_of_the_arena
#print axioms perm_three_transitive
#print axioms unprivileged3_is_empty_or_complete
#print axioms complete3_is_unprivileged
#print axioms three_element_subsets_card
#print axioms the_face_count_is_the_closing_figures
#print axioms adj_is_unprivileged_directly
#print axioms one_pair_is_adjacent
#print axioms skeleton_complete_via_invariance
#print axioms symmetry_alone_does_not_give_completeness
#print axioms the_bridge_is_a_member
#print axioms the_arenas_figure_is_the_complete_one
#print axioms the_mapping_is_forced
#print axioms the_arena_is_not_structureless
#print axioms adjacency_alone_does_not_pin_it
#print axioms the_closing_figure_is_the_arenas_own

end RET.Convergence.TheClosingFigureIsTheArenasOwn
