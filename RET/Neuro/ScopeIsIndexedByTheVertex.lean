/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.ScopeIsIndexedByTheVertex — a precision scope is a function of the two end values of the
  vertex's relating, so the emission edge carries its tail vertex's scope by computation rather
  than by assignment

`ThreeEmissionLoci` put three σ mirror edges into the ambient and three precision scopes beside them,
and matched them by hand. This module removes the matching: the scope is **computed from the
vertex**, and the vertex is the edge's own tail.

**Two position bits, and they are the two ends of the vertex's relating.** A vertex is carried to a
cell of `TheTrinaryIsTheMinimalBinaryAtTheTwoEnds` — Move 5's value at the in-end and at the
out-end of a relating. It receives from within when its in-end is within (`ReceivesFromWithin`) and
sends within when its out-end is within (`SendsWithin`); by that module these are exactly receiving
and sending a within-step. `Mediates` is both. The three trinary vertices realise three of the four
combinations and the fourth, both ends at Nothing, is the ambient's (`no_isolated_trinary_vertex`,
`the_ambient_has_both_ends_at_nothing`). `Mediates` implies `ReceivesFromWithin` by construction.

**Two determination bits, off the scopes, matching.** A scope answers two questions: does a *bounded*
stage determine the content, and does the *whole* determine it. The bridge answers yes to both
(`bridge_finite_exact`). The spectral answers no then yes — no rung determines and the whole family
does. The discrete answers no then **no**: the reading is idempotent, so repeating it adds nothing and
the fibre is never separated (`lossy_is_not_determined_even_by_the_whole`). The fourth combination is
empty on this side too, since determining at a bounded stage determines a fortiori.

**So the two classifications have the same shape, and the assignment is forced.** `scopeAt` is
defined by the two position bits alone and mentions no vertex by name; evaluating it gives
`D ↦ lossy`, `B ↦ finiteExact`, `S ↦ limitOnly` (`scope_at_each_vertex`), and it is injective on the
trinary (`scopes_are_distinct_across_the_trinary`). Two vertices agreeing on both bits get the same
scope (`scope_is_determined_by_position`), which is what makes the assignment a computation and not a
choice: permuting the scopes would require permuting the end values.

**And the emission edges then carry their tails' scopes.** `emission_loci_are_three` puts the tail of
`σ_T` at `T` on the mirror face, so `emission_scopes` reads the three scopes straight off the three
edges, and `emission_carries_its_tail_scope` states that what any σ edge carries is a function of its
tail and of nothing else.

**The sharp statement the split produces.** Lossy and limit-only agree on the first bit — neither is
determined at any bounded stage — and differ on the second. So the discrete pole *destroys* and the
spectral pole *defers*, and that is a theorem
(`lossy_and_limit_only_differ_only_in_the_whole`) rather than a way of speaking.
-/

import RET.Neuro.ThreeEmissionLoci
import RET.Neuro.DirectedSkeletonAndTheBridgeCut
import RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.ScopeIsIndexedByTheVertex

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (EdgeLabel Vertex endpoints)
open RET.Convergence.CA0MirrorGraph (mirrorEndpoints)
open RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization
  (SpectralCarrier bridgeValue)

/-! ## §1 — the two position bits -/

open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds (ends WithinStep)

/-- A vertex **receives from within** when the in-end of its relating is within. -/
def ReceivesFromWithin (v : Vertex) : Prop := (ends v).1 = true

/-- A vertex **sends within** when the out-end of its relating is within. -/
def SendsWithin (v : Vertex) : Prop := (ends v).2 = true

/-- A vertex **mediates** when it does both. -/
def Mediates (v : Vertex) : Prop := ReceivesFromWithin v ∧ SendsWithin v

instance (v : Vertex) : Decidable (ReceivesFromWithin v) := by
  unfold ReceivesFromWithin; infer_instance

instance (v : Vertex) : Decidable (SendsWithin v) := by
  unfold SendsWithin; infer_instance

instance (v : Vertex) : Decidable (Mediates v) := by unfold Mediates; infer_instance

/-- **F — mediating implies receiving**, by construction. This is the implication that the
determination side mirrors. -/
theorem mediates_implies_receives (v : Vertex) (h : Mediates v) : ReceivesFromWithin v := h.1

/-- **F — the two bits, decided at each trinary vertex.** Three of the four combinations occur. -/
theorem position_bits :
    (¬ ReceivesFromWithin Vertex.D ∧ SendsWithin Vertex.D) ∧
    (ReceivesFromWithin Vertex.B ∧ SendsWithin Vertex.B) ∧
    (ReceivesFromWithin Vertex.S ∧ ¬ SendsWithin Vertex.S) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> decide

/-- **F — no trinary vertex has both ends at Nothing**; that combination is the ambient's. -/
theorem no_isolated_trinary_vertex :
    ∀ v : Vertex, v ≠ Vertex.A → ReceivesFromWithin v ∨ SendsWithin v := by decide

/-- **F — receiving from within is receiving a within-step.** -/
theorem receivesFromWithin_iff_within_step (v : Vertex) :
    ReceivesFromWithin v ↔ ∃ p, WithinStep p (ends v) :=
  (RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.receives_iff_in_end_within _).symm

/-- **F — sending within is sending a within-step.** -/
theorem sendsWithin_iff_within_step (v : Vertex) :
    SendsWithin v ↔ ∃ q, WithinStep (ends v) q :=
  (RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.sends_iff_out_end_within _).symm

/-- **F — the ambient's relating has both ends at Nothing.** -/
theorem the_ambient_has_both_ends_at_nothing :
    ¬ ReceivesFromWithin Vertex.A ∧ ¬ SendsWithin Vertex.A := by decide

/-- **F — the mediator is the bridge, uniquely.** -/
theorem mediates_iff_bridge :
    ∀ m : Vertex, m ≠ Vertex.A → (Mediates m ↔ m = Vertex.B) := by decide

/-! ## §2 — the scopes, and the two determination bits -/

/-- The three precision scopes. -/
inductive Scope
  | lossy
  | finiteExact
  | limitOnly
  deriving DecidableEq, Repr

/-- **F — iterating the discrete reading adds nothing at the origin.** -/
theorem fract_iter_zero : ∀ n : ℕ, (Int.fract^[n]) (0 : ℝ) = 0
  | 0 => rfl
  | (n + 1) => by
      rw [Function.iterate_succ_apply, Int.fract_zero]
      exact fract_iter_zero n

/-- **F — and the whole family of discrete readings never separates the fibre.** The reading is
idempotent, so repeating it is not more data: `0` and `1` agree at every stage. This is the second
determination bit, answered *no* — the discrete pole does not defer its content, it destroys it. -/
theorem lossy_is_not_determined_even_by_the_whole :
    ∃ x y : ℝ, x ≠ y ∧ ∀ n : ℕ, (Int.fract^[n + 1]) x = (Int.fract^[n + 1]) y := by
  refine ⟨0, 1, by norm_num, fun n => ?_⟩
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Int.fract_zero, Int.fract_one]

/-- **F — the sharp contrast.** Lossy and limit-only agree on the first bit — neither is determined
at any bounded stage — and differ on the second: the discrete family is constant on a fibre while the
spectral family separates every pair. Destroying and deferring are different, provably. -/
theorem lossy_and_limit_only_differ_only_in_the_whole :
    (∃ x y : ℝ, x ≠ y ∧ ∀ n : ℕ, (Int.fract^[n + 1]) x = (Int.fract^[n + 1]) y) ∧
    (∀ x y : SpectralCarrier, (∀ k, x.view k = y.view k) → x = y) :=
  ⟨lossy_is_not_determined_even_by_the_whole,
   RET.Neuro.ThreeEmissionLoci.spectral_channel_is_determined_by_the_whole⟩

/-- What each scope asserts. -/
def ScopeContent : Scope → Prop
  | .lossy =>
      (¬ Function.Injective (Int.fract : ℝ → ℝ)) ∧
      (∃ x y : ℝ, x ≠ y ∧ ∀ n : ℕ, (Int.fract^[n + 1]) x = (Int.fract^[n + 1]) y)
  | .finiteExact =>
      ∀ (n : ℕ) (d : Fin n → ℂ),
        bridgeValue d
          = ∏ k, RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.spiralRead
              (d k)
  | .limitOnly =>
      (∀ k : ℕ, ∃ x y : SpectralCarrier, x ≠ y ∧ x.view k = y.view k) ∧
      (∀ x y : SpectralCarrier, (∀ k, x.view k = y.view k) → x = y)

/-- **F — every scope's content holds.** -/
theorem every_scope_holds : ∀ s : Scope, ScopeContent s := by
  intro s
  cases s with
  | lossy =>
      exact ⟨RET.Neuro.ThreeEmissionLoci.discrete_channel_is_lossy,
             lossy_is_not_determined_even_by_the_whole⟩
  | finiteExact =>
      exact fun n d => RET.Neuro.ThreeEmissionLoci.bridge_channel_is_finite_exact d
  | limitOnly =>
      exact ⟨RET.Neuro.ThreeEmissionLoci.spectral_channel_needs_the_limit,
             RET.Neuro.ThreeEmissionLoci.spectral_channel_is_determined_by_the_whole⟩

/-! ## §3 — the scope of a vertex, computed from its position -/

/-- **The scope at a vertex**, defined by the two position bits and mentioning no vertex by name:
a mediator composes at a bounded stage; a vertex that receives but does not mediate is reached only
by the whole order into it; a vertex that receives nothing from within has nothing behind its
reading at all. -/
def scopeAt (v : Vertex) : Scope :=
  if Mediates v then Scope.finiteExact
  else if ReceivesFromWithin v then Scope.limitOnly
  else Scope.lossy

/-- **F — evaluating it at the three trinary vertices.** The assignment `ThreeEmissionLoci` made by
hand is now the value of a function of the two end values. -/
theorem scope_at_each_vertex :
    scopeAt Vertex.D = Scope.lossy ∧
    scopeAt Vertex.B = Scope.finiteExact ∧
    scopeAt Vertex.S = Scope.limitOnly := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — the three scopes are distinct across the trinary**, so the assignment is a bijection and
not a collapse. -/
theorem scopes_are_distinct_across_the_trinary :
    scopeAt Vertex.D ≠ scopeAt Vertex.B ∧
    scopeAt Vertex.B ≠ scopeAt Vertex.S ∧
    scopeAt Vertex.D ≠ scopeAt Vertex.S := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — the scope depends on the two position bits and on nothing else.** Two vertices agreeing on
both bits carry the same scope, whatever they are called. Permuting the scopes would therefore
require permuting the end values, which `position_bits` decides. -/
theorem scope_is_determined_by_position (u v : Vertex)
    (hm : Mediates u ↔ Mediates v) (hr : ReceivesFromWithin u ↔ ReceivesFromWithin v) :
    scopeAt u = scopeAt v := by
  unfold scopeAt
  by_cases h : Mediates u
  · rw [if_pos h, if_pos (hm.mp h)]
  · rw [if_neg h, if_neg (fun hv => h (hm.mpr hv))]
    by_cases h2 : ReceivesFromWithin u
    · rw [if_pos h2, if_pos (hr.mp h2)]
    · rw [if_neg h2, if_neg (fun hv => h2 (hr.mpr hv))]

/-- **F — and the vertex's scope holds.** -/
theorem the_vertex_scope_holds (v : Vertex) : ScopeContent (scopeAt v) := every_scope_holds _

/-! ## §4 — the emission edge carries its tail's scope -/

/-- **F (re-exported) — the three σ mirror edges leave the three trinary vertices.** -/
theorem emission_tails :
    mirrorEndpoints .sigma_D = (Vertex.D, Vertex.A) ∧
    mirrorEndpoints .sigma_B = (Vertex.B, Vertex.A) ∧
    mirrorEndpoints .sigma_S = (Vertex.S, Vertex.A) :=
  RET.Neuro.ThreeEmissionLoci.three_loci

/-- **F — the three emission scopes, read off the three edges.** Nothing here matches an edge to a
scope: the tail is given by the edge data and the scope is computed from the tail. -/
theorem emission_scopes :
    scopeAt (mirrorEndpoints EdgeLabel.sigma_D).1 = Scope.lossy ∧
    scopeAt (mirrorEndpoints EdgeLabel.sigma_B).1 = Scope.finiteExact ∧
    scopeAt (mirrorEndpoints EdgeLabel.sigma_S).1 = Scope.limitOnly := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — what an emission edge carries is a function of its tail and of nothing else.** Two σ edges
with the same tail carry the same scope; the three have three distinct tails, hence three distinct
scopes. -/
theorem emission_carries_its_tail_scope (e f : EdgeLabel)
    (h : (mirrorEndpoints e).1 = (mirrorEndpoints f).1) :
    scopeAt (mirrorEndpoints e).1 = scopeAt (mirrorEndpoints f).1 := by rw [h]

/-- **F — and its content holds.** -/
theorem emission_scope_content_holds (e : EdgeLabel) :
    ScopeContent (scopeAt (mirrorEndpoints e).1) := every_scope_holds _

/-! ## §5 — capstone -/

/-- **F (capstone) — the scope is indexed by the vertex.**

(i) Two position bits — the two end values of each vertex's relating — distinguish the three trinary
vertices, with the fourth combination the ambient's and `Mediates` implying `ReceivesFromWithin`.
(ii) The scopes are distinguished by two determination bits with the same shape: the bridge is
determined at a bounded stage, the spectral only by the whole, and the discrete by neither — so
destroying and deferring are different answers to the second question, not a way of speaking.
(iii) `scopeAt` is computed from the position bits alone and depends on nothing else, and it takes
the three vertices to the three scopes bijectively.
(iv) The σ mirror edges leave the three trinary vertices, so what an emission edge carries is a
function of its tail; the assignment is a computation. -/
theorem scope_is_indexed_by_the_vertex :
    (∀ v : Vertex, Mediates v → ReceivesFromWithin v) ∧
    (∀ v : Vertex, v ≠ Vertex.A → ReceivesFromWithin v ∨ SendsWithin v) ∧
    ((∃ x y : ℝ, x ≠ y ∧ ∀ n : ℕ, (Int.fract^[n + 1]) x = (Int.fract^[n + 1]) y) ∧
      (∀ x y : SpectralCarrier, (∀ k, x.view k = y.view k) → x = y)) ∧
    (scopeAt Vertex.D = Scope.lossy ∧ scopeAt Vertex.B = Scope.finiteExact ∧
      scopeAt Vertex.S = Scope.limitOnly) ∧
    (∀ u v : Vertex, (Mediates u ↔ Mediates v) →
      (ReceivesFromWithin u ↔ ReceivesFromWithin v) → scopeAt u = scopeAt v) ∧
    (∀ v : Vertex, ScopeContent (scopeAt v)) ∧
    (scopeAt (mirrorEndpoints EdgeLabel.sigma_D).1 = Scope.lossy ∧
      scopeAt (mirrorEndpoints EdgeLabel.sigma_B).1 = Scope.finiteExact ∧
      scopeAt (mirrorEndpoints EdgeLabel.sigma_S).1 = Scope.limitOnly) :=
  ⟨mediates_implies_receives, no_isolated_trinary_vertex,
   lossy_and_limit_only_differ_only_in_the_whole, scope_at_each_vertex,
   scope_is_determined_by_position, the_vertex_scope_holds, emission_scopes⟩

/-! ## Axiom footprint -/

#print axioms mediates_implies_receives
#print axioms position_bits
#print axioms no_isolated_trinary_vertex
#print axioms mediates_iff_bridge
#print axioms fract_iter_zero
#print axioms lossy_is_not_determined_even_by_the_whole
#print axioms lossy_and_limit_only_differ_only_in_the_whole
#print axioms every_scope_holds
#print axioms scope_at_each_vertex
#print axioms scopes_are_distinct_across_the_trinary
#print axioms scope_is_determined_by_position
#print axioms the_vertex_scope_holds
#print axioms emission_tails
#print axioms emission_scopes
#print axioms emission_carries_its_tail_scope
#print axioms scope_is_indexed_by_the_vertex

end RET.Neuro.ScopeIsIndexedByTheVertex
