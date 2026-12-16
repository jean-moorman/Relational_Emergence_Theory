/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheReversalSwapsTheTwoBridgeCouplingsAndFixesThePhase — the trinary's exchange, which reverses
  every relating, reverses the within-steps and the generator steps among the trinary vertices; it
  carries the coupling `D → B` to `B → S` and back and fixes the derived `D → S`; on the elementary
  operations of arity two it swaps `{D,B}` and `{B,S}` and fixes `{D,S}`; and the two maps on one
  carrier `ℂ` assigned to `D → B` and `B → S` — conjugation and `s ↦ 1 − s` — are not carried onto
  each other by any relabelling of the carrier

## §1 — within-steps and generator steps are reversed

A within-step `p → q` (`TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.WithinStep`) reverses to
`rev q → rev p` (`withinStep_rev`), and a mediated one to a mediated one (`mediated_rev`). Among the
trinary vertices a generator step is an unmediated within-step of the vertices' relatings
(`DirectedSkeletonAndTheBridgeCut.genStep_iff_unmediated_within_step`), and the exchange reverses every
relating (`the_exchange_reverses_every_relating`), so

  > **`genStep_trinary_reversed`** — for `u v ≠ A`, `GenStep (ex u) (ex v) ↔ GenStep v u`,

derived from those three facts. At the ambient it fails (`the_reversal_fails_at_the_ambient`), which
is the shipped `the_step_relation_admits_no_reversal` located: the ambient's out-steps have no reversed
counterpart.

## §2 — the couplings between trinary vertices

The edges joining two distinct trinary vertices are exactly `X_DB`, `X_BS` and `φ`
(`the_trinary_edges`). Reversing an edge's ends and exchanging them, `(u, v) ↦ (ex v, ex u)`
(`reverseEnds`), carries `X_DB`'s endpoints to `X_BS`'s and back and fixes `φ`'s (`endpoints_reversed`).
An edge's reversed endpoints are again some edge's exactly when the edge does not join the ambient to
a trinary vertex (`reversed_edge_exists_iff`), and the reversal keeps the derived/generator grading
(`reversal_preserves_derived`). On the relatings the pair `(ends D, ends B)` goes to `(ends B, ends S)`
and `(ends D, ends S)` is fixed (`the_reversal_on_the_relating_pairs`).

## §3 — the arity-two operations

`opDB = {D, B}` and `opBS = {B, S}` are the elementary operations
(`ElementaryOperationsAreTheTrinarySubsets.ElemOp`) carried by `X_DB` and `X_BS`; `discreteSpectralPair`
is `φ`'s. The septet exchange `opDual` swaps `opDB` and `opBS` and fixes `{D, S}`, and these three are
all the operations of arity two (`crossviews_as_pairs`).

## §4 — the assigned maps on `ℂ`

`CrossViewCompositionIsZUnifier` assigns `xDB = conj` and `xBS = s ↦ 1 − s` on one carrier. Conjugation
fixes exactly the real line (`xDB_fixed_iff`); `1 − s` fixes exactly `½` (`xBS_fixed_iff`). A
relabelling carries fixed points to fixed points, so

  > **`no_relabelling_swaps_the_assigned_legs`** — no bijection `r : ℂ ≃ ℂ` satisfies
  > `r ∘ xDB ∘ r⁻¹ = xBS`, and none satisfies `r ∘ xBS ∘ r⁻¹ = xDB`.

So the exchange's swap of `X_DB` and `X_BS` is not realised on that carrier by a relabelling. The two
maps commute (`xDB_comm_xBS`): their composite is `zUnifier` in either order, so reversing the order of
the two factors leaves the composite fixed, as the reversal leaves `φ` fixed.

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheTrinarysOnlyExchangeIsTheReversal
import RET.Convergence.ElementaryOperationsAreTheTrinarySubsets
import RET.Convergence.CrossViewCompositionIsZUnifier
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheReversalSwapsTheTwoBridgeCouplingsAndFixesThePhase

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex EdgeLabel endpoints)
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
  (Cell rev ends WithinStep Mediated rev_involutive)
open RET.Convergence.TheTrinarysOnlyExchangeIsTheReversal
  (trinaryExchange the_exchange_reverses_every_relating the_step_relation_admits_no_reversal)
open RET.Neuro.DirectedSkeletonAndTheBridgeCut (GenStep genStep_iff_unmediated_within_step)
open RET.Convergence.CA0SkeletonIsTetrahedron (IsDerived)
open RET.Convergence.ElementaryOperationsAreTheTrinarySubsets
  (ElemOp opDual arity discreteSpectralPair)
open RET.Convergence.CrossViewCompositionIsZUnifier (xDB xBS dComparison)
open RET.Convergence.RHConverterFixedPointAssembly (feFull zUnifier)

/-! ## §1 — within-steps and generator steps are reversed -/

/-- **F — reversal reverses within-steps.** -/
theorem withinStep_rev (p q : Cell) : WithinStep p q ↔ WithinStep (rev q) (rev p) := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- **F — and mediated within-steps.** -/
theorem mediated_rev (p q : Cell) : Mediated p q ↔ Mediated (rev q) (rev p) := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem trinaryExchange_ne_A (v : Vertex) (hv : v ≠ Vertex.A) : trinaryExchange v ≠ Vertex.A := by
  revert hv; cases v <;> decide

/-- **F — THE EXCHANGE REVERSES THE GENERATOR STEPS AMONG THE TRINARY VERTICES.** Between distinct
vertices a generator step is an unmediated within-step of the relatings, the exchange reverses the
relatings, and reversal reverses within-steps and their mediation. -/
theorem genStep_trinary_reversed (u v : Vertex) (hu : u ≠ Vertex.A) (hv : v ≠ Vertex.A) :
    GenStep (trinaryExchange u) (trinaryExchange v) ↔ GenStep v u := by
  by_cases huv : u = v
  · subst huv; revert hu; cases u <;> decide
  have hne : trinaryExchange u ≠ trinaryExchange v := fun h => huv (trinaryExchange.injective h)
  rw [genStep_iff_unmediated_within_step _ _ (trinaryExchange_ne_A u hu) (trinaryExchange_ne_A v hv) hne,
    genStep_iff_unmediated_within_step v u hv hu (Ne.symm huv),
    the_exchange_reverses_every_relating, the_exchange_reverses_every_relating,
    withinStep_rev, mediated_rev, rev_involutive, rev_involutive]

/-- **F — at the ambient the reversal fails**: the ambient steps into `S`, and `D` does not step into
the ambient. -/
theorem the_reversal_fails_at_the_ambient :
    GenStep (trinaryExchange Vertex.A) (trinaryExchange Vertex.D) ∧ ¬ GenStep Vertex.D Vertex.A := by
  decide

/-! ## §2 — the couplings between trinary vertices -/

/-- **F — the edges joining two distinct trinary vertices are exactly `X_DB`, `X_BS` and `φ`.** -/
theorem the_trinary_edges (e : EdgeLabel) :
    ((endpoints e).1 ≠ Vertex.A ∧ (endpoints e).2 ≠ Vertex.A ∧ (endpoints e).1 ≠ (endpoints e).2) ↔
      (e = .X_DB ∨ e = .X_BS ∨ e = .phi) := by
  revert e; decide

/-- An edge's ends reversed and exchanged. -/
def reverseEnds (p : Vertex × Vertex) : Vertex × Vertex := (trinaryExchange p.2, trinaryExchange p.1)

/-- **F — THE REVERSAL SWAPS `X_DB` AND `X_BS` AND FIXES `φ`.** -/
theorem endpoints_reversed :
    reverseEnds (endpoints .X_DB) = endpoints .X_BS ∧
    reverseEnds (endpoints .X_BS) = endpoints .X_DB ∧
    reverseEnds (endpoints .phi) = endpoints .phi := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — an edge's reversed endpoints are again some edge's exactly when the edge does not join the
ambient to a trinary vertex.** -/
theorem reversed_edge_exists_iff (e : EdgeLabel) :
    (∃ e' : EdgeLabel, endpoints e' = reverseEnds (endpoints e)) ↔
      ((endpoints e).1 = Vertex.A ↔ (endpoints e).2 = Vertex.A) := by
  revert e; decide

/-- **F — the reversal keeps the grading**: an edge with the reversed endpoints of another is derived
exactly when the other is. -/
theorem reversal_preserves_derived (e e' : EdgeLabel) (h : endpoints e' = reverseEnds (endpoints e)) :
    IsDerived e' = IsDerived e := by
  revert h; revert e'; revert e; decide

/-- **F — on the relatings**: the pair `(ends D, ends B)` reversed is `(ends B, ends S)`, and back; the
pair `(ends D, ends S)` reversed is itself. -/
theorem the_reversal_on_the_relating_pairs :
    (rev (ends Vertex.B), rev (ends Vertex.D)) = (ends Vertex.B, ends Vertex.S) ∧
    (rev (ends Vertex.S), rev (ends Vertex.B)) = (ends Vertex.D, ends Vertex.B) ∧
    (rev (ends Vertex.S), rev (ends Vertex.D)) = (ends Vertex.D, ends Vertex.S) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ## §3 — the arity-two operations -/

/-- The operation relating `D` and `B`. -/
def opDB : ElemOp := ⟨{⟨Vertex.D, by decide⟩, ⟨Vertex.B, by decide⟩}, Finset.insert_nonempty _ _⟩

/-- The operation relating `B` and `S`. -/
def opBS : ElemOp := ⟨{⟨Vertex.B, by decide⟩, ⟨Vertex.S, by decide⟩}, Finset.insert_nonempty _ _⟩

/-- **F — the operations are the endpoint sets of the three trinary edges.** -/
theorem ops_are_the_edge_ends :
    opDB.val.image Subtype.val = {(endpoints .X_DB).1, (endpoints .X_DB).2} ∧
    opBS.val.image Subtype.val = {(endpoints .X_BS).1, (endpoints .X_BS).2} ∧
    discreteSpectralPair.val.image Subtype.val = {(endpoints .phi).1, (endpoints .phi).2} := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — THE SEPTET EXCHANGE SWAPS `{D,B}` AND `{B,S}` AND FIXES `{D,S}`; these are all the
operations of arity two.** -/
theorem crossviews_as_pairs :
    opDual opDB = opBS ∧ opDual opBS = opDB ∧ opDual discreteSpectralPair = discreteSpectralPair ∧
    (∀ o : ElemOp, arity o = 2 ↔ o = opDB ∨ o = opBS ∨ o = discreteSpectralPair) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ## §4 — the assigned maps on `ℂ` -/

/-- **F — conjugation fixes exactly the real line.** -/
theorem xDB_fixed_iff (s : ℂ) : xDB s = s ↔ s.im = 0 := by
  unfold xDB
  constructor
  · intro h
    have := congrArg Complex.im h
    simp at this; linarith
  · intro h
    apply Complex.ext <;> simp [h]

/-- **F — `s ↦ 1 − s` fixes exactly `½`.** -/
theorem xBS_fixed_iff (s : ℂ) : xBS s = s ↔ s = 1 / 2 := by
  unfold xBS feFull
  constructor
  · intro h; linear_combination -h / 2
  · intro h; rw [h]; norm_num

/-- **F — NO RELABELLING OF THE CARRIER CARRIES `xDB` ONTO `xBS`.** It would carry the fixed real line
onto the single fixed point `½`. -/
theorem no_relabelling_swaps_the_assigned_legs (r : ℂ ≃ ℂ) :
    ¬ ∀ s, r (xDB (r.symm s)) = xBS s := by
  intro h
  have half : ∀ x : ℝ, r (x : ℂ) = 1 / 2 := fun x => by
    rw [← xBS_fixed_iff, ← h, Equiv.symm_apply_apply]
    congr 1
    exact (xDB_fixed_iff _).mpr (Complex.ofReal_im x)
  have := r.injective ((half 0).trans (half 1).symm)
  simp at this

/-- **F — nor `xBS` onto `xDB`.** -/
theorem no_relabelling_swaps_the_assigned_legs' (r : ℂ ≃ ℂ) :
    ¬ ∀ s, r (xBS (r.symm s)) = xDB s := by
  intro h
  apply no_relabelling_swaps_the_assigned_legs r.symm
  intro s
  have := h (r s)
  rw [Equiv.symm_apply_apply] at this
  rw [Equiv.symm_symm, ← this, Equiv.symm_apply_apply]

/-- **F — the two maps commute, and their composite in either order is `zUnifier`.** -/
theorem xDB_comm_xBS (s : ℂ) : xDB (xBS s) = xBS (xDB s) ∧ xBS (xDB s) = zUnifier s := by
  refine ⟨?_, rfl⟩
  simp [xDB, xBS, feFull]

/-! ## §5 — capstone -/

/-- **F (capstone) — the reversal swaps the two bridge couplings and fixes the phase.**

(i) Reversal reverses within-steps and mediated within-steps; so the exchange reverses the generator
steps among the trinary vertices, and the reversal fails at the ambient.
(ii) The edges joining distinct trinary vertices are `X_DB`, `X_BS`, `φ`; the reversal swaps the first
two and fixes `φ`; reversed endpoints are an edge's exactly off the ambient–trinary edges, with the
grading kept.
(iii) The septet exchange swaps `{D,B}` and `{B,S}` and fixes `{D,S}`, which are all the arity-two
operations.
(iv) On one carrier `ℂ`, conjugation and `s ↦ 1 − s` are not carried onto each other by any
relabelling; they commute, with composite `zUnifier`. -/
theorem the_reversal_swaps_the_two_bridge_couplings_and_fixes_the_phase :
    (∀ p q : Cell, WithinStep p q ↔ WithinStep (rev q) (rev p)) ∧
    (∀ p q : Cell, Mediated p q ↔ Mediated (rev q) (rev p)) ∧
    (∀ u v : Vertex, u ≠ Vertex.A → v ≠ Vertex.A →
      (GenStep (trinaryExchange u) (trinaryExchange v) ↔ GenStep v u)) ∧
    (¬ ∃ σ : Equiv.Perm Vertex, ∀ u v : Vertex, GenStep (σ u) (σ v) ↔ GenStep v u) ∧
    (∀ e : EdgeLabel,
      ((endpoints e).1 ≠ Vertex.A ∧ (endpoints e).2 ≠ Vertex.A ∧ (endpoints e).1 ≠ (endpoints e).2) ↔
        (e = .X_DB ∨ e = .X_BS ∨ e = .phi)) ∧
    (reverseEnds (endpoints .X_DB) = endpoints .X_BS ∧
      reverseEnds (endpoints .X_BS) = endpoints .X_DB ∧
      reverseEnds (endpoints .phi) = endpoints .phi) ∧
    (∀ e e' : EdgeLabel, endpoints e' = reverseEnds (endpoints e) → IsDerived e' = IsDerived e) ∧
    (opDual opDB = opBS ∧ opDual opBS = opDB ∧ opDual discreteSpectralPair = discreteSpectralPair ∧
      (∀ o : ElemOp, arity o = 2 ↔ o = opDB ∨ o = opBS ∨ o = discreteSpectralPair)) ∧
    (∀ r : ℂ ≃ ℂ, ¬ ∀ s, r (xDB (r.symm s)) = xBS s) ∧
    (∀ r : ℂ ≃ ℂ, ¬ ∀ s, r (xBS (r.symm s)) = xDB s) ∧
    (∀ s : ℂ, xDB (xBS s) = xBS (xDB s) ∧ xBS (xDB s) = zUnifier s) :=
  ⟨withinStep_rev, mediated_rev, genStep_trinary_reversed, the_step_relation_admits_no_reversal,
   the_trinary_edges, endpoints_reversed, reversal_preserves_derived, crossviews_as_pairs,
   no_relabelling_swaps_the_assigned_legs, no_relabelling_swaps_the_assigned_legs', xDB_comm_xBS⟩

/-! ## Axiom footprint -/

#print axioms withinStep_rev
#print axioms mediated_rev
#print axioms genStep_trinary_reversed
#print axioms the_reversal_fails_at_the_ambient
#print axioms the_trinary_edges
#print axioms endpoints_reversed
#print axioms reversed_edge_exists_iff
#print axioms reversal_preserves_derived
#print axioms the_reversal_on_the_relating_pairs
#print axioms ops_are_the_edge_ends
#print axioms crossviews_as_pairs
#print axioms xDB_fixed_iff
#print axioms xBS_fixed_iff
#print axioms no_relabelling_swaps_the_assigned_legs
#print axioms no_relabelling_swaps_the_assigned_legs'
#print axioms xDB_comm_xBS
#print axioms the_reversal_swaps_the_two_bridge_couplings_and_fixes_the_phase

end RET.Convergence.TheReversalSwapsTheTwoBridgeCouplingsAndFixesThePhase
